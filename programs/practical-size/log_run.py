"""Run run.py unchanged and keep a raw log: one line for every call of the simulator, with its seed.
usage: python3 log_run.py LOGDIR [m ...]      then: python3 log_run.py --compare LOGDIR
Writes LOGDIR/raw.log and LOGDIR/results.csv. --compare checks LOGDIR/results.csv against ./results.csv, and
recomputes every row of it from raw.log.
"""
import csv, os, platform, runpy, subprocess, sys, threading, time

HERE = os.path.dirname(os.path.abspath(__file__))
KEY = ("m", "v", "design")
FIELDS = "m,v,design,n,L,s,K,fails,trials,codes,worst_code".split(",")
DESIGN = {("2", "0"): "new", ("3", "0"): "exact", ("2", "1"): "sgn"}

def rows(p):
    with open(p) as f: return {tuple(r[k] for k in KEY): r for r in csv.DictReader(f)}

def compare(d):
    a, b = rows(os.path.join(HERE, "results.csv")), rows(os.path.join(d, "results.csv"))
    bad = [k for k in sorted(set(a) | set(b)) if k not in a or k not in b or any(a[k][f] != b[k][f] for f in FIELDS)]
    print(f"rows: committed {len(a)}, this run {len(b)}, different (time not compared): {len(bad)}")
    for k in bad: print("  ", k, [a.get(k, {}).get(f) for f in FIELDS[3:]], [b.get(k, {}).get(f) for f in FIELDS[3:]])
    # recompute from the raw log: the final check is the last n tried with seeds from 101 on
    raw = {}
    for line in open(os.path.join(d, "raw.log")):
        if not line.startswith("sim "): continue
        arg, out = line[4:].split(" | "); m, n, L, s, K, T, seed, mode, sgn, v = arg.split(); x = out.split()
        i = 6 * (int(v) - 1)
        if int(seed) >= 101:
            raw.setdefault((m, v, DESIGN[mode, sgn]), {}).setdefault(int(n), []).append((int(x[i + 2]), int(x[i + 1])))
    wrong = 0; tries = []; worst = (0, None)
    for k, r in b.items():
        n = max(raw[k]); c = raw[k][n]; tries.append(len(raw[k]))
        w = max(f / t for f, t in c); worst = max(worst, (w, k))
        wrong += (str(n), str(sum(f for f, _ in c)), str(sum(t for _, t in c)), str(len(c))) != (r["n"], r["fails"], r["trials"], r["codes"])
    print(f"rows that do not follow from raw.log: {wrong}")
    print(f"rows whose n was raised after a failed check on the same seeds: {sum(t > 1 for t in tries)} of {len(tries)} (at most {max(tries)} values of n)")
    print(f"largest failure rate of one code in the final checks: {100 * worst[0]:.2f}% at (m, v, design) = {worst[1]}")
    return 1 if bad or wrong else 0

if __name__ == "__main__":
    if sys.argv[1] == "--compare": sys.exit(compare(sys.argv[2]))
    d = sys.argv[1]; os.makedirs(d, exist_ok=True); res = os.path.join(d, "results.csv")
    if os.path.exists(res): os.remove(res)
    log = open(os.path.join(d, "raw.log"), "w", buffering=1); lock = threading.Lock(); real = subprocess.run
    git = lambda *a: real(["git", "-C", HERE, *a], capture_output=True, text=True).stdout.strip()
    import numpy, scipy
    now = lambda: time.strftime("%Y-%m-%d %H:%M:%S UTC", time.gmtime())
    log.write(f"command:   python3 run.py results.csv {' '.join(sys.argv[2:])}  (through log_run.py)\nstarted:   {now()}\n"
              f"git head:  {git('rev-parse', 'HEAD')}; run.py and sim.c changed since: {git('status', '--porcelain', '--', HERE + '/run.py', HERE + '/sim.c') or 'no'}\n"
              f"versions:  Python {platform.python_version()}, numpy {numpy.__version__}, scipy {scipy.__version__}, "
              f"{real(['gcc', '--version'], capture_output=True, text=True).stdout.splitlines()[0]}, {platform.machine()}\n"
              "lines:     sim m n L s K trials seed mode sign v | raw output of sim.c: (v trials fails missed extra lit) for v = 1, 2, 3, then density, largest column, empty columns\n"
              "           mode 2 = new (sign 0) and +1/-1 (sign 1), mode 3 = exact. Seeds 1, 2 tune, seeds from 101 on are the final check.\n----\n")
    def run(cmd, **kw):
        r = real(cmd, **kw)
        if cmd[0] != "gcc":
            with lock: log.write("sim " + " ".join(cmd[1:]) + " | " + r.stdout.strip() + "\n")
        return r
    subprocess.run = run; t = time.time(); rc = 0
    sys.path.insert(0, HERE); sys.argv = [os.path.join(HERE, "run.py"), res, *sys.argv[2:]]
    try: runpy.run_path(sys.argv[0], run_name="__main__")
    except BaseException as e: rc = 1; log.write(f"FAILED: {type(e).__name__}: {e}\n"); raise
    finally: log.write(f"----\nfinished:  {now()}\nwall time: {time.time() - t:.0f} s\nexit code: {rc}\n")
