"""Run the experiments of this folder, one after the other, and keep a log of each with the raw output.
usage: python3 log_run.py LOGDIR      (needs gcc, numpy, scipy, jax; about half an hour on two cores)
For each program: NAME.log (command, commit, versions, output, exit code) and NAME.csv, the table that it wrote. compare.log
compares every table with the committed one, column by column, without the times. Exit code 0 only if every program ran
and every table is the same.
"""
import csv, importlib.metadata as md, os, platform, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__)); D = os.path.abspath(sys.argv[1]); os.makedirs(D, exist_ok=True)
JOBS = [  # name, command (in this folder; {D} is the log folder), committed table
    ("two_layer", "python3 two_layer.py {D}/two_layer.csv", "two_layer_results.csv"),
    ("one_layer", "gcc -O3 -march=native -o onelayer onelayer.c && python3 sweep.py {D}/one_layer.csv {D}/one_layer_calls.csv", "one_layer_results.csv"),
    ("and_layer", "python3 and_layer.py {D}/and_layer.csv", "and_layer_results.csv"),
    ("trained", "python3 trained.py {D}/trained.csv", "trained_results.csv"),
    ("trained_weak_pull", "python3 trained.py {D}/trained_weak_pull.csv weak", "trained_results_weak_pull.csv")]
sh = lambda c: subprocess.run(c, shell=True, cwd=HERE, capture_output=True, text=True).stdout.strip()
now = lambda: time.strftime("%Y-%m-%d %H:%M:%S UTC", time.gmtime())
scrub = lambda t: t.replace(D, "LOGDIR").replace(HERE, "<repo>/programs/depth").replace(os.path.expanduser("~"), "<home>")

def head(command):
    v = ", ".join(f"{p} {md.version(p)}" for p in ("numpy", "scipy", "jax", "jaxlib"))
    return (f"command:   {command}   (in programs/depth)\nstarted:   {now()}\ngit head:  {sh('git rev-parse HEAD')}; "
            f"uncommitted changes in this folder: {len(sh('git status --porcelain -- .').splitlines())}\n"
            f"versions:  Python {platform.python_version()}, {v}, {sh('gcc --version').splitlines()[0]}, {platform.machine()}\n----\n")

def main():
    os.environ["PATH"] = os.path.dirname(sys.executable) + os.pathsep + os.environ["PATH"]; bad = 0
    for name, cmd, _ in JOBS:
        t = time.time()
        with open(f"{D}/{name}.log", "w", buffering=1) as f:
            f.write(head(cmd.replace("{D}", "LOGDIR")))
            q = subprocess.Popen(cmd.replace("{D}", D), shell=True, cwd=HERE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            for line in q.stdout: f.write(scrub(line))
            rc = q.wait(); f.write(f"----\nfinished:  {now()}\nwall time: {time.time() - t:.0f} s\nexit code: {rc}\n")
        print(name, "exit code", rc, flush=True); bad += rc != 0
    with open(f"{D}/compare.log", "w") as f:
        f.write(head("python3 log_run.py LOGDIR, last step"))
        for name, _, old in JOBS:
            a = list(csv.DictReader(open(os.path.join(HERE, old))))
            b = list(csv.DictReader(open(f"{D}/{name}.csv"))) if os.path.exists(f"{D}/{name}.csv") else []
            key = lambda r: tuple(r[k] for k in ("m", "n", "depth", "seed", "v") if k in r and (k != "n" or "depth" in r))
            A, B = {key(r): r for r in a}, {key(r): r for r in b}; cols = [c for c in (a[0] if a else {}) if c != "seconds"]
            diff = [(k, c, A.get(k, {}).get(c), B.get(k, {}).get(c)) for k in sorted(set(A) | set(B)) for c in cols
                    if A.get(k, {}).get(c) != B.get(k, {}).get(c)]
            f.write(f"{name}: rows committed {len(a)}, this run {len(b)}, entries compared {len(a) * len(cols)}, different {len(diff)}\n")
            for d in diff: f.write(f"  {d}\n")
            bad += bool(diff)
        f.write(f"----\nfinished:  {now()}\nexit code: {int(bad > 0)}\n")
    print(open(f"{D}/compare.log").read()); return int(bad > 0)

if __name__ == "__main__": sys.exit(main())
