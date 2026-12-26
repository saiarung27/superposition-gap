"""Run the experiments of this folder, one after the other, and keep a log of each with the raw output.
usage: python3 log_run.py LOGDIR [NAME ...]      (needs gcc, numpy, scipy, jax; without names: everything, about two hours on two cores)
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
    ("trained_weak_pull", "python3 trained.py {D}/trained_weak_pull.csv weak", "trained_results_weak_pull.csv"),
    ("one_hidden", "python3 one_hidden.py {D}/one_hidden.csv", "one_hidden_results.csv"),
    ("one_hidden_noise", "python3 one_hidden_noise.py {D}/one_hidden_noise.csv", "one_hidden_noise_results.csv"),
    ("training_m64_m128", "python3 training_study.py {D}/training_m64_m128.csv 64,128 1 3 2,3,4,6,8,12", "training_m64_m128_results.csv"),
    ("gain", "python3 gain_study.py {D}/gain.csv 64,128 2 6,8", "gain_results.csv"),
    ("training_two_active", "python3 training_study.py {D}/training_two_active.csv 64 2 2 4,8,16", "training_two_active_results.csv"),
    ("search", "python3 search_study.py {D}/search.csv 64 2 8,16,24,32 0,0.3", "search_results.csv"),
    ("search_m1024", "python3 search_study.py {D}/search_m1024.csv 1024 1 8,16,24 0.3 keys", "search_m1024_results.csv"),
    ("training_m256", "python3 training_study.py {D}/training_m256.csv 256 1 2 3,4,6,8,12", "training_m256_results.csv")]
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
    jobs = [j for j in JOBS if j[0] in sys.argv[2:] or len(sys.argv) == 2]
    for name, cmd, _ in jobs:
        t = time.time()
        with open(f"{D}/{name}.log", "w", buffering=1) as f:
            f.write(head(cmd.replace("{D}", "LOGDIR")))
            q = subprocess.Popen(cmd.replace("{D}", D), shell=True, cwd=HERE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            for line in q.stdout: f.write(scrub(line))
            rc = q.wait(); f.write(f"----\nfinished:  {now()}\nwall time: {time.time() - t:.0f} s\nexit code: {rc}\n")
        print(name, "exit code", rc, flush=True); bad += rc != 0
    with open(f"{D}/compare.log", "w") as f:
        f.write(head("python3 log_run.py LOGDIR, last step"))
        for name, _, old in jobs:
            if not os.path.exists(os.path.join(HERE, old)): f.write(f"{name}: no committed table yet\n"); bad += 1; continue
            a = list(csv.DictReader(open(os.path.join(HERE, old))))
            b = list(csv.DictReader(open(f"{D}/{name}.csv"))) if os.path.exists(f"{D}/{name}.csv") else []
            key = lambda r: tuple(r[k] for k in ("kind", "m", "n", "h", "depth", "format", "noise", "active", "renamed", "error_over_eps", "seed", "v") if k in r and (k != "n" or "seed" in r))
            A, B = {key(r): r for r in a}, {key(r): r for r in b}; cols = [c for c in (a[0] if a else {}) if c != "seconds"]
            diff = [(k, c, A.get(k, {}).get(c), B.get(k, {}).get(c)) for k in sorted(set(A) | set(B)) for c in cols
                    if A.get(k, {}).get(c) != B.get(k, {}).get(c)]
            f.write(f"{name}: rows committed {len(a)}, this run {len(b)}, entries compared {len(a) * len(cols)}, different {len(diff)}\n")
            for d in diff: f.write(f"  {d}\n")
            bad += bool(diff)
        f.write(f"----\nfinished:  {now()}\nexit code: {int(bad > 0)}\n")
    print(open(f"{D}/compare.log").read()); return int(bad > 0)

if __name__ == "__main__": sys.exit(main())
