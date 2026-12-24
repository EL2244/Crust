#!/usr/bin/env bash
# bench.sh [DESIGN...]   times the crates designs/*/rust and the C prototypes beside them, and writes each rust/bench.out
# The programs of a design run in turn on core CORE (the last by default), RUNS times over (5 by default). All five take under 80 minutes.
# It needs AVX-512, AES-NI and carry-less multiplication, and a machine on which nothing else runs.
set -eu -o pipefail
cd "$(dirname "$0")/../designs"
unset RUSTFLAGS CC
export PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 LC_ALL=C.UTF-8

# Takes the folder for builds, then names and commands. Builds the Rust, runs all and prints bench.out.
driver='
import json, os, re, statistics, subprocess, sys, time
target, names, commands = sys.argv[1], sys.argv[2::2], sys.argv[3::2]
runs, core = int(os.environ.get("RUNS", 5)), int(os.environ.get("CORE", max(os.sched_getaffinity(0))))
UNIT = {"ns": 1e-6, "µs": 1e-3, "ms": 1, "s": 1e3}

def shell(name, command):
    "What the command prints, its peak memory in MB, and the share of the core that the host gave to others."
    ticks = lambda: [int(n) for n in re.search(rf"cpu{core} (.*)", open("/proc/stat").read())[1].split()[:8]]
    before = ticks()
    env = dict(os.environ, CARGO_TARGET_DIR=target + "/" + re.sub(r"\W+", "-", name), CARGO_TERM_QUIET="true")
    job = subprocess.Popen(["bash", "-c", "set -e; " + command], env=env, stdout=subprocess.PIPE, text=True)
    printed = job.stdout.read()
    _, status, usage = os.wait4(job.pid, 0)
    if status: sys.exit(f"failed: {command}\n{printed}")
    spent = [b - a for a, b in zip(before, ticks())]
    return printed, usage.ru_maxrss * 1024 / 1e6, spent[7] / max(1, sum(spent))

def calm(best=[1.0]):
    "Waits up to about 40 s for a fixed loop to run within a twentieth of its best time, which it does not while another thread shares the core."
    for _ in range(60):
        spins = []
        for _ in range(500):
            start = time.perf_counter(); sum(range(20000)); spins.append(time.perf_counter() - start)
        best[0] = min(best[0], *spins)
        if statistics.median(spins) < 1.05 * best[0]: return
        time.sleep(0.3)

def figures(printed):
    "The time in ms that the program gives for each operation."
    part = ""
    for line in printed.splitlines():
        if line.startswith("{"):
            yield from ((part + k, v) for k, v in json.loads(line).items() if k in ("keygen", "eval", "prove", "raw_mean", "verify"))
        elif m := re.match(r"  (\S.*?) +([\d.]+) +\(|(.*?)(?: ms: mean| +median) +([\d.]+)(?:,| ms)", line):
            yield part + (m[1] or m[3]), float(m[2] or m[4])
        elif m := re.search(r"us a row: sumcheck ([\d.]+)|sumcheck, for each row: median ([\d.]+)µs", line):
            yield "sumcheck, for each row", float(m[1] or m[2]) / 1e3
        elif found := re.findall(r"([A-Za-z]{2}[A-Za-z ,\x27]*?),? +([\d.]+) ?([nµm]s)\b", line):
            head = re.match(r"(\w+: )?", line)[0]
            yield from ((head + k, float(v) * UNIT[u]) for k, v, u in found)
        elif m := re.match(r"([^:]+: )(proof \d+ B|ticket|$)", line + " " * line.endswith(":")):
            part = m[1]

cpu = dict(re.findall(r"^(.*?)\s*: (.*)$", open("/proc/cpuinfo").read(), re.M))
first = lambda command: subprocess.check_output(command.split(), text=True).splitlines()[0]
print("machine:", cpu["model name"] + ", family", cpu["cpu family"], "model", cpu["model"], "stepping", cpu["stepping"] + ", virtual" * ("hypervisor" in cpu["flags"]))
print("features:", *(f for f in "aes pclmulqdq bmi2 avx2 fma avx512f avx512bw avx512dq avx512vl avx512_vnni sha_ni vaes gfni".split() if f in cpu["flags"].split()))
print("compilers:", "; ".join(map(first, ["rustc --version", "gcc --version", "clang --version"])))
print("programs, run from this folder:")
for name, command in zip(names, commands):
    print(f"  {name}: {command}")
    if "cargo " in command:
        shell(name, re.sub(r"cargo (bench|test)", r"cargo \1 --no-run", re.sub(r"cargo run(.* --example \w+).*", r"cargo build\1", command)))
os.sched_setaffinity(0, {core})
rounds = [{name: calm() or shell(name, command) for name, command in zip(names, commands)} for _ in range(runs)]

if "hypervisor" in cpu["flags"]:
    shares = [stolen for r in rounds for _, _, stolen in r.values()]
    print(f"load: other guests shared the host, which took {min(shares):.1%} to {max(shares):.1%} of the core in these runs")
print(f"\nMilliseconds, over {runs} runs of the programs in turn on one pinned core. Each run gives one figure for an operation, as printed below.")
print("The README quotes the least of these figures.\n")
print(" " * 97 + "least    median  greatest")
for name in names:
    done = [r[name] for r in rounds]
    print(f"{name} (peak memory {max(memory for _, memory, _ in done):.0f} MB)")
    for row in zip(*(figures(printed) for printed, _, _ in done), strict=True):
        times = [t for _, t in row]
        print(f"  {row[0][0]:90}" + "".join(f"{t:10.4g}" for t in (min(times), statistics.median(times), max(times))))
for n, r in enumerate(rounds):
    for name, (printed, _, stolen) in r.items():
        print(f"\n== run {n + 1}, {name} (the host took {stolen:.1%} of the core)\n{printed.strip()}")
'

native='RUSTFLAGS="-C target-cpu=native"'
lean='../build/ascon-840-9-clang ../build/gadget'

[ $# = 0 ] && set -- d-hash d-ring d-symmetric d-sys-transparency d-lattice
for d; do (
  cd "$d/rust"
  case $d in
  d-hash) make -s -C ../c build/vrf
    set -- Rust 'cargo bench --bench timing' C '../c/build/vrf bench';;
  d-lattice) bash ../run.sh build
    set -- 'Rust, default' 'cargo run --release --example bench 60' \
      C '../build/driver time 60' \
      'Rust, default, native' "$native cargo run --release --example bench 60";;
  d-ring) (cd ../c && python3 -c 'import run; run.build("ascon-aes"); run.build("ascon-shake")')
    set -- Rust 'cargo run --release --example timing' \
      C 'for s in aes shake; do echo $s:; ../build/c/ascon-$s/ringvrf.d/ringvrf time 101; done' \
      'Rust, portable' 'cargo run --release --features portable --example timing';;
  d-symmetric) (cd .. && python3 -c '
import bench
for tau, b, com in (9, 112, 17), (14, 117, 19), (7, 109, 17): bench.run("ascon", 840, 9, [b//tau+(i < b % tau) for i in range(tau)], com, 1, 0)')
    set -- Rust 'cargo run --release --example bench' \
      C "echo Recommended:; $lean-9-112-17 334 0; echo Fast:; $lean-14-117-19 334 0; echo Slow:; $lean-7-109-17 334 0" \
      'Rust, portable' 'cargo run --release --features portable --example bench';;
  d-sys-transparency)
    set -- Rust 'cargo run --release --example timings' \
      'Rust, sumcheck' 'cargo test --release --lib time -- --ignored --nocapture' \
      'C, sumcheck' 'python3 ../ref.py time ascon 18' \
      'Rust, portable sumcheck' 'RUSTFLAGS="-C target-cpu=x86-64" cargo test --release --lib time -- --ignored --nocapture';;
  esac
  printed=$(python3 -c "$driver" "${CARGO_TARGET_DIR:-$PWD/target}/bench-$d" "$@")
  echo "$printed" > bench.out
  echo "$d/rust/bench.out"
) done
