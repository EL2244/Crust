"""acvp.py DIR SECONDS: in a folder of ACVP folders, runs each test case of the rows "DOC FOLDER FORMAT" of
DIR/table through the formats in DIR/convert and the runner DIR/DOC. Prints counts and case numbers only."""
import contextlib, glob, importlib, json, os, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
ours, seconds = sys.argv[1:]
sys.path.insert(0, f"{ours}/convert")
FORMATS = {}
for path in glob.glob(f"{ours}/convert/*.py"):
    with contextlib.suppress(ImportError):
        FORMATS |= importlib.import_module(os.path.basename(path)[:-3]).FORMATS

def ranges(ids):
    out = []
    for i in sorted(ids):
        if out and out[-1][1] == i - 1: out[-1][1] = i
        else: out.append([i, i])
    return ",".join(f"{a}-{b}" if a < b else str(a) for a, b in out)

def outcome(run, path):
    try:
        return "failed" if subprocess.run([run, path], capture_output=True, timeout=int(seconds)).returncode else "passed"
    except subprocess.TimeoutExpired:
        return "too slow"

bad, table = False, {}
for doc, folder, form in map(str.split, open(f"{ours}/table")):
    table.setdefault((doc, folder), []).append(form)
if not table:
    sys.exit("no document here names an ACVP file")
for (doc, folder), forms in table.items():
    files = glob.glob(f"{folder}/[iI]nternalProjection.json")
    if not files:
        print(doc, folder, "no complete file here"); bad = True; continue
    data = json.load(open(files[0], encoding="utf-8-sig"))
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(len(os.sched_getaffinity(0))) as pool:
        results = {}
        for group in data["testGroups"]:
            for test in group["tests"]:
                one = f"{tmp}/{folder}.json"
                json.dump(data | {"testGroups": [group | {"tests": [test]}]}, open(one, "w"))
                try:
                    lines = [line for form in forms for line in FORMATS[form](one)]
                except Exception:
                    results[test["tcId"]] = "not converted"; continue
                if not lines:
                    results[test["tcId"]] = "left out"; continue
                open(path := f"{tmp}/{test['tcId']}.vec", "w").write("\n".join(lines) + "\n")
                results[test["tcId"]] = "not run" if os.environ.get("WHY") else pool.submit(outcome, f"{ours}/{doc}", path)
        kinds = {}
        for i, r in results.items():
            kinds.setdefault(r if isinstance(r, str) else r.result(), []).append(i)
    passed = len(kinds.pop("passed", []))
    print(doc, folder, f"{passed} of {len(results)} pass", *(f"; {len(v)} {k}: {ranges(v)[:60 if k == 'left out' else 600]}" for k, v in sorted(kinds.items())), flush=True)
    if os.environ.get("WHY"):  # the parameters of the groups that have cases left out, where they differ from the others
        seen = {}
        for group in data["testGroups"]:
            out = sum(results[t["tcId"]] in ("left out", "not converted") for t in group["tests"])
            for k, v in group.items():
                if isinstance(v, (str, int, bool)) and k != "tgId" and len(str(v)) < 24:
                    c = seen.setdefault((k, v), [0, 0]); c[0] += out; c[1] += len(group["tests"])
        print("   all left out:", *(f"{k}={v}({o})" for (k, v), (o, n) in seen.items() if o == n > 0))
        print("   some:", *[f"{k}={v}({o}/{n})" for (k, v), (o, n) in seen.items() if 0 < o < n][:14])
    bad |= "failed" in kinds or "not converted" in kinds
sys.exit(bad)
