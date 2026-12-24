#!/usr/bin/env python3
"""mutate.py DOC VECTORS…: makes each small change to lean/Standards/DOC.lean in turn and reports what
catches it. A change is caught by "type" if the file or the runner no longer compiles, by "bound" if what
fails there is the proof of a bound (listed for preconditions), by "vectors" if a vector
fails on the definitions themselves (Fast.lean is emptied), and by "theorem" if a proof about it fails (with
THEOREMS=1, which needs Mathlib). A proof can fail on a change that leaves its statement true, so these are
listed too, as are those that use up their processor time ("time", LIMIT seconds for the vectors). A vector that
does not end hides nothing: the others are then run apart from it, and the proofs after them.
Fails if DOC/survivors.tsv does not explain a change that survives or explains one that types or vectors catch, and exits with 77 if one that takes time.
A reason that begins with "Not harmless" explains a time-out only.
PART=Requirements changes DOC/Requirements.lean in its place.
ONLY=FILE makes only the changes listed in an earlier report, and LOG=FILE keeps the results for a later run."""
import collections, concurrent.futures, contextlib, functools, hashlib, os, re, select, shutil, subprocess, sys
import tempfile, threading
import runner
from runner import ROOT, Time, above, imports, lean, link, sh

SWAPS = {
    "+": ["-"], "-": ["+"], "*": ["+"], "/": ["*"], "%": ["/"], "^": ["*"],
    "^^": ["&&", "||"], "&&": ["||", "^^"], "||": ["&&", "^^"], "^^^": ["&&&"], "&&&": ["|||"], "|||": ["&&&"],
    "<<<": [">>>"], ">>>": ["<<<"], "<": ["≤", ">"], "≤": ["<", "≥"], ">": ["≥", "<"], "≥": [">", "≤"],
    "==": ["!="], "!=": ["=="], "=": ["≠"], "≠": ["="], "∧": ["∨"], "∨": ["∧"], "∣": ["≤"], "true": ["false"], "false": ["true"],
    "rotateLeft": ["rotateRight"], "rotateRight": ["rotateLeft"], "~~~": [""], "!": [""], ".reverse": [""], "⁻¹": [""],
}
DROP = {"^^^", "&&&", "|||", "++", "^^", "&&", "||", "+", "-", "*", "/", "•", "∧", "∨"}
INFIX = DROP | {"=", "≠", "<", "≤", ">", "≥", "==", "∣", "<|", "$", "→", "↔", "<$>", "<|>"}
PAIRS = [["LSB", "MSB"], ["min", "max"], ["aes", "aesInverse"], ["List.take", "List.drop"]]
ORDER = {"Lsb": "Msb", "Msb": "Lsb", "LE": "BE", "BE": "LE"}
TOKEN = re.compile(r"\.reverse\b|⁻¹|[^\W\d][\w'.]*|0x[0-9a-fA-F](?:_?[0-9a-fA-F])*|\d(?:_?\d)*|=>|:=|==|!=|->|<;>|\+\+|\^+|&+|\|+|<+|>+|~+|[^\s\w]")
BINDER = r"[({][^(){}:]*:(?!=)|\bfun [^=]*=>|\b(?:let mut|let|for|def|abbrev|class|if) \(?[\w', ]+?\)?(?= [:({i])"
BOUND = r"omega|[Tt]actic|simp|grind|decide|unsolved goals|failed to prove|could not synthesize default value"
KEYWORDS = set("def abbrev let mut for in do if then else return fun match with have by at where "
               "Nat Int Bool Fin mod".split())

STARTS = {"some", "none", "pure", "unless", "while", "try", "catch", "termination_by", "deriving", "show", "calc"}

def blank(src):
    """The source with comments, proofs and everything but the bodies of definitions replaced by spaces."""
    spaces = lambda m: re.sub(r"[^\n]", " ", m[0])
    src = re.sub(r"/-.*?-/|--[^\n]*", spaces, src, flags=re.S)
    src = re.sub(r"^(?!(?:@\[.*?\] |scoped |private )*(?:def|abbrev|class|structure|inductive|instance) )\S.*?(?=^\S|\Z)",
                 spaces, src, flags=re.S | re.M)
    out, i = list(src), 0
    while m := re.compile(r"\bby\b").search(src, i):  # up to the closing bracket or a line that is not indented more
        indent = len(re.match(" *", src[src.rfind("\n", 0, m.start()) + 1:])[0])
        depth, i = 0, m.start()
        while i < len(src) and depth >= 0 and not (depth == 0 and re.compile(rf"\n {{0,{indent}}}\S").match(src, i)):
            depth += (src[i] in "(⟨[") - (src[i] in ")⟩]")
            if depth >= 0 and src[i] != "\n":
                out[i] = " "
            i += 1
    return "".join(out)

def operands(tokens, k):
    """The columns at which the left operand of operator k begins and the right one ends."""
    ends, logic = [], {"∧", "∨", "&&", "||", "→", "↔"}
    stops = logic if tokens[k][0] in logic else INFIX
    for step, opens, closes in (-1, ")⟩]}", "(⟨[{"), (1, "(⟨[{", ")⟩]}"):
        depth, j = 0, k + step
        while 0 <= j < len(tokens):
            s = tokens[j][0]
            if depth == 0 and (s in closes or s in stops or s in KEYWORDS - {"mod"} or s in (",", ":", ":=", "=>", "←", ";", "|")):
                break
            depth += (s in opens) - (s in closes)
            j += step
        ends.append(None if depth or j == k + step else tokens[j - step].span()[step > 0])
    return ends

def mutants(src):
    """(line, column, old, new): operators, operands, numbers, names, functions, conditions and assignments."""
    code = blank(src)
    # Functions of the file with the same type, as far as the text shows it, and the usual pairs.
    kinds = collections.defaultdict(list)
    for name, kind in re.findall(r"^(?:def|abbrev) (\S+) (.*?):=", code, re.S | re.M):
        kinds[re.sub(r"([({])[^(){}:]*:", r"\1", " ".join(kind.split()))].append(name.split(".")[-1])
    alike = {f: [g for g in same if g != f][:3] for same in [*(v for k, v in kinds.items() if k), *PAIRS] for f in same}
    for n, line in enumerate(code.split("\n")):
        binders = [m.span() for m in re.finditer(BINDER, line)]
        tokens = list(TOKEN.finditer(line))
        names = [t[0] for t in tokens if t[0][0].isalpha() and len(t[0]) <= 3 and t[0] not in KEYWORDS]
        for t in tokens:
            s, new = t[0], list(SWAPS.get(t[0], []))
            if s[0] in "0123456789":
                v = int(s, 16 if "x" in s else 10)
                new = [hex(v ^ 1), hex(v ^ (1 << v.bit_length() >> 1))] if "x" in s else [str(v + 1), str(v - 1)][:1 + (v > 0)]
                new = [x for x in dict.fromkeys(new) if int(x, 0) != v]
            elif s in names and not any(a <= t.start() < b for a, b in binders):
                new = sorted(set(names) - {s})
            elif m := re.search(r"(Lsb|Msb|LE|BE)$", s):
                new = [s[:m.start()] + ORDER[m[1]]]
            if s in alike and not any(a <= t.start() < b for a, b in binders):
                new = list(dict.fromkeys(new + alike[s] + [""]))
            yield from ((n, t.start(), s, x) for x in new)
        text = src.split("\n")[n]
        for k, t in enumerate(tokens):
            if t[0] in DROP and None not in (span := operands(tokens, k)):
                left, right = text[span[0]:t.start()].strip(), text[t.end():span[1]].strip()
                swapped = [f"{right} {t[0]} {left}"] if t[0] in ("++", "-", "/") and left != right else []
                yield from ((n, span[0], text[span[0]:span[1]], x) for x in [left, right] + swapped)
        if m := re.search(r"\bif (?:\w+ : )?(.*?) then", line):
            yield from ((n, m.start(1), m[1], x) for x in ("True", "False"))
        if (m := re.match(r" +([^\W\d][\w.']*|\()", line)) and m[1] not in KEYWORDS | STARTS and not re.search(":=|^ +\\S+ : ", line):
            unmade = ["guard <| True ∨"] if m[1] == "guard" else [f"let _ := {m[1]}", f"let _ : Option Unit := {m[1]}"]
            yield from ((n, m.start(1), m[1], x) for x in unmade)  # a check that is not made
        if m := re.fullmatch(r" +([\w'(), ]+ := .*)", line):
            if not m[1].startswith("let "):
                yield n, m.start(1), src.split("\n")[n][m.start(1):], "pure ()"

proving = threading.Semaphore(3)  # proofs take more memory

def target(doc):
    return f"Standards/{doc}" + (f"/{os.environ['PART']}" if os.environ.get("PART") else "")

def prepare(doc, base, plain):
    """All modules of the runner, and those that a change of the target makes it compile again."""
    modules, again = runner.prepare(doc, base, plain)
    changed = above(imports("Main", lambda m: os.path.exists(f"{base}/{m}.lean") and f"{base}/{m}.lean"), [target(doc)])
    assert all(lean(base, m, 1800, base) for m in again if m not in changed)
    return modules, changed

def source(m):
    path = f"{ROOT}/{'theorems' if m.startswith('Theorems') else 'lean'}/{m}.lean"
    return os.path.exists(path) and path

local, killers = threading.local(), collections.Counter()

def elaborate(doc, base, position, d):
    """The first error in the changed file, or "ok". Each thread has a Lean process that holds the unchanged file."""
    if not hasattr(local, "lean"):
        local.lean = subprocess.Popen(["lean", "--run", f"{ROOT}/tools/Mutant.lean", target(doc)], cwd=base,
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, env={**os.environ, "LEAN_PATH": base})
    print(position, d, file=local.lean.stdin, flush=True)
    if select.select([local.lean.stdout], [], [], 1800)[0] and (answer := local.lean.stdout.readline()):
        return answer.strip()
    local.lean.kill()
    del local.lean
    raise Time(d)

def passes(d, files, limit):
    """Whether the vectors pass. The line that fails is counted, so that it is tried first on later changes."""
    ok = sh(f"ulimit -v 3000000; exec ./run --stop {' '.join(files)} > out", d, limit,
            LEAN_NUM_THREADS="1", LEAN_STACK_SIZE_KB="65536")
    killers.update([] if ok else [l for l in open(f"{d}/out").readlines()[-1:] if " =>" in l])
    return ok

def others_pass(d, files):
    """After a time-out: whether no line fails that ends, by operation and then, for one that takes time, by line."""
    def ends(lines, limit):
        open(f"{d}/some", "w").writelines(lines)
        with contextlib.suppress(Time):
            return passes(d, ["some"], limit)
    ops = collections.defaultdict(list)
    for line in (l for f in files for l in open(f) if l.strip() and l[0] != "#"):
        ops[line.split()[0]].append(line)
    for lines in ops.values():
        if (ok := ends(lines, 20)) is None:
            slow = 0
            for line in lines:
                slow += (ok := ends([line], 5)) is None
                if ok is False or slow == 10:
                    break
        if ok is False:
            return False
    return True

def attempt(*args):
    try:
        return catch(*args)
    except Time:
        return "time"

def catch(doc, src, vectors, mutant, base, modules, again):
    with tempfile.TemporaryDirectory() as d:
        n, col, old, new = mutant
        lines = src.split("\n")
        position = len(("\n".join(lines[:n]) + "\n" + lines[n][:col]).encode())
        lines[n] = lines[n][:col] + new + lines[n][col + len(old):]
        os.makedirs(os.path.dirname(f"{d}/{target(doc)}"))
        open(f"{d}/{target(doc)}.lean", "w").write("\n".join(lines))
        said = [elaborate(doc, base, position, d)]
        if said == ["ok"]:
            shutil.copy(f"{base}/lean-toolchain", d)
            for m in modules:
                os.makedirs(os.path.dirname(f"{d}/{m}"), exist_ok=True)
                for e in (".olean", ".c") if m not in again else (".lean",) if m != target(doc) else ():
                    (shutil.copy if m in again else os.symlink)(f"{base}/{m}{e}", f"{d}/{m}{e}")
        if said != ["ok"] or not all(lean(d, m, 300, d, said) for m in again if m != target(doc)):
            return "bound" if re.search(BOUND, said[-1]) else "type"
        # First the lines that have caught most, without optimisation, which takes longer than they do.
        if first := [l for l, _ in killers.most_common(30)]:
            open(f"{d}/first", "w").writelines(first)
            link(d, modules, False, 0)
            with contextlib.suppress(Time):
                if not passes(d, ["first"], 20):
                    return "vectors"
        link(d, modules, not old)
        left = "survived"
        try:
            if not passes(d, vectors, int(os.environ.get("LIMIT", 120))):
                return "vectors"
        except Time:
            left = "time"
            if not others_pass(d, vectors):
                return "vectors"
        if os.environ.get("THEOREMS"):
            order = imports(f"Theorems/{doc}", source) or imports(f"Standards/{doc}/Lemmas", source)
            changed = above(order, [target(doc)])
            for m in order:
                os.makedirs(os.path.dirname(f"{d}/{m}"), exist_ok=True)
                if os.path.islink(f"{d}/{m}.olean"):
                    continue
                if m not in changed:
                    shutil.copy(f"{os.path.dirname(source(m))[:-len(os.path.dirname(m))]}.lake/build/lib/lean/{m}.olean",
                                f"{d}/{m}.olean")
                elif m != target(doc):
                    shutil.copy(source(m), f"{d}/{m}.lean")
                    with proving:
                        if not lean(d, m, 900, f"{d}:{os.environ['LEAN_PATH']}"):
                            return "theorem"
        return left

def main(doc, *vectors):
    src = open(f"{ROOT}/lean/{target(doc)}.lean").read()
    vectors = [os.path.realpath(v) for v in vectors]
    key = lambda m: (src.split("\n")[m[0]].strip(), f"{m[1]}:{m[2]}", m[3])
    keys = lambda path: {tuple(l.split("\t")[:3]) for l in open(path)} if os.path.exists(path) else set()
    explained, ms = keys(f"{ROOT}/lean/Standards/{doc}/survivors.tsv"), [m for m in dict.fromkeys(mutants(src)) if m[2] != m[3]]
    if "ONLY" in os.environ:
        ms = [m for m in ms if key(m) in keys(os.environ["ONLY"])]
    with tempfile.TemporaryDirectory() as base:
        run = functools.partial(attempt, doc, src, vectors)
        prepared = base, *prepare(doc, base, True)
        assert run((len(src.split("\n")) - 2, 0, "", ""), *prepared) == "survived", "the unchanged file does not pass"
        log = open(os.environ.get("LOG", os.devnull), "a+")
        log.seek(0)
        done = dict(l.rstrip("\n").rsplit("\t", 1) for l in log)
        version = hashlib.sha256(src.encode()).hexdigest()[:12]
        def judge(m):
            if done.get(row := repr((version, *m))) not in ("type", "bound", "vectors"):
                done[row] = run(m, *prepared)
                print(row, done[row], sep="\t", file=log, flush=True)
            return done[row]
        with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("JOBS", os.cpu_count()))) as pool:
            results = list(pool.map(judge, ms))
    for m, r in zip(ms, results):
        if r in ("survived", "theorem", "time") or r == "bound" and ":= by" in key(m)[0] or os.environ.get("VERBOSE"):
            print(*key(m), r + " explained" * (key(m) in explained), sep="\t")
    table = f"{ROOT}/lean/Standards/{doc}/survivors.tsv"
    harmful = {tuple(l.split("\t")[:3]) for l in open(table) if "\tNot harmless" in l} if os.path.exists(table) else set()
    open_ = {r for m, r in zip(ms, results) if key(m) not in explained or r == "survived" and key(m) in harmful}
    if "ONLY" not in os.environ:
        other = f"{ROOT}/lean/Standards/{doc}" + (".lean" if os.environ.get("PART") else "/Requirements.lean")
        elsewhere = {l.strip() for l in open(other)} if os.path.exists(other) else set()
        for row in {e for e in explained if e[0] not in elsewhere} - {key(m) for m, r in zip(ms, results) if r in ("survived", "theorem", "time")}:
            print("explained, but no such change is left:", *row)
            open_.add("survived")
    print(doc + os.environ.get("PART", ""), len(ms), "changes:", *(f"{k} {results.count(k)}" for k in ("type", "bound", "vectors", "theorem", "time", "survived")))
    sys.exit(1 if "survived" in open_ else 77 if "time" in open_ else 0)

if __name__ == "__main__":
    main(*sys.argv[1:])
