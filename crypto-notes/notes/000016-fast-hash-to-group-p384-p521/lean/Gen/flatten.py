#!/usr/bin/env python3
"""Rewrites code/c/maps.c, after the preprocessor, in the subset of C that the reader (TCB/ReadC.lean) takes.

Structures of words become arrays, functions get the curve's prefix, and the routines that are only
declared get a body of zeros, which the reading leaves open.  Statements and expressions pass unchanged; the reader
refuses what it does not know.  Usage: flatten.py CURVE BACKEND [--linked | --runs]; with --linked the result links with
the rest of the code, and with --runs the source is code/c/runs.c.  SOURCE names another folder than code/c.
"""
import os, re, subprocess, sys

curve, backend, linked = sys.argv[1], sys.argv[2], "--linked" in sys.argv
source = "runs.c" if "--runs" in sys.argv else "maps.c"
here = os.path.dirname(os.path.abspath(__file__))
HELPERS = {"hide", "choose", "shrd", "mulw", "ld"}  # words.h; the reader knows them by name
IN_PLACE = ("fe_add", "fe_sub", "fe_tighten", "fe_to_words", "fe_from_words", "invert_is_square")  # as the headers say
HARMLESS = r"always_inline|unused|aligned\(64\)|visibility\(\"\w+\"\)|[, ]"  # attributes
W = {"384": 6, "521": 9}[curve]
SUFFIX = {"portable": "portable", "adx": "x86", "ifma": "x86", "a64": "a64"}

folder = os.environ.get("SOURCE", here + "/../../code/c")
cc = ["cc", "-nostdinc", f"-I{here}/include", f"-DCURVE={curve}", f"-DBACKEND_{backend.upper()}", f"{folder}/{source}"]
run = lambda *flags: subprocess.run(cc + list(flags), check=True, capture_output=True, text=True).stdout
# Conditions name only the build, or a machine or compiler on which the text does not depend; linked.sh tries those of words.h.
for file in re.findall(rf"{re.escape(folder)}/\S+", run("-MM")):
    plain = re.sub(r"/\*.*?\*/|//.*?$", " ", open(file).read().replace("\\\n", ""), flags=re.S | re.M)
    assert "%:" not in plain and "??" not in plain, file
    more = os.path.basename(file).upper().replace(".", "_") + "|__OPTIMIZE__|__AVX__|UNROLL" * file.endswith("/words.h")
    for line in re.findall(r"^\s*#\s*(?:if|el)(.*)", plain, flags=re.M):
        assert re.fullmatch(rf"((if|se|n?def|ifn?def|defined|CURVE|BACKEND_\w+|FE_CHECK|__x86_64__|__clang__|{more}|\d+)\b|[\s()!&|=])*", line), line
[text] = {re.sub(r"^#pragma GCC (unroll|diagnostic).*\n", "", run("-E", "-P", a + "__x86_64__", b + "__clang__"), flags=re.M)
          for a in ("-D", "-U") for b in ("-D", "-U")}
text = re.split(r"static inline[^;{}]* copy_bytes\(", text)[0]  # the entries end here
assert source == "runs.c" or "__attribute__((aligned(64))) fe2[1];" in text  # as the kernels for pairs need
text = re.sub(rf"__extension__|__attribute__\(\(({HARMLESS})*\)\)", "", text)
assert "__attribute__" not in text and "typedef unsigned __int128 u128;" in text and "typedef uint64_t mask;" in re.findall(r"typedef [^;]* mask;", text + "typedef uint64_t mask;")[0]
tokens = re.findall(r'"(?:[^"\\]|\\.)*"|\w+|<<=|>>=|->|<<|>>|\+\+|--|&&|\|\||[-+*/%&|^!=<>]=|\S', text)
helpers = open(f"{here}/../../code/c/field/helpers.h").read()
taken = set(re.findall(r"^(?:FASTP_INLINE \w+|#define) ([a-z]\w*)\(", helpers, flags=re.M)) | {"u8", "u64", "carry", "halves", "two"}


def split(ts, at):
    """Cuts at the separators outside brackets; a function ends with its body."""
    out, depth, body = [[]], 0, False
    for t in ts:
        body = body or depth == 0 and t == "{" and out[-1][-1] in (")", "else")
        depth += (t in "([{") - (t in ")]}")
        if depth == 0 and t == at:
            out.append([])
            continue
        out[-1].append(t)
        if depth == 0 and body:
            out, body = out + [[]], False
    return [x for x in out if x]


def value(ts):
    assert all(re.fullmatch(r"\d+|[-+*()]", t) for t in ts), ts
    return eval("".join(ts))


WORDS = {"v": 0}
sizes, members, declared, done, tables, bodies, used = {}, {}, {}, {}, [], [], []


def name(f):
    if f.startswith("fastp"):  # a field routine has one contract, whichever of its versions the backend links
        return re.sub(r"_(portable|x86|a64)$", "_" + SUFFIX[backend], f)
    return f if f.startswith(f"p{curve}_") else f"p{curve}_" + f.removeprefix(f"h2g{curve}_")


def parameter(p):
    """[const, type, name, length]: length None for a word, 0 for a pointer."""
    const, p = p[0] == "const", p[p[0] == "const":]
    if p[0] in sizes:
        assert len(p) == (2 if members[p[0]] == WORDS else 3), p
        return [const, p[0], p[-1], sizes[p[0]]]
    kind = {"mask": "uint64_t"}.get(p[0], p[0])
    assert p[1] != "*" or len(p) == 3, p
    return [const, kind, p[2], 0] if p[1] == "*" else [const, kind, p[1], value(p[3:-1]) if len(p) > 2 else None]


def signature(f, ret, ps, restrict=False):
    show = lambda c, t, x, n: f"{'const ' * c}{'uint64_t' if t in sizes else t} {x}" + (f"[{'restrict ' * (restrict and not c)}{n}]" if n else "")
    return f"{ret} {f}({', '.join(show(*p) for p in ps)})"


def argument(a):
    """An array with an offset becomes the address of an element."""
    return ["&", a[0], "[", str(value(a[2:])), "]"] if a[1:2] == ["+"] else a


def statement(s, scope):
    if s[0] in ("for", "if", "else"):
        k = s.index("{")
        assert set(re.findall(r"[A-Za-z_]\w*", " ".join(s[1:k]))) <= public | {"size_t", "i"}, s  # no condition on data
        return " ".join(s[:k]) + " { " + " ".join(statement(x, scope) for x in split(s[k + 1:-1], ";")) + " }"
    if s[0] in sizes:  # a declaration of structures
        zero = s[2:] == list("={{{0}}}")
        names = [s[1]] if zero else s[1::2]
        assert zero or set(s[2::2]) <= {","}
        scope.update((x, s[0]) for x in names)
        return " ".join(f"uint64_t {x}[{sizes[s[0]]}]{' = {0}' * zero};" for x in names)
    if s[0] == "uint64_t" and s[2:3] == ["="] and set() < set(re.findall(r"[A-Za-z_]\w*", " ".join(s[3:]))) <= public:
        public.add(s[1])
    assert s[0] not in public and "?" not in s and set(re.findall(r"[A-Za-z_]\w*", " ".join(re.findall(r"\[.*?\]", " ".join(s))))) <= {"i"}, s
    out, i = [], 0
    while i < len(s):
        kind = scope.get(s[i])
        if s[i + 1:i + 2] in (["->"], ["."]):  # a member
            out += [s[i]] if s[i + 2] == "v" and members[kind] == WORDS else ["&", s[i], "[", str(members[kind][s[i + 2]]), "]"]
            i += 3
        elif s[i] == "&" and s[i - 1] in "(,":  # the address of a structure
            assert scope[s[i + 1]] in sizes and s[i + 2] in ",)"
            i += 1
        else:
            out.append({"mask": "uint64_t"}.get(s[i], s[i]))
            i += 1
    out = re.sub(r"([(,]) \( (\w+) \) (?=[),])", r"\1 \2 ", " ".join(out)).split()  # here(a) is (a)
    k = out.index("(") - 1 if "(" in out else 0
    f = out[k]
    if f in done or f in declared:  # a call
        if f not in done and f not in used:
            used.append(f)
        formals = done.get(f) or declared[f][1]
        args = [argument(a) if p[3] else a for a, p in zip(split(out[k + 2:-1], ","), formals, strict=True)]
        return " ".join(out[:k] + [name(f)]) + "(" + ", ".join(" ".join(a) for a in args) + ");"
    if out[0] == "uint64_t" and out[2:3] == ["["]:
        out[3:out.index("]")] = [str(value(out[3:out.index("]")]))]
    return " ".join(out) + ";"


for item in split(tokens, ";"):
    if item[:2] == ["typedef", "struct"] and item[3] in ("uint64_t", "fe"):
        end = item.index("}")
        if item[3] == "uint64_t":  # { uint64_t v[n]; } name[1]
            assert item[4:6] == ["v", "["] and item[end + 2:] == list("[1]")
            sizes[item[end + 1]], members[item[end + 1]] = value(item[6:end - 2]), WORDS
        else:  # { fe a, b, c; } name
            assert set(item[5:end - 1:2]) == {","} and len(item) == end + 2
            members[item[-1]] = {x: W * i for i, x in enumerate(item[4:end:2])}
            sizes[item[-1]] = W * len(members[item[-1]])
    elif item[:3] == ["static", "const", "fe"]:
        assert item[4:8] == list("={{{") and item[-3:] == list("}}}")
        tables.append((item[3], f"static const uint64_t {item[3]}[{W}] = {{{''.join(item[8:-3])},}};"))
    elif "(" in item and item[0] in ("static", "void", "uint64_t"):
        while item[0] in ("static", "inline"):
            item = item[1:]
        assert not (taken - HELPERS) & set(item), item  # names that the reader keeps for itself
        ret, f = {"mask": "uint64_t"}.get(item[0], item[0]), item[1]
        if f in HELPERS:
            continue
        if item[-1] == ")":
            declared[f] = ret, [[c, t, x, W if n == 0 else n] for c, t, x, n in map(parameter, split(item[3:-1], ","))]
            continue
        assert not f.startswith("fastp"), f
        assert name(f) not in {name(g) for g in [*declared, *done] if g != f}, f
        done[f] = ps = [parameter(p) for p in split(item[3:item.index("{") - 1], ",")]
        scope = {x: "fe" for x, _ in tables} | {p[2]: p[1] for p in ps}
        public = {"n"} if f.endswith("run_sqr") else set()  # the count of squarings, and what is computed from it alone
        kind = "FASTP_PUBLIC " if [p[2] for p in ps] == ["out", "in"] else "FASTP_STATIC "  # entries: the result may overlap the input
        body = [statement(s, scope) for s in split(item[item.index("{") + 1:-1], ";")]
        bodies.append(kind + signature(name(f), ret, ps) + " {\n" + "".join(f"  {s}\n" for s in body) + "}")
    else:  # other declarations must define nothing that runs
        assert item[0] in ("typedef", "enum", "struct", "extern", "int") and "){" not in "".join(item), item

print("/* Written by flatten.py. */")
for f in used:
    ret, ps = declared[f]
    if linked:
        print(f"{signature(f, ret, ps)};\n#define {name(f)} {f}" * (name(f) != f) or signature(f, ret, ps) + ";")
        continue
    zeros = "".join(f" for (size_t i = 0; i < {n}; i++) {{ {x}[i] = ({t})0; }}" for c, t, x, n in ps if n and not c)
    print(f"FASTP_STATIC {signature(name(f), ret, ps, not any(x in f for x in IN_PLACE))} {{{zeros}{' return (uint64_t)0;' * (ret != 'void')} }}")
print("\n".join([t for _, t in tables] + bodies))
