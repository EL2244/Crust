#!/usr/bin/env python3
"""table.py             writes the tables of README.md, DOCUMENTS.md and SOUNDNESS.md, from the files of the note
table.py check       fails if a table, or Lean quoted in README.md, differs from these files
table.py vectors     counts the lines of vectors into results/vectors.tsv (with VECTORS, see vectors.sh)
table.py changes REPORT…  takes complete reports of mutate.py into results/changes.tsv
results/acvp.tsv has the counts of a run case by case, and results/texts.tsv the copies that were read.
documents.tsv is not generated. It names the outside sources that exercise a document's own algorithms, with a
remark in brackets if they reach only a part. A "-" under agreement leaves a proof out of the ranking."""
import collections, concurrent.futures, csv, glob, os, re, subprocess, sys, tempfile
import mutate

os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
read = lambda path: open(path).read() if os.path.exists(path) else ""
tsv = lambda path: list(csv.DictReader(read(path).splitlines(), delimiter="\t", quoting=csv.QUOTE_NONE))
by = lambda path: {r["document"]: r for r in tsv(path)}
names = lambda cell: [n for n in re.split(r", (?![^()]*\))", cell) if n]
modules = sorted(os.path.basename(p)[:-5] for p in glob.glob("lean/Standards/*.lean"))
files = modules + [m + "Requirements" for m in modules if os.path.exists(f"lean/Standards/{m}/Requirements.lean")]
VERDICTS = ["type", "bound", "vectors", "theorem", "explained", "open"]
RANKS = {
    "A": "Proved equal to an outside specification, and tested on published vectors and outside implementations",
    "B": "Tested on published vectors and outside implementations",
    "C": "One kind of outside source, or sources that reach a part",
    "D": "No outside source for the document's own constructions; the vectors are written from the text or exercise borrowed functions",
}
# How a name in documents.tsv shows in the document's vectors and scripts, where it is not the name itself.
TRACE = {"text": r"text|appendi|section5", "Python": "hashlib|hmac|base64", "OpenSSL": "openssl", "Go": r"\bgo\b",
         "the RFC's code": "sample code|C code|of the code", "PARI": "pari", "NIST's examples": r"NIST's (\w+ )?examples",
         "examples in the RFCs": "examples in RFCs", "the CFRG's file": "cfrg", "RFC 4231": "4231",
         "captured connections": "captures/", "IETF Hackathon": "hackathon"}

def write(path, head, rows):
    open(path, "w").writelines("\t".join(map(str, r)) + "\n" for r in [head, *rows])

def count_vectors(doc):
    """The distinct lines, without the random ones: all of them, and those from ACVP, CAVP and Wycheproof."""
    with tempfile.TemporaryDirectory() as d:
        subprocess.run(["tools/vectors.sh", doc, d, "short", "long", "fast"], check=True)
        lines = lambda keep: {hash(l) for f in os.listdir(d) if keep(f) for l in open(f"{d}/{f}") if l[0] not in "#\n"}
        fixed = lambda f: not re.search("-(random|sample-[a-z]+)[.]vec", f)
        return doc, len(lines(fixed)), len(lines(lambda f: fixed(f) and re.search("acvp|cavp|tdes-T|wycheproof", f)))

def made(doc):
    return len({m for m in mutate.mutants(read(f"lean/Standards/{doc.replace('Req', '/Req')}.lean")) if m[2] != m[3]})

def take_changes(reports):
    rows = {d: list(r.values()) for d, r in by("results/changes.tsv").items()}
    for path, text in zip(reports, map(read, reports)):
        if not (m := re.search(r"(\w+) (\d+) changes: (.*)\n*\Z", text)) or int(m[2]) != made(m[1]):
            print("not taken, a part of the changes or another version of the file:", path)
            continue
        n = collections.Counter({k: int(v) for k, v in re.findall(r"(\w+) (\d+)", m[3])})
        why = {tuple(l.split("\t")[:3]) for l in read(f"lean/Standards/{m[1].split('Req')[0]}/survivors.tsv").splitlines()}
        for *key, verdict in (l.split("\t") for l in text.splitlines() if l.count("\t") == 3):
            if tuple(key) in why and verdict.split()[0] in n:
                n[verdict.split()[0]] -= 1; n["explained"] += 1
        n["open"] = n["time"] + n["survived"]
        rows[m[1]] = [m[1], m[2], *(n[k] for k in VERDICTS)]
    write("results/changes.tsv", ["document", "made", *VERDICTS], sorted(rows.values()))

def shared_lines(doc):
    """The share of the second text's lines of code that also stand in the first."""
    code = lambda path: [" ".join(l.split()) for l in re.sub(r"/-.*?-/|--[^\n]*|Second", "", read(path), flags=re.S).split("\n")
                         if len(l.strip()) > 12 and not re.match("import|open|namespace|end |variable", l)]
    first, second = set(code(f"lean/Standards/{doc}.lean")), code(f"second/lean/Standards/{doc}Second.lean")
    return round(100 * sum(l in first for l in second) / len(second)) if second else None

def document(r):
    doc = r["document"]
    rows, source = tsv(f"lean/Standards/{doc}/clauses.tsv"), read(f"lean/Standards/{doc}.lean")
    title = re.search(r"^# (?:ITU-T )?(.*?),.*?\(([^()]*\d{4})\)", source, re.S | re.M)
    files = [f"vectors/{doc}/README.md", f"vectors/{doc}/sources.tsv", f"tools/random/{doc}.py"]
    seen = "".join(map(read, files))
    seen += "".join(read(f"vectors/{d}/README.md") + read(f"tools/random/{d}.py") for d in set(re.findall(r"(?:Rfc|Sp|Fips)\w+", seen)))
    for n in names(r["vectors"]) + names(r["implementations"]):
        n = n.split(" (")[0]
        assert re.search(TRACE.get(n, re.escape(n)), seen, re.I), f"{doc}: {n} is not in {files}"
    agree = [(o, p) for o in ("verified-garbage", "SymCrypt", "wychelean") for p in sorted(glob.glob(f"references/{o.lower()}/Agree/{doc}.lean") or glob.glob(f"references/{o.lower()}/Agree/{doc}/"))]
    whole = [any("(" not in n for n in names(r[k])) for k in ("vectors", "implementations")]
    own = "".join(read(p) for top in ("lean/Standards", "theorems/Theorems") for p in glob.glob(f"{top}/{doc}.lean") + glob.glob(f"{top}/{doc}/**/*.lean", recursive=True))
    proved = {n.split(".")[-1] for n in re.findall(r"\btheorem (\S+)", own)}
    kinds = collections.defaultdict(set)
    for row in rows:
        kinds[row["clause"]].add(row["kind"])
    return r | dict(name=title[1].replace("Revision", "Rev."), edition=title[2], lines=(source + read(f"lean/Standards/{doc}/Requirements.lean")).count("\n"), kinds=kinds,
        theorems=len({n for row in rows if row["kind"] == "proved" for n in row["leanNames"].split() if n.split(".")[-1] in proved}),
        agree=agree, shared=shared_lines(doc),
        rank="A" if all(whole) and agree and r["agreement"] != "-" else "B" if all(whole) else
             "C" if r["vectors"] or r["implementations"] else "D")

def table(head, rows):
    align = ["--:" if h.endswith(" ") else "---" for h in head]
    return "".join(f"| {' | '.join(f'{c:,}' if isinstance(c, int) else c for c in r)} |\n" for r in [[h.strip() for h in head], align, *rows])

def blocks():
    docs = [document(r) for r in tsv("tools/documents.tsv")]
    assert sorted(d["document"] for d in docs) == [m for m in modules if re.search(r"\d", m)]
    vectors, texts = by("results/vectors.tsv"), by("results/texts.tsv")
    changes = {m: r for m, r in by("results/changes.tsv").items() if int(r["made"]) == made(m)}
    def specifications(d):
        part = f" ({d['agreement']})" if d["agreement"] not in ("", "-") else ""
        proved = ", ".join(f"[{o}]({p})" for o, p in d["agree"] if d["agreement"] != "-")
        edge = ", ".join(f"[{o}]({p})" for o, p in d["agree"] if d["agreement"] == "-")
        return "; ".join(x for x in (proved and f"= {proved}{part}", edge and f"{edge} (the modes under it)", d["run"]) if x)
    def row(d):
        doc = d["document"]
        own = [changes.get(f) for f in files if f.split("Req")[0] == doc]
        c = all(own) and {k: sum(int(r[k]) for r in own) for k in ("made", "explained")}
        return [f"[{d['name']}](lean/Standards/{doc}.lean), {d['subject']}", f"[{len(d['kinds'])}](lean/Standards/{doc}/clauses.tsv)",
                d["theorems"], f"[{int(vectors[doc]['lines']):,}](vectors/{doc}/)",
                f"{int(c['made']):,}" + f" ([{c['explained']}](lean/Standards/{doc}/survivors.tsv))" * bool(int(c["explained"])) if c else "",
                d["vectors"], d["implementations"], specifications(d)]
    out = {"documents": "\n".join(f"**{k}. {text}** ({sum(d['rank'] == k for d in docs)})\n\n" + table(
        ["Document", "Clauses ", "Theorems ", "Vectors ", "Mutants ", "Published vectors", "Implementations", "Specifications"],
        [row(d) for d in docs if d["rank"] == k]) for k, text in RANKS.items())}
    cell = lambda family, ranks: "<br>".join(f"[{d['name']}](lean/Standards/{d['document']}.lean) {d['subject']}" + " (D)" * (d["rank"] == "D")
                                             for d in docs if d["family"] == family and d["rank"] in ranks)
    out["families"] = table(["", "A", "B", "C, D"], [[f"**{f}**", *(cell(f, r) for r in ("A", "B", "CD"))] for f in dict.fromkeys(d["family"] for d in docs)])
    total = lambda key, rows=docs: sum(int(r[key]) for r in rows)
    having = lambda *ks: sum(bool(kinds & set(ks)) for d in docs for kinds in d["kinds"].values())
    only = lambda k: sum(min(kinds, key="defined proved omitted elsewhere guidance".index) == k for d in docs for kinds in d["kinds"].values())
    count = lambda pattern: sum(read(p).count("\n") for p in glob.glob(pattern, recursive=True))
    folders = collections.defaultdict(lambda: [0, 0])
    for r in tsv("results/acvp.tsv"):
        folders[r["folder"]] = [max(folders[r["folder"]][0], int(r["passed"])), int(r["cases"])]
    starts = lambda *p: sum(d["document"].startswith(p) for d in docs)
    alike = lambda d: d["shared"] >= 20
    second = [d for d in docs if d["shared"] is not None]
    out["lead"] = (f"It covers {len(docs)} documents: {starts('Fips', 'Sp')} publications of NIST, {starts('Rfc')} RFCs "
                   "(CFRG's among them), SEC 1 and the part of X.690 that keys need.\n")
    out["sizes"] = table(["", "Size ", ""], [
        ["Lines of definitions", total("lines"), "without lemmas and theorems"],
        ["Clauses", having(*"defined proved guidance elsewhere omitted".split()),
         f"{having('defined', 'proved'):,} defined or proved, {only('guidance'):,} guidance, {only('elsewhere'):,} elsewhere, {only('omitted'):,} omitted"],
        ["Theorems", total("theorems"), "named in the clause tables"],
        ["Lines of vectors", total("lines", vectors.values()),
         f"summed over the documents, some of which share files; {total('validation', vectors.values()):,} from ACVP, CAVP and Wycheproof"],
        ["Mutants", total("made", changes.values()), f"{total('made', changes.values()) - total('explained', changes.values()) - total('open', changes.values()):,} caught, "
         f"{total('explained', changes.values()):,} explained" + f", {total('open', changes.values()):,} open" * bool(total("open", changes.values()))
         + f", in {len(changes)} of {len(files)} files" * (len(changes) < len(files))],
        ["Documents proved equal to an outside specification", sum(d["rank"] == "A" for d in docs), f"by {count('references/*/claims.lock'):,} theorems, lemmas included"],
        ["Documents with a second text", len(second), f"{sum(map(alike, second))} of these share a fifth or more of their lines with the first"],
    ])
    out["changes"] = table(["Verdict", "Mutants ", "Share "], [[k, total(k, changes.values()),
        f"{100 * total(k, changes.values()) / total('made', changes.values()):.1f}%"] for k in VERDICTS if total(k, changes.values())])
    out["acvp"] = (f"Of the {sum(n for _, n in folders.values()):,} cases in {len(folders)} complete files, "
                   f"{sum(p for p, _ in folders.values()):,} are run and pass.\n")
    out["texts"] = table(["Document", "Edition", "Copy", "Errata", "Second text", "No outside vector or implementation for"], [
        [d["name"], d["edition"], texts[d["document"]]["copy"], texts[d["document"]]["errata"],
         "" if d["shared"] is None else f"[{'alike' if alike(d) else 'other form'}](second/lean/Standards/{d['document']}Second.lean)", d["without"]] for d in docs])
    return out

def pages(check):
    new, bad = blocks(), []
    for page in "README.md", "DOCUMENTS.md", "SOUNDNESS.md":
        text = re.sub(r"(<!-- (\w+) -->\n).*?(<!-- end -->)", lambda m: f"{m[1]}\n{new[m[2]]}\n{m[3]}", read(page), flags=re.S)
        bad += [page] * (text != read(page))
        if not check:
            open(page, "w").write(text)
    for path, quoted in re.findall(r"<!-- from (\S+) -->\n+```lean\n(.*?)```", read("README.md"), re.S):
        assert quoted in read(path), f"README.md does not quote {path}"
    sys.exit(f"differs: {bad}" if check and bad else 0)

if __name__ == "__main__":
    mode = sys.argv[1:2]
    if mode == ["vectors"]:
        with concurrent.futures.ProcessPoolExecutor(4) as pool:
            write("results/vectors.tsv", ["document", "lines", "validation"], pool.map(count_vectors, [m for m in modules if re.search(r"\d", m)]))
    elif mode == ["changes"]:
        take_changes(sys.argv[2:])
    else:
        pages(mode == ["check"])
