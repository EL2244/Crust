#!/usr/bin/env python3
"""clauses.py outline TEXT URL   prints the numbered clauses of a document: lean/Standards/DOC/outline.tsv
                              (a draft: extracted text loses headings, so it is completed by hand)
clauses.py check DOC < AUDIT   checks clauses.tsv against the outline, the Lean source and Audit.lean's list"""
import csv, os, re, sys

LEAN = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "lean", "Standards")
ID = r"(?:\d+|[A-Z])(?:\.\d+)*"
SECTION = [rf"(?:Appendix )?({ID})[.:]? +\S.*?\.(?: ?\.){{3,}} *\d+",  # a line of the table of contents
           rf"(?:Appendix )?({ID})\.  \S.*"]                          # a heading of an RFC
NUMBERED = r"(Algorithm|Table|Figure) (\d+|[A-Z]\.?\d+)[:.]? +\S.*"
EQUATION = r".*\S +\(((?:[A-Z]\.)?\d+(?:\.\d+)*)\)"

def outline(path, url):
    data = open(path, "rb").read()
    print(f"# {url}")
    clauses, steps = {}, None
    for line in data.decode().splitlines():
        s = line.strip()
        if m := re.fullmatch(SECTION[0], s) or "rfc" in url and re.fullmatch(SECTION[1], line.rstrip()):
            clauses.setdefault(m[1], [])
        elif (m := re.fullmatch(NUMBERED, s)) and re.match(r"\w+ \S+?[:.] |Algorithm \d+ \S+\(", s):
            steps = clauses.setdefault(f"{m[1]} {m[2]}", [])
            steps = steps if m[1] == "Algorithm" else None
        elif m := re.fullmatch(EQUATION, s):
            clauses.setdefault(f"Equation {m[1]}", [])
        elif steps is not None and (m := re.match(r"(\d+|[a-z])[.:]\s", s)):
            # A step is taken only if it is the next number or the next letter.
            n, letter = re.fullmatch(r"(\d*)([a-z]?)", steps[-1] if steps else "0").groups()
            if m[1] == str(int(n) + 1):
                steps.append(m[1])
            elif steps and m[1] == chr(ord(letter or "`") + 1):
                steps.append(n + m[1])
    for clause, steps in clauses.items():
        print(f"{clause}\t{' '.join(steps)}")

def check(doc):
    faults = []
    names = {r[1]: r for r in csv.reader(sys.stdin, delimiter="\t")}
    full = any(m.startswith("Theorems.") for _, _, m, _ in names.values())
    rows = list(csv.DictReader(open(f"{LEAN}/{doc}/clauses.tsv"), delimiter="\t", quoting=csv.QUOTE_NONE))
    listed = [l.rstrip("\n").split("\t") for l in open(f"{LEAN}/{doc}/outline.tsv") if l[0] != "#"]
    more = f"{LEAN}/{doc}/Requirements.lean"
    source = open(f"{LEAN}/{doc}.lean").read() + (open(more).read() if os.path.exists(more) else "")
    for clause, steps in listed:
        # A clause numbered n follows one numbered n - 1, and a subsection follows its section.
        if m := re.fullmatch(r"(.*?)(\d+)", clause):
            before = m[1] + str(int(m[2]) - 1) if int(m[2]) > 1 else m[1].rstrip(".") if " " not in clause else ""
            if before and before not in [c for c, _ in listed]:
                faults.append(f"{before}: not in the outline, which has {clause}")
        if not any(r["clause"] == clause for r in rows):
            faults.append(f"{clause}: no row")
        if any(r["clause"] == clause and r["kind"] == "defined" for r in rows):
            # The steps are comments such as "-- 3a., 3b." under docstrings that begin with the clause.
            text = "".join(re.findall(rf"/-- {re.escape(clause)}(?!\w|\.\w).*?(?=\n/-|\Z)", source, re.S))
            marked = " ".join(re.findall(r"(?:^| )-- ((?:\w+\.,? ?)+)", text, re.M)).replace(",", "").split()
            whole = [s for s in steps.split() if s + "a" not in steps.split()]
            faults += [f"{clause}: no step {s}" for s in whole if s + "." not in marked]
    named = set()
    for r in rows:
        clause, kind, departure = r["clause"], r["kind"], r["departure"]
        these = [f"Standards.{n}" if f"Standards.{n}" in names and f"Standards.{doc}.{n}" not in names else f"Standards.{doc}.{n}"
                 for n in r["leanNames"].split()]
        named.update(these)
        if clause not in [c for c, _ in listed]:
            faults.append(f"{clause}: not in the outline")
        if kind not in ("defined", "proved", "guidance", "elsewhere", "omitted"):
            faults.append(f"{clause}: kind {kind}")
        if (kind in ("defined", "proved")) != bool(these):
            faults.append(f"{clause}: names belong to the kinds defined and proved")
        if kind in ("elsewhere", "omitted") and not departure:
            faults.append(f"{clause}: no place or reason")
        if kind == "proved" and full and not any(names.get(n, [""])[0] == "theorem" for n in these):
            faults.append(f"{clause}: no theorem")
        for n in these:
            if n not in names:
                if kind == "defined" or full:
                    faults.append(f"{clause}: {n} does not exist")
            elif kind == "proved" and (names[n][2].startswith("Theorems.") or not full and n.count(".") == 1):
                pass  # a theorem or a definition that its statement needs, or a shared name in place of one not loaded
            elif names[n][0] != {"defined": "definition", "proved": "theorem"}.get(kind):
                faults.append(f"{clause}: {n} is a {names[n][0]}")
            elif kind == "defined" and names[n][3] and not departure:
                faults.append(f"{clause}: {n} has a default ({names[n][3]}) and the row does not say why it is safe")
    for kind, n, module, _ in names.values():
        ours = module in (f"Standards.{doc}", f"Standards.{doc}.Requirements") or kind == "theorem" and (module + ".").startswith(f"Theorems.{doc}.")
        if ours and n not in named:
            faults.append(f"{n}: in no row")
    print("\n".join(faults) or f"{doc}: {len(listed)} clauses, {len(rows)} rows, {len(named)} names"
          + ("" if full else " (theorems that need Mathlib not looked up)"))
    sys.exit(bool(faults))

if __name__ == "__main__":
    {"outline": outline, "check": check}[sys.argv[1]](*sys.argv[2:])
