#!/usr/bin/env python3
"""Print the counts of the paper from designs.csv and grades.csv.

With --tables, write the two tables of Appendix B instead.
"""
import csv
import re
import sys
from pathlib import Path


def read(name):
    with open(Path(__file__).with_name(name), encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


GRADES = {row["id"]: row for row in read("grades.csv")}
DESIGNS = [{**GRADES[row["id"]], **row} for row in read("designs.csv")]
SUBMISSIONS = [d for d in DESIGNS if d["sample"] != "ePrint"]
PROPOSALS = [d for d in DESIGNS if d["sample"] == "ePrint"]

# The broken generic proposals that are also submissions.
SAME_DESIGN = {"2016/1194": "nist2017-rqc", "2022/1665": "korea2022-gcksign"}

# The words by which a description names a lattice problem.
LATTICE = re.compile(r"lattice|learning.with.(errors|rounding)|\b(LWE|LWR|NTRU)\b"
                     r"|short f, g|compact knapsack")


def answers(d, question):
    return d[question + "_1"], d[question + "_2"]


def grade(d, question="STRUCT"):
    """The mean of the two grades, with halves rounded up."""
    return (sum(map(int, answers(d, question))) + 1) // 2


def special(d):
    return grade(d) >= 4


def broken(d):
    return d["outcome"] == "broken"


def weakened(d):
    return d["outcome"] == "weakened"


def any_trouble(d):
    return d["outcome"] != "none" or d["flaw"] != ""


def attack_is(d, *kinds):
    return any(kind in d["attack"].split() for kind in kinds)


def same_side(d):
    first, second = map(int, answers(d, "STRUCT"))
    return (first >= 4) == (second >= 4)


def has(question):
    """A feature is present if one grader says yes and the other yes or unclear."""
    return lambda d: "y" in answers(d, question) and "n" not in answers(d, question)


def hides_or_hints(d):
    return has("PLANT")(d) or has("HINT")(d)


def special_in_other_run(d):
    return grade(d, "OTHER_STRUCT" if d["OTHER_STRUCT_1"] else "STRUCT") >= 4


def uses_lattices(d):
    return LATTICE.search(d["description"]) is not None


def count(designs, event=broken):
    return sum(map(event, designs)), len(designs)


def split(designs, event=broken, by=special):
    """The counts with and without a property."""
    return (count([d for d in designs if by(d)], event),
            count([d for d in designs if not by(d)], event))


def both(event=broken, by=special, among=lambda d: True):
    return sum((split([d for d in sample if among(d)], event, by)
                for sample in (SUBMISSIONS, PROPOSALS)), ())


def risk_ratio(strata):
    """The Mantel-Haenszel ratio of the risks of special and generic designs."""
    above = below = 0
    for designs in strata:
        (a, m), (b, n) = split(designs)
        above += a * n / (m + n)
        below += b * m / (m + n)
    return above / below


OTHER_COUNTS = [
    ("Broken", both()),
    ("Broken by an attack that is polynomial or was run",
     both(lambda d: broken(d) and attack_is(d, "polynomial", "run"))),
    ("Has a polynomial or quasi-polynomial attack",
     both(lambda d: attack_is(d, "polynomial", "quasi-polynomial"))),
    ("Broken or weakened", both(lambda d: broken(d) or weakened(d))),
    ("Broken, weakened or has a protocol flaw", both(any_trouble)),
    ("Broken, leaving out entries with a remark", both(among=lambda d: not d["remark"])),
    ("Broken, where the graders chose the same side", both(among=same_side)),
    ("Broken, with the grades of the other run", both(by=special_in_other_run)),
    ("Broken, with every trapdoor or hint called special",
     both(by=lambda d: special(d) or hides_or_hints(d))),
]

OTHER_FEATURES = [
    ("Special (grade 4 or 5)", both()),
    ("No reduction from an older, generic problem", both(by=lambda d: not has("RED")(d))),
    ("Hidden structure or extra information", both(by=hides_or_hints)),
    ("Public key not close to uniform", both(by=lambda d: not has("DENSE")(d))),
    ("Relations of low degree", both(by=has("LOWDEG"))),
    ("Problem under eight years old", both(by=lambda d: sum(map(float, answers(d, "AGE"))) < 16)),
    ("Secret acts as a group element", both(by=has("SYM"))),
    ("No noise", both(by=lambda d: not has("NOISE")(d))),
    ("A ring or an extension field", both(by=has("RING"))),
]


def show(label, counts):
    print(f"  {label:54}" + "".join(f"{f'{k}/{n}':>9}" for k, n in counts))


def write_table(name, columns, rows):
    """A LaTeX table with two columns of counts for each sample."""
    lines = [r"\begin{tabular}{@{}lr@{ }rr@{ }rr@{ }rr@{ }r@{}}", r"\toprule",
             r"&\multicolumn{4}{c}{submissions}&\multicolumn{4}{c}{proposals}\\",
             r"\cmidrule(lr){2-5}\cmidrule(l){6-9}",
             "".join(r"&\multicolumn{2}{c}{%s}" % c for c in columns * 2) + r"\\", r"\midrule"]
    for label, counts in rows:
        cells = [rf"&{k}/{n}&({100 * k / n:.0f}\%)" for k, n in counts]
        lines.append(label + "".join(cells) + r"\\")
    lines += [r"\bottomrule", r"\end{tabular}", ""]
    (Path(__file__).resolve().parent.parent / "tex" / name).write_text("\n".join(lines))


def main():
    assert all(int(d["grade"]) == grade(d) for d in DESIGNS)

    print("By grade: submissions broken, weakened; proposals broken, weakened")
    for g in range(1, 6):
        show(f"Grade {g}", [count([d for d in sample if grade(d) == g], event)
                            for sample in (SUBMISSIONS, PROPOSALS) for event in (broken, weakened)])

    print("Submissions special, generic; proposals special, generic")
    for row in OTHER_COUNTS:
        show(*row)
    show("Weakened", both(weakened))
    show("Has a protocol flaw", both(lambda d: d["flaw"] != ""))
    show("Has a reduction", both(has("RED")))
    show("No outside analysis found", both(lambda d: d["analyzed"] == "no"))
    show("Breaks that came by the end of the next year",
         both(lambda d: int(d["attack_year"]) <= int(d["year"]) + 1, among=broken))
    show("Broken in 2026, of those unbroken until then",
         both(among=lambda d: not broken(d) or d["attack_year"] == "2026"))
    show("The same, where neither grader recalled the fate",
         split([d for d in PROPOSALS if "y" not in answers(d, "knows")
                and (not broken(d) or d["attack_year"] == "2026")]))
    show("The same, among proposals of 2024 and 2025",
         split([d for d in PROPOSALS if int(d["year"]) >= 2024
                and (not broken(d) or d["attack_year"] == "2026")]))
    reports = [d["source"] for d in PROPOSALS if broken(d) and d["attack_year"] == "2026"]
    print("Sources of those breaks:", *sorted(reports, key=lambda r: int(r.split("/")[1])))

    print("Broken: submissions with, without the feature; proposals with, without")
    for row in OTHER_FEATURES:
        show(*row)

    print("Broken: special, generic")
    for name in ("NIST 2017", "Korea 2022", "NIST 2023"):
        show(name, split([d for d in DESIGNS if d["sample"] == name]))
    show("Proposals whose fate neither grader recalled",
         split([d for d in PROPOSALS if "y" not in answers(d, "knows")]))
    show("Proposals that neither grader could name",
         split([d for d in PROPOSALS if answers(d, "rec") == ("", "")]))
    shor = ("factoring-based", "discrete-log/pairing/class group")
    show("Proposals, counting Shor's algorithm",
         split(PROPOSALS, lambda d: broken(d) or d["family"] in shor))

    print("The graders: submissions, proposals")
    for label, event in (("Same grade", lambda d: len(set(answers(d, "STRUCT"))) == 1),
                         ("Same side", same_side),
                         ("Both offered a name", lambda d: "" not in answers(d, "rec")),
                         ("Graded in the other run", lambda d: d["OTHER_STRUCT_1"] != ""),
                         ("Changed sides between the runs",
                          lambda d: special(d) != special_in_other_run(d))):
        show(label, [count(SUBMISSIONS, event), count(PROPOSALS, event)])
    print("Broken proposals whose fate a grader recalled: {} of {}".format(
        *count([d for d in PROPOSALS if broken(d)], lambda d: "y" in answers(d, "knows"))))

    print("Generic designs of both samples, broken: with, without the feature")
    generic = [d for d in DESIGNS if not special(d)]
    show("A ring or an extension field", split(generic, by=has("RING")))
    show("Grade 1", split(generic, by=lambda d: grade(d) == 1))
    entries = [d["id"] for d in generic if broken(d)]
    assert set(SAME_DESIGN) | set(SAME_DESIGN.values()) <= set(entries)
    print(f"Broken generic designs: {len(entries)} entries, "
          f"{len({SAME_DESIGN.get(e, e) for e in entries})} different designs")
    disguised = [d for d in SUBMISSIONS if hides_or_hints(d) and not has("RED")(d)]
    print("Submissions with a trapdoor or hint and no reduction: {} of {} broken, {} weakened".format(
        *count(disguised), count(disguised, weakened)[0]))
    print("Generic submissions that use lattices: {} of {}".format(
        *count([d for d in SUBMISSIONS if not special(d)], uses_lattices)))

    families = {d["family"] for d in PROPOSALS}
    strata = [[d for d in PROPOSALS if d["family"] == f] for f in families]
    named = [s for s in strata if s[0]["family"] not in ("other", "other multivariate")]
    print(f"Risk ratio among the proposals: {risk_ratio([PROPOSALS]):.1f} overall, "
          f"{risk_ratio(strata):.1f} within {len(families)} families, "
          f"{risk_ratio(named):.1f} without the two families of leftovers")


if __name__ == "__main__":
    if sys.argv[1:] == ["--tables"]:
        write_table("table-counts.tex", ("special", "generic"), OTHER_COUNTS)
        write_table("table-features.tex", ("with", "without"), OTHER_FEATURES)
    else:
        main()
