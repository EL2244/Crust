#!/usr/bin/env python3
"""Refills the tables of proofs.md, each of which sits between two HTML comments."""
import re
from pathlib import Path

import voleith as V


def table(head, rows):
    return "\n".join("| " + " | ".join(map(str, r)) + " |" for r in [head, ["---"] * len(head), *rows])


def ms(x):
    return f"{float(f'{x:.2g}'):,g}"


def error(got, pub):
    return "0" if got == pub else f"{got / pub - 1:+.1%}"


def paired(rows):
    """The small and fast sets of one scheme share a line."""
    for a, b in zip(rows[::2], rows[1::2]):
        times = " / ".join(f"{r[1].prove_ms / r[3][0] - 1:+.0%}" for r in (a, b)) if a[3] else ""
        yield (re.sub(r"(-short|s)$", "", a[0]), f"{a[1].bytes:,} / {b[1].bytes:,}", f"{a[2]:,} / {b[2]:,}",
               f"{error(a[1].bytes, a[2])} / {error(b[1].bytes, b[2])}", times, a[4])


budgets = (0.5, 10, 100, 1000)
vole = V.validation()
out = dict(
    vole=table(["Witness bits, degree", "small", "fast"] + [f"within {b:,} ms" for b in budgets], [
        [f"{w:,}, {d}"] + [f"{p.bytes:,} ({ms(p.prove_ms)} ms)" for pr in ("small", "fast") for p in [V.best(w, d, preset=pr)]]
        + [f"{p.bytes:,}" if p else "none" for b in budgets for p in [V.optimise(w, d, budget=b)]]
        for w, d in [(128, 2), (256, 2), (512, 2), (512, 4), (1024, 3), (2048, 3), (4096, 3), (8192, 2)]]),
    check_vole=table(["Scheme (small / fast)", "Model", "Published", "Error", "Signing-time error", "Source"],
                     [*paired(vole[:30]), *[(n, f"{p.bytes:,}", f"{pub:,}", error(p.bytes, pub), "", s)
                                            for n, p, pub, _, s in vole[30:]]]))

doc = Path(__file__).with_name("proofs.md")
doc.write_text(re.sub(r"<!-- table (\w+) -->.*?<!-- end -->",
                      lambda m: f"<!-- table {m[1]} -->\n\n{out[m[1]]}\n\n<!-- end -->", doc.read_text(), flags=re.S))
