#!/usr/bin/env python3
"""Compare the rows that Lean checks with the level lists of sets W, A and U (levels.out)."""
import pathlib, re
note = pathlib.Path(__file__).resolve().parents[4]
rows = note / 'lean/short-proofs/random-modulus-rows/RowLevels'
ints = lambda s: [int(x) for x in re.findall(r'\d+', s)]
inner = [ints(x) for x in re.findall(r'⟨(\d+(?:, \d+){17})⟩', (rows / 'InnerLevelRows.lean').read_text())]
last = [(ints(a), ints(b)) for a, b in
        re.findall(r'⟨(\d+(?:,\d+){7}),⟨(\d+(?:,\d+){8}),', (rows / 'TopLevelRows.lean').read_text())]
text = (note / 'lean/short-proofs/flat-block-proof/ListedLevels.lean').read_text()
heights = ints(re.search(r'def heights.*?\[(.*?)\]', text, re.S).group(1))
i = j = differ = other_r = 0
for line in open(note / 'code/short-proofs/flat-block-proof/levels.out'):
    if line.startswith('## A with'):
        break
    if line.startswith('##'):
        lam = ints(line)[-1]
    m = re.match(r'\d+: (\S+); (.*)', line)
    if not m:
        continue
    levels = [ints(x) for x in m.group(1).split('|')]
    analysis = [ints(x) for x in m.group(2).split(';')[:len(levels)]]
    differ += heights[j] != len(levels) - 1
    for (w, nu, H, ell, t, gq, gf, tau, gz), a in zip(levels[:-1], analysis):
        x = inner[i]
        differ += x[:3] + x[4:15] != [lam, nu, H, ell, t, *a, tau, gq, gf, gz]
        differ += x[3] != nu + (H - 1).bit_length()
        i += 1
    (w, nu, H, ell, t, gq), (A, r, p, gz), (a, b) = levels[-1], analysis[-1], last[j]
    differ += a != [lam, nu, H, w, p, t, gq, gz] or (b[0], b[4]) != (ell, A)
    other_r += b[8] != r
    j += 1
assert (i, j) == (len(inner), len(last))
print(f'{j} entries, {i} inner levels, {differ} differences; {other_r} last levels take another cut-off r')
raise SystemExit(differ > 0)
