#!/usr/bin/env python3
"""unique_overlay.py OUT: writes into OUT the four modules that define the verifiers of the history and service proofs,
at the unique-decoding sizes of Appendix A. Put OUT first on the source path of a tool that exports these texts.
The theorems about the inner proofs are not proved at these sizes, so the folder serves the tools only."""
import os, re, sys
src = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../shared/unseeded-recursion')
edits = {
    'LedgerRules/HiddenChildVerifier.lean': [(r'rung\(0x333, 0x335\)', '0x337'),
        (r'rung\(\[\(0, 56.*?\]\), 8, 8', '[(0, 132, 13, 18), (4, 127, 10, 17), (3, 121, 8, 17)], 0, 0')],
    'ServiceChild/ChildVerifier.lean': [(r'rung\(0x332, 0x334\)', '0x336'), (r'rung\(\[\(0, 45.*?\]\)', '[(0, 125, 12, 18), (4, 137, 7, 17)]')],
    'LedgerRules/MaskedVerifierText.lean': [(r'rung\(0x3330000, 0x3350000\)', '0x3370000')],
    'HiddenChildCommitment/VerifierText.lean': [(r'rung\(0x3320000, 0x3340000\)', '0x3360000')],
}
for f, l in edits.items():
    s = open(os.path.join(src, f), encoding='utf8').read()
    for a, b in l:
        s, n = re.subn(a, b, s)
        assert n == 1, (f, a)
    o = os.path.join(sys.argv[1], f)
    os.makedirs(os.path.dirname(o), exist_ok=True)
    open(o, 'w', encoding='utf8').write(s)
