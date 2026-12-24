#!/usr/bin/env python3
"""assemble.py x86|a64 FORMS: for each form its bytes by GNU as, the form, and the distance from its end to the place that T or D names (FASTP_ADR, two instructions, is left out)."""
import os, re, subprocess, sys, tempfile
arm = sys.argv[1] == 'a64'; pre = 'aarch64-linux-gnu-' * (arm and os.uname().machine != 'aarch64')
forms = [l.strip() for l in open(sys.argv[2]) if l.strip() and not l.startswith(('#', 'FASTP'))]
aimed = [re.sub(r'\b[TD]\b', f'T{k}', f) for k, f in enumerate(forms)]
with tempfile.TemporaryDirectory() as t:
    open(t + '/a.s', 'w').write('.arch armv9-a+sha3+sb+aes+sve2+dotprod\n' * arm + ''.join(f'L{k}: {f}\nE{k}: nop\n.p2align 4\nT{k}:\n' for k, f in enumerate(aimed)))
    subprocess.run([pre + 'as', '-W', '-o', t + '/a.o', t + '/a.s'], check=True)
    subprocess.run([pre + 'objcopy', '-O', 'binary', '-j', '.text', t + '/a.o', t + '/a.bin'], check=True)
    at = {s: int(a, 16) for a, s in re.findall(r'^(\w+) t ([LET]\d+)$', subprocess.run([pre + 'nm', t + '/a.o'], capture_output=True, text=True).stdout, re.M)}
    code = open(t + '/a.bin', 'rb').read()
for k, f in enumerate(forms): print(code[at[f'L{k}']:at[f'E{k}']].hex(), f, at[f'T{k}'] - at[f'E{k}'], sep='\t')
