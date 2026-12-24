#!/usr/bin/env python3
"""decoders.py: writes the table in ../Isa/A64/Decode.lean and SailArm/Dec*.lean from forms.txt: for each form, the proof that Sail's decoder takes a word under its mask to its clause, and the list of forms.
A line of forms.txt has a regular expression for the name of the clause's decode function, the lemma on that function, optionally another clause
with the same function, and optionally MASK:VALUE for further fixed bits.  Lean checks the output."""
import glob, os, re
here = os.path.dirname(os.path.realpath(__file__))
sail = ''.join(open(f'{here}/.lake/models/sail-arm/arm-v9.4-a/src/{f}.sail').read() for f in ('instrs64', 'instrs64_sve'))
clauses = []
for m in re.finditer(r'function clause (__DecodeA64_\w+) \(\(pc, \((?:\[([^\]]*)\]|0b([01]{32})) as __opcode\)\) if SEE < (\d+)\) = \{(.*?)\n\}', sail, re.S):
    bits = m[3] or ''.join({'bitone': '1', 'bitzero': '0', '_': '_'}[b.strip()] for b in m[2].split(','))
    fn, args = re.findall(r'(decode_\w+)\(([^)]*)\)', m[5])[-1]
    field = {a: (int(lo), int(n)) for a, lo, n in re.findall(r'let (\w+) = Slice\(__opcode, (\d+), (\d+)\)', m[5])}
    clauses.append(dict(decoder=m[1], mask=int(re.sub('[01]', '1', bits).replace('_', '0'), 2), value=int(bits.replace('_', '0'), 2), see=m[4], fn=fn,
                        args=[field[a.strip()] for a in args.split(',') if a.strip()]))


def find(pattern):
    [c] = [c for c in clauses if re.match('decode_' + pattern, c['fn'])]
    return c


table = ''
for g, lines in re.findall(r'^\[(\w+)\]\n([^[]*)', open(here + '/forms.txt').read(), re.M):
    out = (f'import SailArm.{g}\nimport SailArm.Tables{"Sve" * g.startswith("Sve")}\n/-! # Written by decoders.py -/\nnoncomputable section\nnamespace SailArm\n'
           'open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode\nset_option maxHeartbeats 2000000\nset_option maxRecDepth 100000\n\n')
    body = ''.join(open(f).read() for f in glob.glob(here + '/SailArm/*.lean') if '/Dec' not in f)
    rows = [l.split() for l in lines.splitlines() if l.strip()]
    for k, (clause, lemma, *more) in enumerate(rows):
        form = lemma
        to = 'BodyTo' if ' BodyTo ' in re.search('^theorem ' + lemma + r' .*?:= by', body, re.S | re.M)[0] else 'Body'
        c = like = find(clause); mask, value = c['mask'], c['value']
        for x in more:
            if ':' in x: a, b = (int(y, 16) for y in x.split(':')); mask |= a; value |= b
            else: like = find(x)
        ones = lambda n: (1 << n) - 1
        args = ' '.join(f'{value >> lo & ones(n)}#{n}' if mask >> lo & ones(n) == ones(n) else f"(w.extractLsb' {lo} {n})" for lo, n in c['args']) or '()'
        if like is not c and 'assert' in re.search('function ' + c['fn'] + r' .*?\n\}', sail, re.S)[0]:      # the messages of assertions differ, so the proof is run again
            proof = re.search('^theorem ' + lemma + r' .*?\n(?=\S|\n)', open(f'{here}/SailArm/{g}.lean').read(), re.S | re.M)[0]
            again = lemma + '_' + c['fn'].split('_aarch64')[0][7:]
            if f'theorem {again} ' not in out: out += proof.replace(like['fn'], c['fn']).replace('theorem ' + lemma, 'theorem ' + again)
            lemma, like = again, c
        row = f"  ⟨0x{mask:08x}#32, 0x{value:08x}#32, fun w => Form.{form} {args}⟩,  -- {c['fn'].split('_aarch64')[0][7:]}\n"
        table += row
        out += f"theorem d{g}{k} (w : BitVec 32) (h : w &&& 0x{mask:08x}#32 = 0x{value:08x}#32) : Decodes w ({like['fn']} {args}) := by\n"
        if like is not c: out += f"  rw [show @{like['fn']} = @{c['fn']} by delta {like['fn']} {c['fn']}; rfl]\n"
        out += (f"  refine ⟨{c['see']}, fun σ c s Q q => ?_⟩\n  sail_run until [{c['decoder']}]\n  clause h\n  · have t := c.toTotal; sail_run [s]; exact ⟨rfl, rfl⟩\n"
                f"  sail_run until [{c['fn']}]\n  exact q.mono fun _ _ x => by sail_run; exact x\ndef f{g}{k} : Form := .of _ _ (fun w => Isa.A64.Decode.Form.{form} {args}) (B := {to}) d{g}{k} fun w => {lemma} {args}\n\n")
    out += f"def forms{g} : List Form := [{', '.join(f'f{g}{k}' for k in range(len(rows)))}]\n\nend SailArm\n"
    file = f'{here}/SailArm/Dec{g}.lean'
    if not os.path.exists(file) or open(file).read() != out: open(file, 'w').write(out)
names = [g for g in re.findall(r'^\[(\w+)\]', open(here + '/forms.txt').read(), re.M)]
file = here + '/../Isa/A64/Decode.lean'
if os.path.exists(file):
    old = open(file).read()
    new = re.sub(r'(def Decode.rows : List Row := \[\n).*?(  ⟨0xffffffff#32, 0xd503233f)', lambda m: m[1] + table + m[2], old, flags=re.S)
    if new != old: open(file, 'w').write(new)
file = here + '/SailArm/All.lean'; old = open(file).read()
new = re.sub(r'(import SailArm.Dec\w+\n)+', ''.join(f'import SailArm.Dec{g}\n' for g in names), old)
new = re.sub(r'(def forms : List Form := ).*', lambda m: m[1] + ' ++ '.join('forms' + g for g in names + ['CPac']), new)
if new != old: open(file, 'w').write(new)
