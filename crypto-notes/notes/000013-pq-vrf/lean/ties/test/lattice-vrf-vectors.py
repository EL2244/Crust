#!/usr/bin/env python3
"""lattice-vrf-vectors.py VECTORS OUT: writes category 1 of the JSON files in VECTORS as files that LatticeVrfRun reads, one for each job."""
import json, sys
folder, out = sys.argv[1:]
# The error of each refused edge case, as in src/tests/vectors.rs.
errors = {'claim not clear': 'UnclearClaim', 'coder does not end at zero': 'BodyEncoding', 'one more byte': 'ChallengeMismatch',
          'no claim': 'ProofLength', 'claim one byte too long': 'ProofLength', 'only the last parity is wrong': 'ChallengeMismatch',
          'q added to a coefficient': 'KeyRange'}
text = lambda s: s.encode().hex()
def job(name, owner, lines):
    head = [('seed', owner['seed']), ('patch place', '%06x' % owner.get('pk_offset', 0)), ('patch', owner.get('pk_patch', '')), ('key mask', '00')]
    if 'pk_sha256' in owner: head.append(('key digest', owner['pk_sha256']))
    open(out + '/' + name + '.txt', 'w').write(''.join('%s = %s\n' % line for line in head + lines))
for file in 'vectors', 'more_vectors':
    v = json.load(open(folder + '/' + file + '.json'))['1']
    if 'tables' in v:
        job('parts', v, [('parts', '')] + [('table', v['tables'][t]) for t in ('Gc', 'Gz', 'Fc', 'Fz')] +
            [(a, d) for a, b in (('matrix', 'matrices'), ('secret', 'secrets'), ('noise', 'noises')) for d in v[b]])
    for i, c in enumerate(v['proofs']):
        job('%s-verify-%d' % (file, i), v, [('evaluate input', c['x']), ('output', c['output']),
            ('verify input', c['x']), ('proof', c['proof']), ('verdict', c['output'])])
        job('%s-prove-%d' % (file, i), v, [('prove input', c['x']), ('randomness', c['rnd']),
            ('dropped', text(','.join(c['refused']))), ('proved', c['proof'])])
    for i, c in enumerate(v['edges']):
        verdict = c['output'] or text(next(e for name, e in errors.items() if c['case'].startswith(name)))
        job('%s-edge-%d' % (file, i), c if 'seed' in c else v, [('verify input', c['x']), ('proof', c['proof']), ('verdict', verdict)])
