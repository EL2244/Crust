"""Runs bin/ekem at full size, with its time and memory, and checks the test vector of the paper with bin/ekem-test."""
import hashlib
import os
import subprocess
import tempfile
from pathlib import Path

BIN = Path(__file__).resolve().parent.parent / 'bin'
digest = lambda name: hashlib.shake_256(Path(name).read_bytes()).hexdigest(8)
same = lambda a, b: Path(a).read_bytes() == Path(b).read_bytes()


def run(program, call, size, files, source=os.devnull, target=os.devnull):
    with open(source, 'rb') as inp, open(target, 'wb') as out:
        child = subprocess.Popen([BIN / program, call, *size, *files], stdin=inp, stdout=out, env={'SEED': '1', 'BYTE': '56'})
        _, status, used = os.wait4(child.pid, 0)
    assert status == 0
    print(f'  {call}: {used.ru_utime + used.ru_stime:.1f} s, {used.ru_maxrss * 1024 / 1e6:.0f} MB', flush=True)


for program, size in ('ekem', []), ('ekem-test', ['37', '12628', '1600', '99']):
    print(program)
    with tempfile.TemporaryDirectory() as folder:
        os.chdir(folder)
        run(program, 'keygen', size, ['secret'], target='public')
        run(program, 'encaps', size, ['sent'], 'public', 'ct')
        run(program, 'decaps', size, ['received', 'secret'], 'ct')
        assert same('sent', 'received')
        if program == 'ekem':
            changed = bytearray(Path('ct').read_bytes())
            changed[len(changed) // 3] ^= 1
            Path('changed').write_bytes(changed)
            run(program, 'decaps', size, ['received', 'secret'], 'changed')
            assert not same('sent', 'received')
            print('  the keys are equal, and differ after one bit of the ciphertext is flipped')
        else:
            assert (digest('ct'), Path('sent').read_text()[:16]) == ('2b8dff117713b229', 'ec1a8aa7d3566b02')
            print('  the keys are equal, and the ciphertext and the key match the test vector')
