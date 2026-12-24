"""Builds bin/ekem-watched and bin/ekem-test-watched, which print a checksum of their own execution trace (x86-64).

They are made from the assembly code of the release build, standard library included. Five inserted instructions, which preserve all
registers and flags, add to the checksum each block entered, each branch not taken, each address formed from registers, and the operands
of divisions and string instructions. watch.c adds the arguments of calls to the C library. Run make.sh first, with cargo's default target
directory.
"""
import os
import re
import subprocess

os.chdir(os.path.dirname(os.path.abspath(__file__)) + '/..')
LIBRARY = r'\b(memcpy|memmove|memset|memcmp|bcmp|malloc|calloc|free|getpid|read|write)@'


def add(address):
    return (f'\tmovq %rax, watch_rax(%rip)\n\tleaq {address}, %rax\n\tcrc32q watch_sum(%rip), %rax\n'
            '\tmovq %rax, watch_sum(%rip)\n\tmovq watch_rax(%rip), %rax\n')


def wide(register):
    """The register of 64 bits that contains this one."""
    return re.sub(r'%(r\d+)[dwb]|%[er]?([a-d])[xlh]|%[er]?(si|di|bp)l?',
                  lambda m: '%' + (m[1] or (m[2] and f'r{m[2]}x') or 'r' + m[3]), register)


def instrument(line):
    if re.match(r'\s+\.(prefalign|loc|file)\s', line):
        return ''
    before, after = [], []
    if re.match(r'\.LBB\w+:|\s+\.cfi_startproc|\s+j(?!mp)\w+\s', line):
        after = ['0(%rip)']
    if re.match(r'\s+[a-z]', line):
        operation = line.split()[0]
        # These instructions form addresses that the checksum cannot follow.
        assert not re.search(r'\sv\w*(gather|scatter)|\sxlat|\sbt[src]?[lq]\s+%\w+, .*\(', line), line
        line = re.sub(LIBRARY, lambda m: 'watch_' + {'memmove': 'memcpy', 'bcmp': 'memcmp'}.get(m[1], m[1]) + '@', line)
        if not re.match('lea|nop', operation) and '%st' not in line:
            before = [x for x in re.findall(r'\(%?\w*(?:,%\w+)?(?:,\d)?\)', line) if '%' in x and x not in ('(%rip)', '(%rsp)')]
        if operation.startswith('rep'):
            before.append('(%rcx)')
        if re.match('i?div[bwlq]$', operation):
            before += ['(%rax)', '(%rdx)'] + [f'({wide(x)})' for x in re.findall(r'\s(%\w+)$', line)]
    return ''.join([*map(add, before), line, *map(add, after)])


for name, features in ('ekem-test', '--features testing'), ('ekem', ''):
    subprocess.run(f'cargo rustc --offline --release {features} --bin {name} -- --emit asm=target/{name}.s -C debuginfo=0',
                   shell=True, check=True)
    with open(f'target/{name}.s') as plain, open('target/watched.s', 'w') as watched:
        watched.writelines(map(instrument, plain))
    subprocess.run(f'cc -O1 -msse4.2 -fno-builtin target/watched.s tools/watch.c -o bin/{name}-watched -lgcc_s -lm', shell=True, check=True)
