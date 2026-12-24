#!/usr/bin/env python3
"""Builds a project and checks its theorems a second time, with Lean's kernel alone.

usage: python3 check.py PROJECT [GROUP ...]

The definitions and statements, with all that they import from our libraries, are compiled again in an empty folder,
and each proof is replayed on top of them. A theorem passes only if its type is a proposition defined in the statement
modules of its group, no other theorem has that type, and it uses no axioms other than propext, Classical.choice and
Quot.sound. Every proposition in these modules has to be proved or to occur under one that is. Three controls must be
rejected: a wrong proof, a theorem restated as True, and an ill-typed definition under a statement.
All other theorems in the modules of the project are replayed too.

It reads more fields of project.json:
  trusted   prefixes of the modules that hold the definitions and statements
  checks    groups, by name, each with: modules (where the proofs are), statements (trusted modules), theorems, and
            steps (lemmas that are stated in place, so that only their proofs and axioms are checked)
  library   true for a general library beside this script, which statements may import
  tactics   modules of a library that define tactics and that statements may import all the same
  programs  modules with code that runs while they are compiled, such as tactics; it may not reach files or processes
  read      what has been read under statements because it can mislead: instances of Mathlib's classes for Mathlib's
            types, names that end like a name in Mathlib, and notation
"""
import os, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from build import BIG_STACK, EXTRA, GIVEN, HERE, JOBS, OUT, build, closure, digest, executable, pieces, project, read, run, without_comments

FORBIDDEN = re.compile(r"(?<![\w.`'])(sorry|sorryAx|admit|axiom|native_decide|bv_decide|implemented_by|extern)(?![\w.'])"
                       r'|\+ *native|native *:=|ofReduce(Bool|Nat)|trustCompiler|skipKernelTC|set_option\s+(debug|warn|weak)\b|allowUnsafeReducibility')
PROGRAMS = re.compile(r"(?<![\w.`'])(elab|elab_rules|macro|macro_rules|syntax|declare_syntax_cat|term_elab|command_elab|by_elab|unif_hint"
                      r"|run_cmd|run_elab|run_meta|run_tac|initialize|simproc|dsimproc|unsafe|partial\s+def|meta|renaming)(?![\w.'])"
                      r'|#eval|^import +Lean\b|^open +Lean\b|set_option\s+(relaxedA|a)utoImplicit', re.M)
RUNS = re.compile(r"(?<![\w'])(Lean|IO|EIO|BaseIO|Meta|Qq|elab|elab_rules|term_elab|command_elab|by_elab|run_cmd|run_elab|run_meta|run_tac"
                  r"|initialize|simproc|dsimproc|unsafe)(?![\w'])|#eval")
REACHES = re.compile(r"(?<![\w'])(FS(?!\.(lines|readFile)\b)|Process|FilePath\.(?!mk\b)\w+|unsafeCast|unsafe\w*IO|ptrAddr\w*|runParserCategory|runFrontend|importModules"
                     r"|\w+ModuleData\w*|writeModule|load(Dynlib|Plugin)|evalConst\w*|evalDecl|setAccessRights|ofKernelEnv)(?![\w'])")
NOTATION = re.compile(r'''(?<![\w.'])(?:notation3?|infix[lr]?|prefix|postfix|binder_predicate)(?![\w.'])[^"\n]*(?:"([^"]*)")?''')
ALIAS = re.compile(r"(?<![\w.'])export\s+[\w.']+\s*\(([^)]*)\)")
TOKENS = re.compile(r'''(?<![\w.'])(notation3?|infix[lr]?|prefix|postfix|binder_predicate|syntax|macro|elab)(?![\w.']).*"[^"\n]*(--|/-|«|\\")''', re.S)
CONTROLS = [('tamper', 'type mismatch', 'the wrong proof'), ('restate', ' inline', 'the theorem restated as True'),
            ('corrupt', 'type mismatch', 'the ill-typed definition')]
REPLAY = read(os.path.join(HERE, 'tools', 'Replay.lean'))


def code(m):
    """The source without comments and strings. A string after ! can hold terms and stays, and so does a quoted name."""
    parts = list(pieces(read(m.file)))
    return ' '.join(t for (_, before), (kind, t) in zip([('', '')] + parts, parts)
                    if kind == 'code' or kind == 'string' and (before.endswith('!') or t[0] == '«'))


def under(name, prefixes):
    return any((name + '.').startswith(p + '.') for p in prefixes)


def check_lists(proj, groups):
    if not groups and os.path.dirname(proj.folder) != HERE:
        sys.exit('There is nothing to check.')
    for p in proj.visible:
        if p.config.get('library') and (p.config.get('checks') or os.path.dirname(p.folder) != HERE):
            sys.exit('%s may not be a library.' % p.folder)
    for prefix in proj.config.get('trusted', []):
        if not any(under(m.name, [prefix]) for m in proj.modules()):
            sys.exit('There is no trusted module %s.' % prefix)
    names = [t for g in proj.config.get('checks', {}).values() for t in g['theorems'] + g.get('steps', [])]
    for name in names + [n for g in groups.values() for n in g['modules'] + g['statements']]:
        if not re.fullmatch(r'[^\s,*=«»]+', name):
            sys.exit('The name %r is not plain.' % name)
    for label, g in groups.items():
        if not g['theorems'] or not g['statements']:
            sys.exit('%s lists no theorems or no statements.' % label)
        if twice := [t for t in g['theorems'] if names.count(t) > 1]:
            sys.exit('%s is listed twice.' % twice[0])


def trusted_modules(proj, groups):
    used = closure([proj.find(n) for g in groups.values() for n in g['statements']])
    for m in used:
        config = m.project.config
        if not config.get('library') and not under(m.name, config.get('trusted', [])):
            sys.exit('The statements import %s, which is not listed as trusted.' % m.name)
        if [f for f in m.flags if f.startswith('-DautoImplicit=')] != ['-DautoImplicit=false']:
            sys.exit('The statements import %s, which may bind unknown names.' % m.name)
        if (found := PROGRAMS.search(code(m))) and not (config.get('library') and m.name in config.get('tactics', [])):
            sys.exit('The statements import %s, which contains "%s".' % (m.name, found.group().strip()))
        for token in NOTATION.findall(without_comments(read(m.file))):
            if 'notation %s %s' % (m.name, token.strip()) not in config.get('read', []):
                sys.exit('NOTATION "notation %s %s" is not listed as read.' % (m.name, token.strip()))
    return used


def given_files():
    """The state on disk of all files of Lean and Mathlib."""
    prefix = subprocess.check_output(['lean', '--print-prefix'], text=True, cwd=HERE).strip()
    files = [os.path.join(d, f) for top in EXTRA + [prefix] for d, _, names in os.walk(top) for f in names]
    return [(f, s.st_ino, s.st_size, s.st_ctime_ns) for f, s in zip(files, map(os.lstat, files))]


def aliases(trusted):
    return ['alias=%s:%s' % (m.name, n) for m in trusted for names in ALIAS.findall(code(m)) for n in names.split()]


def group_key(proj, group):
    return digest(repr(sorted(group.items())), *(proj.find(n).code_key for n in group['modules'] + group['statements']))[:16]


def main(name, *chosen):
    proj = project(name)
    groups = {k: proj.config['checks'][k] for k in chosen or proj.config.get('checks', {})}
    check_lists(proj, groups)
    named = [proj.find(n) for g in groups.values() for n in g['modules'] + g['statements']]
    modules = closure(named if chosen else named + proj.modules())
    for m in modules:
        if found := FORBIDDEN.search(code(m)) or TOKENS.search(without_comments(read(m.file))):
            sys.exit('%s contains "%s".' % (m.name, found.group().strip()))
        if found := RUNS.search(code(m)):
            if m.name not in m.project.config.get('programs', []):
                sys.exit('%s contains "%s" and is not listed among the programs.' % (m.name, found.group()))
            if found := REACHES.search(without_comments(read(m.file))):
                sys.exit('The program %s contains "%s".' % (m.name, found.group()))
    trusted = trusted_modules(proj, groups)
    before = given_files()
    if not build(modules):
        return False
    alone = tempfile.mkdtemp(prefix='statements-', dir=OUT)
    try:
        ok = compile_alone(trusted, alone) and given_files() == before and replay_all(proj, groups, alone, not chosen, aliases(trusted))
        if given_files() != before or any(digest(read(m.file)) != m.text_key for m in modules):
            sys.exit('A file of Lean, of Mathlib or of the sources changed during the check. Fetch them again.')
        return ok
    finally:
        shutil.rmtree(alone)


def compile_alone(trusted, alone):
    for folder in EXTRA:
        for entry in os.listdir(folder):
            if entry.split('.')[0] in GIVEN and not os.path.lexists(os.path.join(alone, entry)):
                os.symlink(os.path.join(folder, entry), os.path.join(alone, entry))
    if not build(trusted, into=alone):
        return False
    for what, part in ('TRUSTED', [m for m in trusted if not m.project.config.get('library')]), \
                      ('LIBRARY', [m for m in trusted if m.project.config.get('library')]):
        print('%s %d files, %d lines' % (what, len(part), sum(read(m.file).count('\n') for m in part)), flush=True)
    return True


def replay_all(proj, groups, alone, whole, asked):
    exe = executable(REPLAY, os.path.join(alone, 'programs'))
    def replay(group, names, options):
        return run([exe, ','.join(group['modules']), ','.join(group['statements']), ','.join(names)] + options,
                   OUTS=':'.join(p.out for p in proj.visible), STOUT=alone, GIVEN=':'.join(EXTRA), LEAN_PATH='',
                   **BIG_STACK | {'LEAN_NUM_THREADS': str(JOBS), 'LEAN_ABORT_ON_PANIC': '1'})
    was_read = {n for p in proj.visible for n in p.config.get('read', [])}
    also = 'also=' + ','.join(m.name for m in proj.modules())
    stated, covered, uncovered = {}, set(), set()
    def check(label):
        group = groups[label]
        steps = group.get('steps', [])
        ok, out = replay(group, group['theorems'] + steps, ['proof-only=' + s for s in steps] + asked + [also])
        passed = re.findall(r'^PASS (\S+) : (\S+)', out, re.M)
        ok = ok and 'DONE bad=0' in out and [t for t, _ in passed] == group['theorems']
        faults = ['%s and %s state %s' % (stated[s], t, s) for t, s in passed if stated.setdefault(s, t) != t]
        faults += ['%s is not listed as read' % ' '.join(m) for m in re.findall(r'^(INSTANCE|SHADOW) (\S+)(.*)', out, re.M)
                   if m[1] not in was_read]
        covered.update(re.findall(r'^COVERED (\S+)', out, re.M))
        uncovered.update(re.findall(r'^OPEN (\S+)', out, re.M))
        out = re.sub(r'^(COVERED|OPEN|INSTANCE|SHADOW) .*\n', '', out, flags=re.M) + ''.join('FAIL %s\n' % f for f in faults)
        ok = ok and not faults
        print('%sGROUP %s %s %s' % (out, label, group_key(proj, group), 'passed' if ok else 'FAILED'), flush=True)
        return ok
    def control(fault, sign, what):
        group = next(iter(groups.values()))
        ok, out = replay(group, group['theorems'][:1], [fault])
        rejected = not ok and sign in out
        print('CONTROL %s was rejected' % what if rejected else out + 'CONTROL FAILED', flush=True)
        return rejected
    def rest(m):
        ok, out = replay({'modules': m, 'statements': []}, ['*'], [])
        ok = ok and 'DONE bad=0' in out
        print('REST %d modules from %s, %d theorems, passed' % (len(m), m[0], out.count('PROOF-ONLY ')) if ok else
              re.sub(r'^PROOF-ONLY .*\n', '', out, flags=re.M) + 'REST %s FAILED' % m[0], flush=True)
        return ok
    imported = set(closure([proj.find(n) for g in groups.values() for n in g['modules'] + g['statements']]))
    others = [m.name for m in proj.modules() if whole and m not in imported]
    with ThreadPoolExecutor(JOBS) as pool:
        jobs = [pool.submit(check, label) for label in groups] + [pool.submit(control, *c) for c in CONTROLS if groups]
        jobs += [pool.submit(rest, others[i:i + 40]) for i in range(0, len(others), 40)]
        ok = all([j.result() for j in jobs])
    if whole:
        for name in sorted(uncovered - covered):
            ok = False
            print('FAIL nothing proves or uses', name)
    return ok


if __name__ == '__main__':
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    sys.exit(0 if main(*sys.argv[1:]) else 1)
