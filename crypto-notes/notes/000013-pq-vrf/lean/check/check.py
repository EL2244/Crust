#!/usr/bin/env python3
"""check.py [options] [FOLDER]...: builds folders of this development, such as Vrf/Core, and tests that their statements mean what they seem to say.
With no folder it takes all of lean/. Axioms, bounds on steps, the lock on statements, the kernels and changed definitions are checked by tools/lean.

  --index      write the pages THEOREMS.md and mend the links to Lean on other pages, where a plain run compares them
  --inhab      build the folders, and search for members of the types and instances of the premises under their listed theorems, as Inhab.lean
               describes. It fails if a type that a theorem quantifies over, or a named premise, has none and no row in allowed.txt, or if the search stops short at a theorem with no row. --json FILE writes all rows,
               and --no-branches leaves out the search for joint instances
  --share K/N  with --vectors, run every N-th script from the K-th on, so that N machines can share them
  --ties --tops --controls --build --strict --vectors --sandbox --jobs N
               as in the check of note 000001, whose check.py describes them; --controls also builds the modules of other notes that controls import

The stages are those of note 000001, run by its programs: layout, lint, build, objects and audit. This file sets the places, and adds:
  other notes  a module may import the libraries of the notes that lakefile.toml requires. Their modules are built, and the audit reads their
               definitions as it reads those of another folder of ours. Their layout, lint and objects are left to their own
               checks. A listed theorem lies in this note, reads no definition that we put under their names, and uses no notation of theirs but the symbols of the standards
  tactics      a tactic that allowed.txt lists may take arguments
  index        after the audit has passed, Reach.lean counts the lines of definitions under each listed theorem, and each folder's
               THEOREMS.md must hold what TOPS.txt and these counts give. A first line '# text' of TOPS.txt names the topic. On the other pages
               of the note, a link FILE.lean#Ln must lead to the name in its title or text; --index adds a missing title
The last line begins with PASS or FAIL, unless the arguments are refused."""
import argparse, atexit, contextlib, functools, importlib.util, io, json, os, re, shutil, subprocess, sys, tempfile, threading, time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
HERE = os.path.dirname(os.path.abspath(__file__)); LEAN = os.path.dirname(HERE); NOTES = os.path.dirname(os.path.dirname(LEAN))
FIRST = '000001-threshold-ml-dsa/lean'
REQUIRED = {'threshold_mldsa': FIRST, 'Faest': '000006-faest/lean', 'framework': '000010-single-framework/lean', 'standards': '000014-standards/lean'}
def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path); sys.modules[name] = m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m); return m
check = load('check', NOTES + '/' + FIRST + '/check/check.py'); lint = check.lint; index = load('index', NOTES + '/' + FIRST + '/run/index/index.py')
def wraps(module):
    """Puts a function in the place of the one of its name, which it gets as its first argument."""
    def put(f):
        old = getattr(module, f.__name__); setattr(module, f.__name__, lambda *a, **k: f(old, *a, **k)); return getattr(module, f.__name__)
    return put

def libraries(base): return [x for x in re.findall(r'(?m)^\[\[lean_lib\]\]\nname = "(\w+)"', check.read(base + '/lakefile.toml')) if os.path.isdir(base + '/' + x)]
requires = lambda base: re.findall(r'(?m)^\[\[require\]\]\nname = "(\w+)"', check.read(base + '/lakefile.toml')) if os.path.exists(base + '/lakefile.toml') else []
USED = [d for k, d in REQUIRED.items() if k in requires(LEAN)] + [FIRST + '/ties'] * ('ties' in requires(LEAN + '/ties'))
OTHERS = {x: NOTES + '/' + d for d in USED for x in libraries(NOTES + '/' + d) if x != 'Run'}  # the folder of each library of another note
other = lambda module: module.split('.')[0] in OTHERS
lint.ROOT = LEAN; lint.TIES |= set(lint.folders(LEAN + '/ties') if os.path.isdir(LEAN + '/ties') else [])
lint.OURS = set(lint.folders(LEAN)) | lint.TIES | set(OTHERS) - {'Test'}

# layout
PLACES = {False: {k: ['../../' + v] for k, v in REQUIRED.items()},
    True: dict({k: ['../../../' + v] for k, v in REQUIRED.items()}, pq_vrf=['..'], ties=['../../../' + FIRST + '/ties'],
               aeneas=['../../../../tools/aeneas/library'])}
required = lambda ties: '|'.join(r'\[\[require\]\]\nname = "%s"\npath = "%s"\n' % (k, re.escape(v)) for k, vs in PLACES[ties].items() for v in vs)
check.LAKEFILE = {True: check.HEAD % (r'packagesDir = "\.\./\.lake/packages"\n', required(True)), False: check.HEAD % ('', required(False)
    + r'|\[\[require\]\]\nname = "mathlib"\ngit = "https://github\.com/leanprover-community/mathlib4"\nrev = "%s"\n' % check.MATHLIB)}
check.BESIDE_MODULES[True] += ['translate.py']; check.BESIDE_MODULES[False] += ['mutants.txt', 'survivors.txt']
check.PROGRAMS += os.listdir(check.here)  # note 000001 checks its own folder
@wraps(check)
def layout(old, base, ties=False, whole=True):
    out = old(base, ties, whole); manifest = base + '/lake-manifest.json'
    packages = json.load(open(manifest, encoding='utf-8'))['packages'] if os.path.exists(manifest) else []
    for p in packages:
        if p['type'] == 'path':
            fault = 'lake-manifest.json takes %s from an unknown place' % p['name']; out = [x for x in out if x != fault]
            if os.path.normpath(p['dir']) not in PLACES[ties].get(p['name'], []) or p.get('configFile') not in ('lakefile.toml', 'lakefile.lean') or p.get('manifestFile') != 'lake-manifest.json': out.append(fault)
    out += ['lake-manifest.json names %s twice' % x for x, n in Counter(p['name'] for p in packages).items() if n > 1]
    return out + ['check/%s is no known part of the check' % f for f in sorted(os.listdir(HERE)) if f not in ('allowed.txt', 'check.py', 'claims.py', 'controls', 'Inhab.lean', '.DS_Store')]
class Tree(check.Tree):
    """Our sources, with the modules of other notes that they import."""
    def __init__(self, bases):
        bases = [b for b in bases if b != lint.STANDARDS]; super().__init__(bases); self.faults += ['%s is the name of a library of another note' % x for x in self.roots if x in OTHERS and os.path.exists(bases[0] + '/lakefile.toml')]
        self.own = set(self.path); todo = list(self.path)
        while todo:
            m = todo.pop(); needs = lint.imports(lint.source(self.path[m]))
            for i in needs:
                p = '%s/%s.lean' % (OTHERS.get(i.split('.')[0]), i.replace('.', '/'))
                if i not in self.path and os.path.isfile(p): self.path[i] = p; todo.append(i)
            self.needs[m] = [i for i in needs if i in self.path]
        self.roots = sorted({m.split('.')[0] for m in self.path}); self.bases = bases + sorted({OTHERS[x] for x in self.roots if x in OTHERS})
        Tree.last = self
check.Tree = Tree
def folders(project): return [d + '/' + x for d in lint.folders(project) for x in sorted(os.listdir(project + '/' + d)) if os.path.isdir('%s/%s/%s' % (project, d, x))]
SHARED = 'Vrf/Math'  # its TOPS.txt lists theorems of the files that lie in it, and its folders keep their own indexes
def indexed(project):
    """The folders that have an index each: those with a TOPS.txt, and with none above them but that of SHARED."""
    at = sorted(d for x in folders(project) for d, rows in listed(project, x).items() if rows)
    return [d for d in at if not any(d.startswith(x + '/') and x != SHARED for x in at)]
def strays(project):
    return ['%s/%s lies in no folder below its library' % (d, f) for d in lint.folders(project) for f in sorted(os.listdir(project + '/' + d)) if f.endswith('.lean') or f == 'TOPS.txt']

# lint, objects and audit
def lint_one(item): return [] if other(item[0]) else lint.lint(item[0], lint.source(item[1]))[1]
check.lint_one = lint_one
@wraps(check)
def objects(old, tree, modules, env): return old(tree, {m for m in modules if not other(m)}, env)
ALLOWED = [l[0] for l in check.listed(HERE + '/allowed.txt') if l[0] not in ('tactic', 'inhab')]
UNMET = {l[1] for l in check.listed(HERE + '/allowed.txt') if l[0] == 'inhab' and l[2:]}
lint.TACTICS += tuple(l[1] for l in check.listed(HERE + '/allowed.txt') if l[0] == 'tactic' and l[1:])
ARGUMENTS = re.compile(r'(?ms)^macro "(\w+) ?"((?: +(?:" ?[\[\],] ?"|\w+:(?:term|ident|tactic|(?:Lean\.Parser\.Tactic\.)?(?:tacticSeq|simpLemma))(?:,\*)?))*) : tactic =>\s+(`\(tactic\|.*?)(?=^\S|\Z)')
@wraps(lint)
def tactics(old, code):
    """A listed tactic may take arguments, set off by brackets and commas, if its quotation has no holes but for them."""
    def bare(m):
        hole = r"\$(?=\[|(%s)(?![\w.'!?]))" % '|'.join(re.findall(r'(\w+):', m[2]) or ['$'])
        return 'macro "%s" : tactic => %s' % (m[1], re.sub(hole, '', m[3])) + '\n' * (m[0].count('\n') - m[3].count('\n'))
    return old(ARGUMENTS.sub(bare, code))
@wraps(check)
def marks(old, path):
    found = old(path); return found[0], re.findall(r'(?m)^macro "(\w+) ?"', lint.source(path)), *found[2:]
OFFERED = r'(?m)^(?:scoped )?(?:macro|syntax|notation\w*|infix[lr]?|prefix|postfix)\b[^"\n]*" ?([^" ]+) ?"'
@wraps(check)
def spelled(old, tree, modules):
    """Further lines of the job of the audit. A module of ours that uses notation or a tactic of another note counts as one that uses a tactic of ours."""
    offered = [(k, w) for k in filter(other, modules) if k.split('.')[0] not in lint.SHARED for w in re.findall(OFFERED, lint.source(tree.path[k]))]
    uses = lambda m, code: any(re.search(r"(?<![\w'.])%s(?![\w'])" % w if w.isidentifier() else re.escape(w), code) and k in tree.closure([m]) for k, w in offered)
    return old(tree, modules) + ['allow ' + x for x in ALLOWED] + ['build %s/.lake/build/' % d for d in sorted(set(OTHERS.values()))] \
        + ['tactic ' + m for m in modules if offered and not other(m) and uses(m, lint.lex(lint.source(tree.path[m]), 'braces')[0])]
@functools.cache
def audit_program():
    """Audit.lean with two changes: translations lie in VrfRust as well, and the fault on notation names the module."""
    text = check.read(check.here + '/Audit.lean'); folder = tempfile.mkdtemp(); atexit.register(shutil.rmtree, folder)
    for a, b in (('b.head! == `Rust', '[`Rust, `VrfRust].contains b.head!'), ('whose module has notation or uses a tactic of ours', 'whose module has notation or uses a tactic of ours: {moduleOf env c}')):
        assert text.count(a) == 1; text = text.replace(a, b)
    Path(folder, 'Audit.lean').write_text(text, encoding='utf-8'); return folder + '/Audit.lean'
@wraps(check)
def lean(old, program, *a): return old(audit_program() if program.endswith('/Audit.lean') else program, *a)
NOTATION = r'PROBLEM meta: (\S+) (?:extends \S+\.(?:parserExtension|macroAttribute|appUnexpanderAttribute)|declares the notation (_private\.)?\S+)'
@wraps(check)
def audit(old, tree, loads, tops, *a):
    """A module of another note may hold notation that is local to it, and with a row in allowed.txt notation that our proofs can use."""
    theirs = lambda l: (m := re.fullmatch(NOTATION, l)) and other(m[1]) and (m[1] in ALLOWED or m[2]) \
        or (m := re.fullmatch(r'PROBLEM statement: .*, whose module has notation .*: (\S+)', l)) and other(m[1]) and 'Proof' not in m[1].split('.')
    lines = [l for l in old(tree, loads, tops, *a) if not theirs(l)]
    more = ['top: %s lies in %s, a module of another note' % t for t in tops if t[1] in tree.path and t[1] not in tree.own]
    for c, m in {tuple(l.split()[1:3]) for l in lines if l.startswith('NAME ') and l.split()[3] == 'true' and l.split()[2] in tree.own}:
        if other(c) and c.split('.')[0] not in {x.split('.')[0] for x in tree.own} and c not in ALLOWED: more.append('statement: a listed theorem reads %s of %s, a name under a library of another note' % (c, m))
    return lines + ['ALLOWED %s %s' % (m, m) for m in ALLOWED if 'MODULE ' + m in lines and other(m)] + [x for x in sorted('PROBLEM ' + x for x in more) if x not in lines]
@wraps(check)
def borrowed(old, lines):
    rows = [l.split()[1:] for l in lines if l.startswith('ALLOWED ')]
    return old(lines) + sorted({'%s of allowed.txt is declared in %s' % (c, m) for c, m in rows if c in ALLOWED and c.startswith('Vrf') and c.split('.')[1:2] != m.split('.')[1:2]})

# index
CONTENTS = index.CONTENTS.split(' [GUIDE.md]')[0] + '\n\n' + index.CONTENTS.split('\n\n', 2)[2]
def listed(project, folder):
    """The rows of each TOPS.txt under a folder: theorem, module and sentence."""
    rows = lambda p: [(l.split(None, 2) + [''])[:3] for l in check.read(p).split('\n') if l.strip() and not l.startswith('#')]
    return {os.path.relpath(os.path.dirname(p), project): rows(p) for p in check.walk(project, folder, lambda f: f == 'TOPS.txt')}
def paged(project, folder): return {d: rows for d, rows in listed(project, folder).items() if d == folder or folder != SHARED}
def topic(folder):
    text = check.read(folder + '/TOPS.txt') if os.path.exists(folder + '/TOPS.txt') else ''
    return text.split('\n')[0][2:].strip().rstrip('.') if text.startswith('# ') else ''
def reach(rows, env):
    modules = sorted({r[1] for r in rows}); p = check.heavy(check.lean(check.here + '/Reach.lean', '-t', ','.join(modules), *[r[0] for r in rows]), env=env)
    if p.returncode and len(modules) > 1: return ''.join(reach([r for r in rows if r[1] in half], env) for half in (modules[::2], modules[1::2]))  # two modules may declare one name
    if p.returncode: index.faults.append('%s: Lean says: %s' % (modules[0], p.stdout.strip().split('\n')[-1][:200]))
    return p.stdout
def contents():
    parts = [(at, d, paged(LEAN + '/' + at, d)) for at in ('', 'ties/') if os.path.isdir(LEAN + '/' + at) for d in indexed(LEAN + '/' + at)]
    names = Counter(r[0] for _, _, tops in parts for rows in tops.values() for r in rows)
    index.faults.extend('%s: the files TOPS.txt list it %d times' % x for x in names.items() if x[1] > 1)
    return names, CONTENTS + ''.join('| [%s](%s/THEOREMS.md) | %s | %d | %d |\n' % (index.code(d), at + d, topic(LEAN + '/' + at + d), sum(map(len, tops.values())), len(tops))
                                     for at, d, tops in parts)
def pages_of(project, folder, claims):
    above, name = os.path.split(folder); index.LEAN = Path(project, above); index.table = lambda *_: [[name, topic(project + '/' + folder)]]
    pages = index.indexes({at[len(above) + 1:]: rows for at, rows in paged(project, folder).items()}, claims)[0]; del pages[index.LEAN / 'THEOREMS.md']
    return pages
def check_index(named, whole, write):
    project = check.PROJECT; tree = Tree.last; env = dict(os.environ, LEAN_PATH=check.LEAN_PATH, SANDBOX_SYSROOT=check.SYSROOT)
    chosen = [d for d in indexed(project) if any((d + '/').startswith(x) or x.startswith(d + '/') and d != SHARED for x in named)]
    index.file_of = lambda m: Path(tree.path.get(m, '/nonexistent')); names, first = contents(); pages = {Path(LEAN, 'THEOREMS.md'): first} if whole else {}
    parts = [rows for d in chosen for rows in paged(project, d).values() if rows]
    with ThreadPoolExecutor(max(1, check.args.jobs // 4)) as ex: said = ''.join(ex.map(lambda rows: reach(rows, env), parts))
    claims = {r[0]: r[1:] for r in (l.split('\t') for l in said.split('\n')) if len(r) == 4}
    for row in claims.values():  # a field of a structure has no line of its own
        if row[0] and not index.line_of(row[0], index.file_of(row[1])): row[:2] = '', ''
    for d in chosen: pages.update(pages_of(project, d, claims))
    stale = sorted({Path(os.path.normpath(p)) for d in named + chosen for p in check.walk(project, d, lambda f: f == 'THEOREMS.md')} - set(pages))
    beside = tuple('%s/%s/' % (b, d) for b in {LEAN, LEAN + '/ties'} - {project} if os.path.isdir(b) for d in indexed(b))  # the pages of the other project
    stale += [p for p in map(Path, check.walk(LEAN, '', lambda f: f == 'THEOREMS.md')) if whole and p not in [*pages, *stale] and not str(p).startswith(beside + (HERE, LEAN + '/.lake'))]
    index.LEAN = Path(LEAN); index.NOTE = index.LEAN.parent; before = len(index.faults); index.notes.clear()
    concerns = lambda text: whole or any(d + '/' in text for d in chosen)  # a check of some folders reads the links that lead into them
    for folder, below, found in os.walk(index.NOTE):
        below[:] = [x for x in below if x[0] != '.' and x not in ('target', 'node_modules') and folder + '/' + x != HERE]
        for p in (Path(folder, x) for x in found if x.endswith('.md') and x != 'THEOREMS.md'):
            text = index.read(p)
            if '.lean#L' not in text or not concerns(text): continue
            pages[p] = index.mended(p, True, names)
            for m in index.LINK.finditer(text):  # mended lets a link that shows a lost name follow its line
                shown = re.fullmatch(r'\**\x60([^\x60 ]+)\x60\**', m[1]); there = index.declared(Path(os.path.normpath(p.parent / m[2])))
                if shown and not m[4] and not any(('.' + x).endswith('.' + shown[1]) for x in there): index.faults.append('%s: %s leads to no declaration' % (p.relative_to(index.NOTE), m[0]))
    index.faults += index.notes
    faults = list(dict.fromkeys(index.faults[:before] + [x for x in index.faults[before:] if concerns(x)]))
    changed = [p for p in sorted(pages) if not p.exists() or index.read(p) != pages[p]] + stale
    for p in changed if write and not faults else []:
        p.unlink() if p in stale else p.write_bytes(pages[p].encode()); print('  %s: %s' % ('removed' if p in stale else 'written', p.relative_to(index.NOTE)))
    faults += ['%s differs from what --index writes' % p.relative_to(index.NOTE) for p in changed if not write]
    print(''.join('  index: %s\n' % x for x in faults[:30]) + '%s index: %d theorems, %d pages' % ('fail' if faults else 'pass', len(claims), len(pages)))
    return not faults

# members of types and instances of premises
def inhab_loads(project, tree, d):
    """The modules with the listed theorems and witnesses of a folder, and those of the folders that it imports."""
    def shown(x): return {r[1] for rows in listed(project, x).values() for r in rows} | {m for m in tree.own if m.startswith(x.replace('/', '.') + '.') and '.Witness' in m}
    own = shown(d); under = tree.closure(own & set(tree.path))
    return own, {x: shown(x) for x in indexed(project) if x != d and any(m.startswith(x.replace('/', '.') + '.') for m in under)}
def inhab_rows(project, tree, d, env, names=()):
    built = lambda m: any(os.path.exists('%s/%s.olean' % (p, m.replace('.', '/'))) for p in env['LEAN_PATH'].split(':'))
    own, near = inhab_loads(project, tree, d); tops = lambda x: [r for rows in listed(project, x).values() for r in rows]
    lost = sorted({r[1] for r in tops(d) if not built(r[1])}); own = set(filter(built, own))
    if lost: return {'fault': 'not built: ' + ' '.join(lost)}
    def search(own, loads, before='', skip=()):
        done = [':'.join(r[:2]) if r[0] != 'BRANCH' else r[-1] for r in (l.split('\t') for l in before.split('\n')) if r[0] in ('TYPE', 'PREMISE', 'BRANCH')]
        with tempfile.NamedTemporaryFile('w') as job:
            job.write(''.join('%s %s\n' % x for x in [('root', r) for r in lint.folders(project)] + [('load', m) for m in sorted(own) + sorted(loads)]
                              + [('top' if r[1] in own else 'listed', r[0]) for r in tops(d)] + [('listed', r[0]) for x in near for r in tops(x)]
                              + [('done', x) for x in done] + [('skip', x) for x in skip] + [('no', 'branches')] * check.args.no_branches)); job.flush()
            said = check.heavy(check.lean(HERE + '/Inhab.lean', job.name, *names), 1.5, env=env).stdout
        clash = re.search(r"import (\S+) failed, environment already contains .* from (\S+)", said)  # two modules may declare one name
        last = re.findall(r'(?m)^START\t(\S+)$', said)[-1:]; said = before + re.sub(r'(?m)^START.*\n', '', said)
        if last and not said.endswith('END\n') and len(skip) < 40:  # a task took too much time or memory
            return search(own, loads, said[:said.rfind('\n') + 1] + 'CUT\t%s\ttoo much work\n' % last[0][5:] * (last[0][5:] in [r[0] for r in tops(d)]), (*skip, last[0]))
        if not clash: return said
        over = lambda ms, x: {m for m in ms if x in tree.closure([m])}
        for x in clash.groups():
            if not over(own, x): return search(own, loads - over(loads, x))
        part = over(own, clash[1])
        return said if part & over(own, clash[2]) else search(part, loads - over(loads, clash[2])) + search(own - part, loads - over(loads, clash[1]))
    said = search(own, {m for x in near.values() for m in x if built(m)} - own)
    if names: print(said)
    rows = [l.split('\t') for l in said.split('\n')]; split = lambda x: x.split(',') if x else []; best = 'shown proof built empty none unknown'.split()
    def need(k):
        found = {}
        for r in sorted((r for r in rows if r[0] == k), key=lambda r: (r[1], best.index(r[4]))):
            x = found.setdefault(r[1], dict(name=r[1], kind=r[2], role=r[3], status=r[4], by=split(r[5]), tops=[])); x['tops'] += split(r[6])
            if r[3] in ('assumed', 'either'): x['role'] = r[3]
        return list(found.values())
    out = dict(types=need('TYPE'), premises=need('PREMISE'), theorems={}, cut=[r[1:] for r in rows if r[0] == 'CUT'], refused=[r[1] for r in rows if r[0] == 'REFUSED']); order = 'plain shown built named unknown apart none'.split()
    for r in (r for r in rows if r[0] == 'BRANCH'):
        t = out['theorems'].setdefault(r[1], dict(status='plain', branches=0, by=[], missing=[])); t['branches'] += 1; t['status'] = max(t['status'], r[2], key=order.index)
        t['by'] = list(dict.fromkeys(t['by'] + split(r[3])))[:6]; t['missing'] += [x for x in [[r[2]] + split(r[4])] if r[2] in order[5:] and x not in t['missing']]
    if not said.endswith('END\n') or 'uncaught exception: import' in said: out['fault'] = 'Lean says: ' + said.strip()[-300:]
    return out
def inhab_folder(project, tree, d, env, names=()):
    start = time.time(); out = inhab_rows(project, tree, d, env, names); count = lambda rows: ' '.join('%s %d' % x for x in sorted(Counter(r['status'] for r in rows).items())) or 'no row'
    bad = ['%s %s has no %s (%s)' % (r['kind'], r['name'], w, ' '.join(r['tops'][:3])) for k, w in (('types', 'member'), ('premises', 'instance')) for r in out.get(k, [])
           if r['status'] in ('none', 'empty', 'unknown') and r['role'] in ('assumed', 'either') and r['name'] not in UNMET] + [out[k] for k in ['fault'] if k in out] + ['the search stops short: ' + ' '.join(x) for x in out.get('cut', []) if x[0] not in UNMET or x[1:] == ['no such theorem']]
    notes = ['%s: %s' % (t, '; '.join('%s %s' % ({'none': 'no instance at its arguments of', 'apart': 'no joint instance of'}[x[0]], ' '.join(x[1:])) for x in r['missing']))
             for t, r in out.get('theorems', {}).items() if r['missing']]
    print(''.join('  inhab: %s\n' % x for x in bad) + ''.join('  note: %s\n' % x[:240] for x in notes) + '%s %s: types %s; premises %s; theorems %s (%d s)' % ('fail' if bad else 'pass', d,
          count(out.get('types', [])), count(out.get('premises', [])), count(out.get('theorems', {}).values()), time.time() - start), flush=True)
    return out, not bad
def check_inhab(project, env):
    args = check.args; tree = Tree([project] + [LEAN] * (project != LEAN)); names = [x for x in args.folders if '/' not in x]
    chosen = [d for d in indexed(project) if args.folders == names or any((d + '/').startswith(x.rstrip('/') + '/') or x.startswith(d + '/') for x in args.folders)]
    if not chosen: print('  inhab: no folder with an index matches ' + ' '.join(args.folders)); return False
    wanted = [inhab_loads(project, tree, d) for d in chosen]
    check.run(['lake', 'build'] + ['+' + m for m in sorted({m for own, near in wanted for m in own.union(*near.values()) if m in tree.path})], cwd=project)
    done = {}; turn = threading.Lock()
    def one(d):
        result = inhab_folder(project, tree, d, env, names)
        with turn:
            done[d] = result
            if args.json: Path(args.json).write_text(json.dumps({x: done[x][0] for x in sorted(done)}, indent=0), encoding='utf-8')
    with ThreadPoolExecutor(args.jobs) as ex: list(ex.map(one, chosen))
    return bool(chosen) and all(x[1] for x in done.values())

def check_folders():
    args = check.args; project = check.PROJECT; whole = not args.folders; every = folders(project)
    faults = strays(project) + ['there is no folder of modules'] * (not every)
    if faults: print(''.join('  layout: %s\n' % x for x in faults) + 'fail layout'); return False
    if whole: args.folders = every; args.strict = True
    named = [d.rstrip('/') + '/' for d in args.folders]
    def sweep(age):  # the files that lake leaves for each module of another note, as check_folders removes ours
        for f in (f for d in set(OTHERS.values()) for f in check.walk(d, '.lake/build/ir', lambda f: f.endswith('.setup.json'))):
            try:
                if time.time() - os.path.getmtime(f) > age: os.remove(f)
            except FileNotFoundError: pass
    over = threading.Event(); threading.Thread(target=lambda: [sweep(600) for _ in iter(lambda: over.wait(120), True)], daemon=True).start()
    good = check.check_folders(); over.set(); sweep(0); tree = Tree.last
    for d in every if whole else []:
        inside = lambda m: m.startswith(d.replace('/', '.') + '.')
        if not any(inside(r[1]) for x in every for rows in listed(project, x).values() for r in rows) and not any(inside(i) for m in tree.own if not inside(m) for i in tree.imports(m)):
            print('fail %s: no TOPS.txt names a theorem, and no other folder imports this one' % d); good = False
    return good and (args.build or args.vectors or check_index(named, whole, args.index))

def index_control(home):
    """A control of the index, or of the search for members, holds a small note, and EXPECT has words of what the stage must print."""
    global LEAN
    kept = LEAN, check.LEAN_PATH; note = tempfile.mkdtemp(); shutil.copytree(home, note, dirs_exist_ok=True); said = io.StringIO()
    LEAN = check.PROJECT = note + '/lean'; check.LEAN_PATH = LEAN + ':' + kept[1]; tree = Tree([LEAN]); index.faults.clear()
    for m in tree.ordered(tree.own): check.run([check.SYSROOT + '/bin/lean', '-o', tree.path[m][:-4] + 'olean', tree.path[m]], cwd=LEAN, env=dict(os.environ, LEAN_PATH=check.LEAN_PATH))
    with contextlib.redirect_stdout(said):
        good = inhab_folder(LEAN, tree, 'Control/Part', dict(os.environ, LEAN_PATH=check.LEAN_PATH))[1] if '/inhab-' in home else check_index(['Control/Part/'], False, False)
    LEAN, check.LEAN_PATH = kept; check.PROJECT = LEAN; shutil.rmtree(note); stage, *words = check.listed(home + '/EXPECT')[0]; expect = ' '.join(words)
    seen = expect in said.getvalue() and good == ('pass' in (stage, words[0]))
    return seen, '%s %s: %s' % ('as expected' if seen else 'WRONG', home, said.getvalue().strip().split('\n')[0].strip()[:110])
def check_controls():
    """The controls of note 000001 and ours, which may import modules of other notes."""
    ours = [HERE + '/controls/' + x for x in sorted(os.listdir(HERE + '/controls'))]; pages = [x for x in ours if os.path.isdir(x + '/lean')]
    names = sorted(os.listdir(check.here + '/controls')) + [x for x in ours if x not in pages]
    needs = sorted({i for p in check.walk(HERE, 'controls', lambda f: f.endswith('.lean')) for i in lint.imports(lint.source(p)) if other(i) and lint.import_ok(i)})
    p = check.run(['lake', 'build'] + ['+' + i for i in needs], cwd=LEAN)
    if p.returncode: print(p.stdout[-2000:]); return False
    with ThreadPoolExecutor(max(1, check.args.jobs // 2)) as ex: results = list(ex.map(check.check_control, names))
    results += map(index_control, pages)
    p = check.run([sys.executable, '-IB', __file__, 'Vrf/NoSuchPart']); seen = p.returncode == 1 and 'layout: no module lies under' in p.stdout
    results.append((seen, '%s mistyped-folder: %s' % ('as expected' if seen else 'WRONG', p.stdout.strip().replace('\n', ' | ')[-110:])))
    for _, line in results: print(line.replace(HERE + '/controls/', ''))
    return all(r[0] for r in results)

def places(project):
    return [subprocess.run(['lake', 'env', 'printenv', v], cwd=project, stdout=subprocess.PIPE, text=True, check=True).stdout.strip().split('\n')[-1] for v in ('LEAN_PATH', 'LEAN_SYSROOT')]
def main():
    ap = argparse.ArgumentParser(usage=__doc__); ap.add_argument('folders', nargs='*')
    for f in 'index inhab no-branches ties tops controls build vectors strict sandbox'.split(): ap.add_argument('--' + f, action='store_true')
    ap.add_argument('--jobs', type=int, default=max(1, os.cpu_count() // 2))
    ap.add_argument('--json'); ap.add_argument('--share', default='1/1'); ap.set_defaults(script=None)
    args = check.args = ap.parse_args(); given = {k for k, v in vars(args).items() if v and k not in ('jobs', 'share')}
    share, shares = map(int, args.share.split('/')); every = check.scripts; check.scripts = lambda *a: every(*a)[share - 1::shares]
    if not 0 < share <= shares or shares > 1 and not args.vectors: ap.error('--share takes K/N with K from 1 to N, and serves --vectors')
    if args.jobs < 1: ap.error('--jobs takes a number above 0')
    if args.controls and given - {'controls'}: ap.error('--controls runs the controls alone')
    if (args.inhab or args.json or args.no_branches) and given - {'json', 'no_branches', 'ties', 'folders'} != {'inhab'}:
        ap.error('--inhab takes folders, and no option but --ties, --json and --no-branches, which go with it alone')
    if args.index and (args.build or args.vectors): ap.error('--index follows the audit, which --build and --vectors leave out')
    check.places = threading.Semaphore(args.jobs); project = check.PROJECT = LEAN + ('/ties' if args.ties else '')
    try:
        faults = [x for b in {LEAN, project} for x in check.layout(b, b != LEAN)] + check.standards()  # ahead of the first call of lake, which reads these files
        if faults: print(''.join('  layout: %s\n' % x for x in faults) + 'fail layout\nFAIL'); return 1
        if os.path.exists(project + '/.lake/package-overrides.json'): print('  note: .lake/package-overrides.json takes packages from other places')
        check.LEAN_PATH, check.SYSROOT = places(project)
        if args.inhab: good = check_inhab(project, dict(os.environ, LEAN_PATH=check.LEAN_PATH))
        else: good = check_controls() if args.controls else check_folders()
    except Exception as e: print('  script: %s: %s' % (type(e).__name__, e)); good = False
    short = [x for x, y in (('no audit', args.build or args.vectors), ('tops alone', args.tops), ('in the sandbox', args.sandbox), ('members alone', args.inhab)) if y]
    print(('PASS' if good else 'FAIL') + (' (%s)' % ', '.join(short) if short else '')); return 0 if good else 1

if __name__ == '__main__': sys.exit(main())
