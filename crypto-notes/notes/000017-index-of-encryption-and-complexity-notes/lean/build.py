#!/usr/bin/env python3
"""Compiles a project, or some of its modules, together with everything they import.

usage: python3 build.py PROJECT [MODULE ...]

It needs Lean 4.34.1 on the PATH, and a compiled Mathlib in the folder that MATHLIB names (see README.md). An interrupted build resumes where it stopped.
Environment: JOBS (processes at once, default 4; allow 4.5 GB each), OUT (default out/),
WRAP (a command put before every Lean process), EXTRA_PATH (compiled libraries from elsewhere).

A project is a folder beside this script, or one that projects.json names. This script reads two fields of its project.json:
  needs       the projects whose modules it imports
  flags       Lean options by prefix of the module name; the longest prefix wins, and the default is STRICT below
"""
import fcntl, glob, hashlib, json, os, re, resource, shlex, subprocess, sys, time
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from functools import cached_property, lru_cache

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.abspath(os.environ.get('OUT', os.path.join(HERE, 'out')))
JOBS = int(os.environ.get('JOBS', '4'))
WRAP = shlex.split(os.environ.get('WRAP', ''))
EXTRA = [p for p in os.environ.get('EXTRA_PATH', '').split(':') if p]
if MATHLIB := os.environ.get('MATHLIB'):
    EXTRA += [d for package in ('', '.lake/packages/*', 'packages/*')
              for d in sorted(glob.glob(os.path.join(os.path.realpath(MATHLIB), package, '.lake/build/lib/lean'))) if d not in EXTRA]
BASE = ['-j1', '--tstack=65536', '-DElab.async=false', '-Dlinter.all=false', '-Dlinter.deprecated=true']
STRICT = ['-DautoImplicit=false', '-DrelaxedAutoImplicit=false']
BIG_STACK = {'LEAN_STACK_SIZE_KB': '1000000', 'LEAN_NUM_THREADS': '1'}
GIVEN = ('Init', 'Std', 'Lean', 'Mathlib', 'Batteries', 'Aesop', 'Qq', 'ProofWidgets', 'Plausible', 'ImportGraph', 'LeanSearchClient', 'Cli')
HEADER = re.compile(r'\s*(?:public\s+|private\s+|meta\s+)*(?:module\b|prelude\b|import\b\s*(?:all\s+)?(\S+))')
TOKEN = re.compile(r'''--[^\n]*|/-|(?<![\w'])'(?:\\.|[^\\'])'|«[^»]*»|(?<![\w'])r(#*)".*?"\1|"(?:\\.|[^\\"])*"''', re.S)
NESTING = re.compile(r'/-|-/')
sys.setrecursionlimit(100000)
for limit in (resource.RLIMIT_STACK, resource.RLIMIT_DATA):
    resource.setrlimit(limit, (resource.getrlimit(limit)[1],) * 2)


def read(path):
    return open(path, encoding='utf8').read() if os.path.exists(path) else ''


def digest(*parts):
    return hashlib.sha256('\0'.join(parts).encode()).hexdigest()


def pieces(src):
    """Splits Lean source into pairs (kind, text), where kind is code, string or comment."""
    i = 0
    while m := TOKEN.search(src, i):
        yield 'code', src[i:m.start()]
        i, depth = m.end(), int(m.group() == '/-')
        while depth and (n := NESTING.search(src, i)):
            i, depth = n.end(), depth + (1 if n.group() == '/-' else -1)
        yield 'comment' if m.group()[0] in '-/' else 'string', src[m.start():i]
    yield 'code', src[i:]


def without_comments(src):
    text = ''.join(t for kind, t in pieces(src) if kind != 'comment')
    return '\n'.join(line.rstrip() for line in text.split('\n') if line.strip())


def imports(code):
    names, i = {}, 0
    while m := HEADER.match(code, i):
        names[m.group(1) or 'Init'], i = True, m.end()
        if not re.fullmatch(r'\w+(\.\w+)*', m.group(1) or 'Init', re.A):
            sys.exit('The module name %s is not plain.' % m.group(1))
    return [n for n in names if n.split('.')[0] not in ('Init', 'Std', 'Lean')]


@lru_cache(None)
def basis():
    """Names the Lean and the compiled libraries in use, so that a change of either makes every module stale."""
    files = [os.path.join(d, f) for d in EXTRA for f in sorted(os.listdir(d)) if f.endswith(('.olean', '.trace'))]
    return digest(subprocess.check_output(['lean', '--version'], text=True, cwd=HERE), *map(file_digest, files))


def file_digest(path):
    return hashlib.sha256(open(path, 'rb').read()).hexdigest() if os.path.exists(path) else ''


def run(cmd, **env):
    r = subprocess.run(WRAP + cmd, env={**os.environ, **env}, cwd=HERE, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return r.returncode == 0, r.stdout + ('\nStopped by signal %d.\n' % -r.returncode if r.returncode < 0 else '')


def executable(src, folder=os.path.join(OUT, 'programs')):
    """Compiles a Lean program and returns its path."""
    exe = os.path.join(folder, 'P' + digest(src, basis())[:16])
    os.makedirs(os.path.dirname(exe), exist_ok=True)
    with open(exe + '.lock', 'w') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not os.path.exists(exe):
            open(exe + '.lean', 'w', encoding='utf8').write(src)
            lib = subprocess.check_output(['lean', '--print-libdir'], text=True, cwd=HERE).strip()
            for cmd in (['lean', '-R', os.path.dirname(exe), '-c', exe + '.c', exe + '.lean'],
                        ['leanc', '-O1', '-o', exe, exe + '.c', '-lleanshared', '-Wl,-rpath,' + lib]):
                ok, out = run(cmd)
                if not ok:
                    raise RuntimeError(out)
    return exe


class Project:
    def __init__(self, folder):
        self.folder = folder
        self.config = json.load(open(os.path.join(folder, 'project.json')))
        for flag in sum(self.config.get('flags', {}).values(), []):
            if not re.fullmatch(r'-D(?!debug|warn|weak)[\w.]+=\w+', flag):
                sys.exit('%s: the flag %s is not allowed.' % (folder, flag))
        self.out = os.path.join(OUT, os.path.relpath(folder, HERE).replace('../', '').replace('/', '_'))

    @cached_property
    def visible(self):
        """This project and all that it needs, directly or not. Two projects may need each other."""
        found = [self]
        for p in found:
            found += [q for q in map(project, p.config.get('needs', [])) if q not in found]
        return found

    def source(self, name):
        return os.path.join(self.folder, *name.split('.')) + '.lean'

    def find(self, name):
        """The module of this name, or None if it is in EXTRA_PATH."""
        for p in self.visible:
            if os.path.exists(p.source(name)):
                return module(p, name)
        if not any(os.path.exists(os.path.join(d, *name.split('.')) + '.olean') for d in EXTRA):
            sys.exit('%s: there is no module %s' % (os.path.basename(self.folder), name))

    def modules(self):
        files = [os.path.join(d, f) for d, _, fs in os.walk(self.folder, followlinks=True) for f in fs if f.endswith('.lean')]
        return [self.find(os.path.relpath(f, self.folder)[:-5].replace('/', '.')) for f in sorted(files)]


class Module:
    def __init__(self, proj, name):
        if name.split('.')[0] in GIVEN:
            sys.exit('%s: a module of ours may not be named %s.' % (proj.folder, name))
        self.project, self.name = proj, name
        table = {'': STRICT, **proj.config.get('flags', {})}
        self.flags = table[max((p for p in table if not p or (name + '.').startswith(p + '.')), key=len)]
        self.file = proj.source(name)
        text = read(self.file)
        code = without_comments(text)
        self.deps = [d for d in map(proj.find, imports(code)) if d]
        self.size, self.text_key = len(text) + 3000, digest(text)
        included = [file_digest(os.path.join(os.path.dirname(self.file), *re.findall(r'"([^"]*)"', path)))
                    for path in re.findall(r'\binclude_str\s*\(?((?:\s*/?\s*"[^"]*")+)', code)]
        # A change to comments alone recompiles this module but not the modules that import it.
        self.code_key = digest(name, code, json.dumps(self.flags), basis(), *included, *(d.code_key for d in self.deps))
        self.key = digest(self.text_key, self.code_key)


module = lru_cache(None)(Module)
project_at = lru_cache(None)(Project)


def project(name):
    folders = json.loads(read(os.path.join(HERE, 'projects.json')) or '{}')
    return project_at(os.path.normpath(os.path.join(HERE, folders.get(name, name))))


def closure(targets):
    """The targets and all that they import, imports first."""
    seen = {}
    def visit(m):
        if m not in seen:
            for d in m.deps:
                visit(d)
            seen[m] = True
    for m in targets:
        visit(m)
    return list(seen)


def is_current(m, stem):
    return read(stem + '.key') == m.key + file_digest(stem + '.olean')


def compile_module(m, into):
    stem = os.path.join(into or m.project.out, *m.name.split('.'))
    if is_current(m, stem):
        return True
    os.makedirs(os.path.dirname(stem), exist_ok=True)
    with open(stem + '.key', 'a') as key:
        fcntl.flock(key, fcntl.LOCK_EX)
        if is_current(m, stem):
            return True
        if digest(read(m.file)) != m.text_key:
            print('FAIL', m.name, '0s\nThe file changed during the build.', flush=True)
            return False
        key.truncate(0)
        path, start = into or ':'.join([p.out for p in m.project.visible] + EXTRA), time.time()
        ok, out = run(['lean'] + BASE + m.flags + ['-R', m.project.folder, '-o', stem + '.olean', '-i', stem + '.ilean', m.file],
                      LEAN_PATH=path)
        if digest(read(m.file)) != m.text_key:
            ok, out = False, 'The file changed during the build.'
        ok = ok and 'declaration uses' not in out
        print('OK' if ok else 'FAIL', m.name, '%ds' % (time.time() - start) + ('' if ok else '\n' + out.rstrip()), flush=True)
        if ok:
            with open(stem + '.log', 'w', encoding='utf8') as log:
                log.write(out)
            key.write(m.key + file_digest(stem + '.olean'))
    return ok


def build(modules, into=None):
    """Compiles a list of modules, given imports first. Imports outside the list must already be compiled."""
    height = {m: m.size for m in modules}
    for m in reversed(modules):
        for d in m.deps:
            if d in height:
                height[d] = max(height[d], height[m] + d.size)
    todo, done, running = sorted(modules, key=lambda m: -height[m]), set(), {}
    with ThreadPoolExecutor(JOBS) as pool:
        while True:
            ready = (m for m in list(todo) if all(d in done or d not in height for d in m.deps))
            while len(running) < JOBS and (m := next(ready, None)):
                todo.remove(m)
                running[pool.submit(compile_module, m, into)] = m
            if not running:
                break
            for f in wait(running, return_when=FIRST_COMPLETED).done:
                m = running.pop(f)
                if f.result():
                    done.add(m)
    print('built %d of %d modules' % (len(done), len(modules)), flush=True)
    return len(done) == len(modules)


if __name__ == '__main__':
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    proj = project(sys.argv[1])
    sys.exit(0 if build(closure([proj.find(n) for n in sys.argv[2:]] or proj.modules())) else 1)
