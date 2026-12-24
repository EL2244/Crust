#!/usr/bin/env python3
"""runner.py DOC DIR plain|fast: builds DIR/run, the vector runner for the operations in lean/Run/DOC.lean.
plain runs the definitions of DOC themselves, by emptying its Fast.lean."""
import hashlib, os, re, shlex, shutil, signal, subprocess, sys

ROOT = os.path.realpath(os.path.join(os.path.dirname(__file__), ".."))
BUILT, OBJECTS = f"{ROOT}/lean/.lake/build", f"{ROOT}/lean/.lake/objects"

class Time(Exception):
    """A command used up its processor time, or was killed for want of memory."""

def sh(cmd, cwd, limit, said=None, **env):
    """Whether the command succeeds. It is stopped at the first error that Lean prints, which is added to said."""
    with subprocess.Popen(["sh", "-c", f"ulimit -t {limit}; {cmd}"], cwd=cwd, stdout=subprocess.PIPE, text=True,
                          stderr=subprocess.DEVNULL, env={**os.environ, **env}, errors="replace") as p:
        if error := next((line for line in p.stdout if ": error" in line), None):
            p.terminate()
            if said is not None:
                said.append(error)
        if p.wait() in (-signal.SIGXCPU, -signal.SIGKILL):
            raise Time(cmd)
        return p.returncode == 0

def imports(m, find):
    """The modules that m needs and find locates, in the order of compilation, each with its direct imports."""
    order = {}
    def visit(m):
        if m not in order and (path := find(m)):
            direct = [i.replace(".", "/") for i in re.findall(r"^import (\S+)", open(path).read(), re.M)]
            for i in direct:
                visit(i)
            order[m] = direct
    visit(m)
    return order

def above(order, roots):
    """The modules in order that are among the roots or import one, directly or not."""
    found = []
    for m, direct in order.items():
        if m in roots or any(i in found for i in direct):
            found.append(m)
    return found

def prepare(doc, d, plain):
    """Fills d with the sources and what Lake has built of them. Gives all modules and those to compile."""
    subprocess.run(["lake", "-q", "--log-level=error", "build", f"Run.{doc}", "Run.Lines"], cwd=f"{ROOT}/lean", check=True)
    shutil.copytree(f"{ROOT}/lean", d, dirs_exist_ok=True, ignore=shutil.ignore_patterns(".lake"))
    open(f"{d}/Main.lean", "w").write(f"import Run.Lines\nimport Run.{doc}\ndef main := Run.run Run.{doc}.ops\n")
    fast = f"{d}/Standards/{doc}/Fast.lean"
    if plain and os.path.exists(fast):
        open(fast, "w").write(f"import Standards.{doc}\n")
    order = imports("Main", lambda m: os.path.exists(f"{d}/{m}.lean") and f"{d}/{m}.lean")
    again = above(order, ["Main"] + [f"Standards/{doc}"] * plain)
    for m in set(order) - set(again):
        shutil.copy(f"{BUILT}/lib/lean/{m}.olean", f"{d}/{m}.olean")
        shutil.copy(f"{BUILT}/ir/{m}.c", f"{d}/{m}.c")
    return list(order), again

def lean(d, m, limit, path, said=None):
    return sh(f"exec lean -DautoImplicit=false -R . -o {m}.olean -c {m}.c {m}.lean", d, limit, said, LEAN_PATH=path)

def link(d, modules, keep, level=1):
    """Object files are found by the hash of their source, and new ones are kept if keep is set."""
    os.makedirs(OBJECTS, exist_ok=True)
    objects = []
    for m in modules:
        o = f"{OBJECTS}/{hashlib.sha256(open(f'{d}/{m}.c', 'rb').read()).hexdigest()}.o"
        if not os.path.exists(o):
            assert sh(f"leanc -O{level} -c -o {m}.o {m}.c", d, 900), m
            if keep:
                os.replace(shutil.copy(f"{d}/{m}.o", f"{o}.{os.getpid()}"), o)
            o = f"{d}/{m}.o"
        objects.append(o)
    assert sh(f"leanc -o run {shlex.join(objects)}", d, 300)

if __name__ == "__main__":
    doc, d, mode = sys.argv[1], os.path.realpath(sys.argv[2]), sys.argv[3]
    modules, again = prepare(doc, d, mode == "plain")
    for m in again:
        assert lean(d, m, 1800, os.path.realpath(d)), m
    link(d, modules, True)
