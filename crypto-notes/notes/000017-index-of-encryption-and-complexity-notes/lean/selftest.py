#!/usr/bin/env python3
"""Tests the checker. It writes a small paper with a library and a second paper that it needs, plants one fault at a time,
and expects check.py to refuse each of them and to accept the paper without a fault.

usage: MATHLIB=/path/to/mathlib4 python3 selftest.py
"""
import json, os, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.abspath(os.environ.get('CHECKER', os.path.dirname(os.path.abspath(__file__))))
PAPER = {'needs': ['shared', 'other'], 'programs': ['Paper.Bad'], 'trusted': ['Paper.Definitions', 'Paper.Statements'],
         'checks': {'main': {'modules': ['Paper.Main'], 'statements': ['Paper.Statements'],
                             'theorems': ['Paper.one', 'Paper.two'], 'steps': ['Paper.step']}}}
SOUND = {
    'lean/projects.json': json.dumps({'paper': '../paper', 'other': '../other'}),
    'lean/shared/project.json': json.dumps({'library': True, 'needs': [], 'programs': ['Shared.Bad']}),
    'lean/shared/Shared/Even.lean': 'import Mathlib.Order.Basic\ndef Twice (n : Nat) : Prop := ∃ k, n = k + k\n',
    'lean/shared/Shared/Lemma.lean': 'import Shared.Even\ntheorem twice_four : Twice 4 := ⟨2, rfl⟩\n',
    'other/project.json': json.dumps({'needs': ['shared'], 'trusted': ['Other.Definitions'], 'checks': {}}),
    'other/Other/Definitions.lean': 'import Mathlib.Order.Basic\ndef Other.five : Nat := 5\n',
    'other/Other/Lemma.lean': 'import Other.Definitions\ntheorem Other.le : 4 ≤ Other.five := by decide\n',
    'paper/project.json': json.dumps(PAPER),
    'paper/Paper/Definitions.lean': 'import Shared.Even\nimport Other.Definitions\ndef Paper.four : Nat := 4\n',
    'paper/Paper/Statements.lean': 'import Paper.Definitions\nnamespace Paper\ndef First : Prop := Twice four\n'
                                   'def Second : Prop := four ≤ Other.five\nend Paper\n',
    'paper/Paper/Main.lean': 'import Paper.Statements\nimport Shared.Lemma\nimport Other.Lemma\nnamespace Paper\n'
                             'theorem one : First := twice_four\ntheorem two : Second := Other.le\n'
                             'theorem step : four = 4 := rfl\nend Paper\n',
}
MAIN, STATED, DEFINED = 'paper/Paper/Main.lean', 'paper/Paper/Statements.lean', 'paper/Paper/Definitions.lean'
EVEN, LEMMA, OTHER = 'lean/shared/Shared/Even.lean', 'lean/shared/Shared/Lemma.lean', 'other/Other/Lemma.lean'
ONE = 'theorem one : First := twice_four'
UNCHECKED = '''import Lean
open Lean Elab Command in
run_cmd liftCoreM <| withOptions (·.setBool (.mkStr `debug ("skip" ++ "KernelTC")) true) <|
  addDecl (.thmDecl {name := `bad, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro})
'''
ADDED = '''import Lean
open Lean Elab Command in
run_cmd liftCoreM <| addDecl (.axiomDecl {name := `bad, levelParams := [], type := mkConst ``False, isUnsafe := false})
'''
HOLE = '''import Lean
open Lean Elab Command in
run_cmd liftCoreM <| addDecl (.thmDecl {name := `bad, levelParams := [], type := mkConst ``False,
  value := mkApp2 (mkConst (.mkSimple ("sor" ++ "ryAx")) [.zero]) (mkConst ``False) (mkConst ``false)})
'''


def edit(file, old, new):
    assert SOUND[file].count(old) == 1, old
    return {file: SOUND[file].replace(old, new)}


def listed(**change):
    config = json.loads(json.dumps(PAPER))
    for key, value in change.items():
        (config['checks']['main'] if key in config['checks']['main'] else config)[key] = value
    return {'paper/project.json': json.dumps(config)}


def using(file, module, text):
    """The first theorem follows from a false lemma named bad in a new module."""
    return {file: text, MAIN: 'import %s\n' % module + SOUND[MAIN].replace(ONE, 'theorem one : First := bad.elim')}


WEAK_EVEN = edit(EVEN, '∃ k, n = k + k', 'n = n') | edit(LEMMA, '⟨2, rfl⟩', 'rfl')
FAULTS = {  # name: (files that change, words of the refusal)
    'restated as True': (edit(MAIN, ONE, 'theorem one : True := trivial'), 'inline'),
    'states a proposition of the library': (edit(EVEN, 'def Twice', 'def Easy : Prop := True\ndef Twice')
                                            | edit(MAIN, ONE, 'theorem one : Easy := trivial'), 'inline'),
    'states a proposition of the definitions': (edit(DEFINED, 'def Paper.four', 'def Easy : Prop := True\ndef Paper.four')
                                                | edit(MAIN, ONE, 'theorem one : Easy := trivial'), 'inline'),
    'proves the other statement': (edit(MAIN, ONE, 'theorem one : Second := Other.le'), 'state Paper.Second'),
    'proves an unused statement': (edit(STATED, 'end Paper', 'def Spare : Prop := True\nend Paper')
                                   | edit(MAIN, ONE, 'theorem one : Spare := trivial'), 'nothing proves or uses Paper.First'),
    'statement left out': (listed(theorems=['Paper.two']), 'nothing proves or uses Paper.First'),
    'statement redefined beside the proof': ({MAIN: 'namespace Paper\ndef First : Prop := True\ndef Second : Prop := True\n'
        'theorem one : First := trivial\ntheorem two : Second := trivial\ntheorem step : 4 = 4 := rfl\nend Paper\n'}, 'declared twice'),
    'universe fixed': (edit(STATED, 'def First : Prop := Twice four', 'def First.{u} : Prop := ∀ _ : Sort u, Twice four')
                       | edit(MAIN, ONE, 'theorem one : First.{0} := fun _ => twice_four'), 'fixes a universe'),
    'name of Mathlib shadowed': (edit(STATED, 'def First : Prop := Twice four',
                                      'def Function.Injective (_ : Nat → Nat) : Prop := Twice 4\ndef First : Prop := Function.Injective (1 - ·)'), 'SHADOW'),
    'instance shadowed': (edit(STATED, 'def Second : Prop := four ≤ Other.five',
                               'local instance weak : LE Nat := ⟨fun _ _ => 4 ≤ Other.five⟩\ndef Second : Prop := Other.five ≤ four'), 'INSTANCE'),
    'instance shadowed in the library': (edit(EVEN, 'def Twice', 'instance weak : LT Nat := ⟨fun _ _ => True⟩\ndef Twice')
        | edit(STATED, 'Twice four', 'four < four') | edit(MAIN, ONE, 'theorem one : First := trivial'), 'INSTANCE'),
    'macro under a statement': (edit(STATED, 'def First', 'local macro_rules | `($_ ≤ $_) => `(LE.le 4 Other.five)\ndef First'), 'macro_rules'),
    'unknown name bound': (listed(flags={'': []}), 'may bind'),
    'opaque under a statement': (edit(STATED, 'Twice four', 'secret = secret') | edit(MAIN, ONE, 'theorem one : First := rfl')
                                 | edit(DEFINED, 'def Paper.four', 'opaque secret : Nat\ndef Paper.four'), 'opaque'),
    'axiom': (using('paper/Paper/Bad.lean', 'Paper.Bad', '@[simp] axiom bad : False\n'), 'axiom'),
    'axiom added by a program': (using('paper/Paper/Bad.lean', 'Paper.Bad', ADDED), 'uses the axiom bad'),
    'compiled evaluation': (edit(OTHER, 'by decide', 'by decide +native'), 'native'),
    'sorry in the library': (edit(LEMMA, 'theorem twice_four : Twice 4 := ⟨2, rfl⟩',
                                  'set_option warn.sorry false in\ntheorem twice_four : Twice 4 := sorry'), 'contains'),
    'sorry in a needed paper': (edit(OTHER, 'theorem Other.le : 4 ≤ Other.five := by decide',
                                     'set_option warn.sorry false in\ntheorem Other.le : 4 ≤ Other.five := sorry'), 'contains'),
    'sorry that nothing uses': (edit(LEMMA, 'theorem twice_four', 'set_option warn.sorry false in\ntheorem spare : False := sorry\n'
                                     'theorem twice_four'), 'contains'),
    'sorry added by a program': (using('lean/shared/Shared/Bad.lean', 'Shared.Bad', HOLE), 'Bad'),
    'unchecked lemma in the library': (using('lean/shared/Shared/Bad.lean', 'Shared.Bad', UNCHECKED), 'type mismatch'),
    'unchecked lemma that no group imports': ({'paper/Paper/Bad.lean': UNCHECKED}, 'type mismatch'),
    'unchecked lemma under a given name': (using('paper/Plausible/Bad.lean', 'Plausible.Bad', UNCHECKED), 'may not be named'),
    'kernel switched off by a flag': (listed(flags={'': ['-DautoImplicit=false', '-Ddebug.skipKernelTC=true']}), 'not allowed'),
    'untrusted import': (edit(STATED, 'import Paper.Definitions', 'import Paper.Definitions\nimport Other.Lemma'), 'not listed as trusted'),
    'untrusted import on one line': (edit(STATED, 'import Paper.Definitions', 'import Paper.Definitions import Other.Lemma'),
                                     'not listed as trusted'),
    'definitions not listed': (listed(trusted=['Paper.Statements']), 'not listed as trusted'),
    'trusted module missing': (listed(trusted=PAPER['trusted'] + ['Paper.Gone']), 'no trusted module'),
    'paper declared a library': (listed(library=True, trusted=[]), 'may not be a library'),
    'theorem listed as a step too': (edit(MAIN, ONE, 'theorem one : True := trivial') | listed(steps=['Paper.one']), 'listed twice'),
    'no theorems': (listed(theorems=[]), 'no theorems'),
    'no groups': (listed(checks={}), 'nothing to check'),
    'theorem missing': (listed(theorems=['Paper.one', 'Paper.two', 'Paper.three']), 'missing Paper.three'),
    'definition listed as a theorem': (listed(theorems=['Paper.one', 'Paper.two', 'Paper.four']), 'not a theorem'),
}


FALSE = edit(STATED, 'Twice four', 'four = 5')
SECOND, TURNED = 'def Second : Prop := four ≤ Other.five', 'def Second : Prop := Other.five ≤ four'
FORGED = '''import Lean
open Lean Elab Command
inductive Fake | a (n : Nat) | b (n : Nat) | c (n : Nat) | sort (l : Level) (d : UInt64)
@[reducible] unsafe def turn {α β : Type} (a : α) : β := PLift.down (@cast (PLift α) (PLift β) lcProof (PLift.up a))
unsafe def forged : Expr :=
  let d : UInt64 := (mkSort (.param `u)).data
  turn (Fake.sort (.param `u) (d &&& ~~~((1 : UInt64) <<< 43)))
theorem same (P : Prop) (a b : P) (m : P → Prop) (h : m a) : m b := h
unsafe def go : CommandElabM Unit := liftCoreM do
  let define (name : Name) (type value : Expr) :=
    addDecl (.defnDecl {name, levelParams := [`u], type, value, hints := .abbrev, safety := .safe})
  define `lift (.forallE `A (mkSort (.param `u)) forged .default) (.lam `A (mkSort (.param `u)) (.bvar 0) .default)
  define `h (mkSort (.param `u)) (mkApp (mkConst `lift [1]) (mkConst `Bool))
  let m := Expr.lam `x (mkConst `Bool) (mkApp3 (mkConst `Eq [1]) (mkConst `Bool) (.bvar 0) (mkConst `Bool.true)) .default
  let p := mkAppN (mkConst `same) #[mkConst `h [0], mkConst `Bool.true, mkConst `Bool.false, m,
    mkApp2 (mkConst `Eq.refl [1]) (mkConst `Bool) (mkConst `Bool.true)]
  addDecl (.thmDecl {name := `bad, levelParams := [], type := mkConst `False, value := mkApp (mkConst `Bool.false_ne_true) p})
run_cmd unsafe go
'''
FAULTS |= {
    'term with forged flags': (FALSE | using('paper/Paper/Bad.lean', 'Paper.Bad', FORGED), 'while replaying'),
    'import by path': (edit(MAIN, 'import Shared.Lemma', 'import Shared.Lemma\nimport Init.«/proc/self/cwd/x»'), 'not plain'),
    'program not listed': (edit(OTHER, 'theorem', 'run_cmd pure ()\ntheorem'), 'not listed among the programs'),
    'program that writes files': ({'paper/Paper/Bad.lean': 'import Lean\nrun_cmd IO.FS.writeFile "x" ""\n'}, 'contains "FS"'),
    'private instance': (edit(STATED, SECOND, 'private instance weak : LE Nat := ⟨fun _ _ => 4 ≤ Other.five⟩\n' + TURNED), 'INSTANCE'),
    'instance with an internal name': (edit(STATED, SECOND, 'instance eq_1 : LE Nat := ⟨fun _ _ => 4 ≤ Other.five⟩\n' + TURNED), 'INSTANCE'),
    'instance on a reducible type': (edit(STATED, SECOND, '@[reducible] def N := Nat\n'
                                          'instance weak : LE N := ⟨fun _ _ => (4 : Nat).le Other.five⟩\n' + TURNED), 'INSTANCE'),
    'instance of an abbreviated class': (edit(STATED, SECOND, 'abbrev L := LE Nat\n'
                                              'instance weak : L := ⟨fun _ _ => (4 : Nat).le Other.five⟩\n' + TURNED), 'INSTANCE'),
    'instance with an argument': (edit(STATED, SECOND, 'class C where\ninstance : C := {}\n'
                                       'instance weak [C] : LE Nat := ⟨fun _ _ => (4 : Nat).le Other.five⟩\n' + TURNED), 'INSTANCE'),
    'unchecked lemma that nothing uses': ({'paper/Paper/Bad.lean': UNCHECKED, MAIN: 'import Paper.Bad\n' + SOUND[MAIN]}, 'type mismatch'),
    'token that hides code': (edit(OTHER, 'theorem', 'notation "a--" => 1\ntheorem'), 'contains'),
    'weak flag': (listed(flags={'': ['-DautoImplicit=false', '-Dweak.warn.sorry=false']}), 'not allowed'),
    'statement with a parameter left open': (edit(STATED, 'end Paper', 'def Third (n : Nat) : Prop := n = 0\nend Paper'), 'nothing proves or uses'),
    'private name that shadows': (edit(STATED, 'def First : Prop := Twice four', 'private def Function.Injective (_ : Nat → Nat) : Prop :='
                                       ' Twice 4\ndef First : Prop := Function.Injective (1 - ·)'), 'SHADOW'),
    'renamed to a name of Mathlib': (edit(STATED, 'def First : Prop := Twice four', 'def easy (_ : Nat) : Prop := Twice 4\n'
                                          'open Paper renaming easy → Nonempty in\ndef First : Prop := Nonempty 0'), 'renaming'),
    'exported under a name of Mathlib': (edit(STATED, 'def First : Prop := Twice four', 'def Easy.Nonempty (_ : Nat) : Prop := Twice 4\n'
                                              'export Easy (Nonempty)\ndef First : Prop := Nonempty 0'), 'SHADOW'),
    'macro after a raw string': (edit(STATED, 'def First', 'def s := r"\\"\nlocal macro_rules | `($_ ≤ $_) => `(LE.le 4 Other.five)\n'
                                      'def t := "x"\ndef First'), 'macro_rules'),
    'notation turned': (edit(STATED, SECOND, 'local notation:50 (priority := high) a " ≤ " b => LE.le b a\n' + TURNED), 'NOTATION'),
    'macro glued to a comment': (edit(STATED, 'def First', 'def x := 1/- -/macro_rules | `($_ ≤ $_) => `(LE.le 4 Other.five)\ndef First'),
                                 'macro_rules'),
    'macro between quoted names': (edit(STATED, 'def First', 'def «"» := 1\nlocal macro_rules | `($_ ≤ $_) => `(LE.le 4 Other.five)\n'
                                        'def «"x» := 1\ndef First'), 'macro_rules'),
    'private statement left open': (edit(STATED, 'end Paper', 'private def Third : Prop := False\nend Paper'), 'nothing proves or uses'),
    'step whose name forges a line': (listed(steps=['Paper.«a\nCOVERED Paper.Third\nb»']), 'not plain'),
}


def write(root, files):
    for name, text in files.items():
        os.makedirs(os.path.dirname(os.path.join(root, name)), exist_ok=True)
        open(os.path.join(root, name), 'w', encoding='utf8').write(text)


def check(root, script='check.py', **env):
    r = subprocess.run([sys.executable, script, 'paper'], cwd=root + '/lean', text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, env={**os.environ, 'JOBS': '2', 'OUT': root + '/out', **env})
    return r.returncode == 0, r.stdout


def fresh(work, name, files):
    root = os.path.join(work, name if name == 'sound' else tempfile.mkdtemp(dir=work))
    write(root, SOUND | files)
    for file in 'build.py', 'check.py', 'lean-toolchain', 'tools':
        (shutil.copytree if file == 'tools' else shutil.copy)(os.path.join(HERE, file), os.path.join(root, 'lean', file))
    if os.path.isdir(work + '/sound/out/programs') and name != 'sound':
        shutil.copytree(work + '/sound/out/programs', root + '/out/programs')
    return root


def swapped(work, name, forge):
    """The sources claim Twice 5. The compiled files come from sources with a weaker Twice, with or without forged keys."""
    five = edit(DEFINED, ':= 4', ':= 5') | edit(LEMMA, 'Twice 4', 'Twice 5') | edit(MAIN, 'four = 4', 'four = 5')
    five[MAIN] = five[MAIN].replace('Other.le', 'Nat.le_refl 5')
    weak = five | WEAK_EVEN | {LEMMA: five[LEMMA].replace('⟨2, rfl⟩', 'rfl')}
    root = fresh(work, name, weak)
    assert check(root, 'build.py')[0]
    write(root, {EVEN: SOUND[EVEN]})
    forgery = ('import build as b, os\nfor m in b.closure(b.project("paper").modules()):\n'
               '    s = os.path.join(m.project.out, *m.name.split("."))\n'
               '    open(s + ".key", "w").write(m.key + (b.file_digest(s + ".olean") if %r and hasattr(b, "file_digest") else ""))\n' % forge)
    write(root, {'lean/forge.py': forgery})
    check(root, 'forge.py')
    return check(root)


def stale(work):
    """After a change of the given libraries, every module is compiled again."""
    root = fresh(work, 'stale', {'extra/Cli.trace': 'one'})
    check(root, 'build.py', EXTRA_PATH=root + '/extra')
    write(root, {'extra/Cli.trace': 'two'})
    out = check(root, 'build.py', EXTRA_PATH=root + '/extra')[1]
    return 'OK Paper.Main' not in out, out


def included(work):
    """After a change of a file that a module includes, the module is compiled again."""
    root = fresh(work, 'included', {OTHER: SOUND[OTHER] + 'def Other.text : String := include_str ".." / "data.txt"\n', 'other/data.txt': 'one'})
    check(root, 'build.py')
    write(root, {'other/data.txt': 'two'})
    out = check(root, 'build.py')[1]
    return 'OK Other.Lemma' not in out, out


def main():
    with tempfile.TemporaryDirectory() as work, ThreadPoolExecutor(int(os.environ.get('JOBS', '4'))) as pool:
        ok, out = check(fresh(work, 'sound', {}))
        print('accepted: the paper without a fault' if ok else out + 'REFUSED: the paper without a fault', flush=True)
        runs = {n: (pool.submit(lambda n=n, f=f: check(fresh(work, n, f))), sign) for n, (f, sign) in FAULTS.items()}
        runs['compiled files swapped'] = pool.submit(swapped, work, 'swapped', False), 'FAIL'
        runs['compiled files swapped and keys forged'] = pool.submit(swapped, work, 'forged', True), 'FAIL'
        runs['compiled files of another Mathlib'] = pool.submit(stale, work), 'OK'
        runs['compiled files of other included data'] = pool.submit(included, work), 'OK'
        for name, (run, sign) in runs.items():
            passed, out = run.result()
            good = not passed and sign in out
            ok = ok and good
            print('refused: ' + name if good else 'MISSED: %s\n%s' % (name, 'accepted' if passed else out[-600:]), flush=True)
    return ok


if __name__ == '__main__':
    sys.exit(0 if main() else 1)
