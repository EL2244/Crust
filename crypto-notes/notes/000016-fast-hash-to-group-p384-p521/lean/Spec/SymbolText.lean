import Gen.SymbolText
import Spec.Symbol
import NistP.Edge.Sym.PathSound

/-!
# Calls of the functions of code/c/symbol.c

The text, its semantics, `Call`, `Ins`, `PairOk` and `Sum.Gives` are those of note 000002 (proofs/NistP/Edge).
The text is read as gcc compiles it for AArch64 with the step in C.
-/
namespace Symbol
open NistP.Edge NistP.Edge.Sym

/-- An array of `n` words that is read, or written. -/
def array (n : Nat) (out : Bool) : Shape := ⟨8, 8 * n, out⟩

/-- `uint64_t f(const uint64_t *x)` -/
def one (f : String) (n : Nat) : Sum := ⟨f, [.arr 0 true false], [array n false], false, true, 6, none⟩
/-- `void f(uint64_t out[2], const uint64_t *x, const uint64_t *y)`; `out` may overlap the inputs. -/
def two (f : String) (n : Nat) : Sum :=
  ⟨f, [.arr 0 false true, .arr 1 true false, .arr 2 true false], [array 2 true, array n false, array n false],
    true, false, 7, none⟩
/-- `uint64_t f(uint64_t *inv, const uint64_t *x)`; `inv` may overlap `x`. -/
def inverse (f : String) (n : Nat) : Sum :=
  ⟨f, [.arr 0 false true, .arr 1 true false], [array n true, array n false], true, true, 8, none⟩

/-- `void step(regs *w)` -/
def once : Sum := ⟨"step", [.arr 0 true true], [array 5 true], false, false, 0, none⟩
def Regs.words (w : Regs) : List Word := [w.a, w.g, w.c, w.s, w.t]

/-- In every memory that holds the program and, at the arguments, the words `x`, the call ends without undefined
behaviour, writes nothing but its output, and gives `r`: the words of the output, then the value returned. -/
def Gives (P : Program) (X : Outside) (u : Sum) (x r : List Word) : Prop :=
  ∀ m args, P.Loaded m → Ins m u.objs u.params args x → (u.params.zip args).Pairwise (PairOk u) →
    Call P X u.name args m (u.Gives m args r)

def Returns (u : Sum) (x r : List Word) : Prop := ∀ X, Gives text X u x r

/-- The text without its step. The rest of the file is the same for the step in AArch64 assembly. -/
def frame : Program := { text with funcs := text.funcs.filter (·.1 != "step") }

/-- The same of the rest of the text, for every function outside it that makes a step. -/
def ReturnsOver (u : Sum) (x r : List Word) : Prop :=
  ∀ X, (∀ w : Regs, Gives frame X once w.words (step w).words) → Gives frame X u x r

end Symbol
