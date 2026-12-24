import Foundations.Notions.Cca

/-! # Obfuscators with a bound on their own circuit size -/

noncomputable section
namespace Notions
open Crypto Fin Filter

/-! ## Codes of circuits and obfuscators -/

/-- The indicator vector of length `W` of the index of a wire, where inputs are numbered first, then the two
constants, then the gates. -/
def Wire.code {n s : ℕ} (W : ℕ) (a : Wire (Fin n) s) : List (ZMod 2) :=
  List.ofFn fun i : Fin W =>
    if i.val = Sum.elim Fin.val (Sum.elim (n + ZMod.val ·) (n + 2 + Fin.val ·)) a then 1 else 0

/-- The code of a circuit lists, gate by gate, the truth table and the two argument wires. -/
def Circuit.code {n : ℕ} (W : ℕ) : {s : ℕ} → Circuit (Fin n) s → List (ZMod 2)
  | _, .nil => []
  | _, .gate C op a b => C.code W ++ [op 0 0, op 0 1, op 1 0, op 1 1] ++ a.code W ++ b.code W

/-- An efficient algorithm writes circuits whose last gates compute `f t` and whose number of inputs and gates
is at most `S t` for large `t`. -/
def WrittenCircuits (Eff : Efficiency) {a b : ℕ → ℕ} (f : Algorithm a b) (S : ℕ → ℕ) : Prop :=
  ∃ (g : LenExpr) (C : ∀ t, Circuit (Fin (a t)) (g.eval t + b t)),
    (∀ t x j, f t x j = (C t).gates x (natAdd _ j)) ∧ (∀ᶠ t in atTop, a t + g.eval t + b t ≤ S t) ∧
    let code t := (C t).code (a t + 2 + g.eval t + b t)
    Eff (a := 0) (b := fun t => (code t).length) fun t _ j => (code t)[j]

/-- Obfuscators for circuits that have `l t` inputs, `t` gates and `t` outputs. -/
structure Obfuscator (l : ℕ → ℕ) : Type where
  (coins len : ℕ → ℕ)
  obf : Algorithm ((fun t => 4 * (l t + t + t) ^ 2) + coins) len
  eval : Algorithm (len + l) fun t => t

/-- Obfuscation and evaluation are efficient, obfuscation has written circuits of size `S`, the function is preserved,
and obfuscations of descriptions with equal truth tables are indistinguishable at every polynomial size. -/
structure Obfuscator.Secure {l : ℕ → ℕ} (O : Obfuscator l) (Eff : Efficiency) (S : ℕ → ℕ) : Prop where
  efficient : Eff O.obf ∧ Eff O.eval
  small : WrittenCircuits Eff O.obf S
  correct : ∀ t (c : Description (l t) t t) ρ x, O.eval t (append (O.obf t (append c ρ)) x) = c.run x
  indist : AtEveryPolynomial fun t Z => ∀ c c' : Description (l t) t t, c.run = c'.run →
    Indistinguishable (fun ρ => O.obf t (append c ρ)) (fun ρ => O.obf t (append c' ρ)) Z

end Notions
