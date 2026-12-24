import Mathlib
import Foundations.Machines

/-! # Boolean circuits, threshold formulas, indistinguishability and pseudorandom functions -/

noncomputable section
namespace Notions

/-- Bit strings with index set `ι`. -/
abbrev Bits (ι : Type) : Type := ι → ZMod 2

/-- In a circuit with inputs `ι` and `s` gates, a wire is an input, a constant or a gate. -/
abbrev Wire (ι : Type) (s : ℕ) : Type := ι ⊕ ZMod 2 ⊕ Fin s

/-- Boolean circuits made of `s` gates of fan-in two. Each argument of a gate is an input, a constant or an
earlier gate. -/
inductive Circuit (ι : Type) : ℕ → Type
  | nil : Circuit ι 0
  | gate {s : ℕ} (C : Circuit ι s) (op : ZMod 2 → ZMod 2 → ZMod 2) (a b : Wire ι s) : Circuit ι (s + 1)

/-- The bit on a wire, given the input values and the gate values. -/
def Wire.val {ι : Type} {s : ℕ} (x : Bits ι) (g : Bits (Fin s)) : Wire ι s → ZMod 2 := Sum.elim x (Sum.elim id g)

/-- The bits computed by all gates when the input is `x`. -/
def Circuit.gates {ι : Type} : {s : ℕ} → Circuit ι s → Bits ι → Bits (Fin s)
  | _, .nil, _ => nofun
  | _, .gate C op a b, x => Fin.snoc (C.gates x) (op (a.val x (C.gates x)) (b.val x (C.gates x)))

/-- Some circuit with no more than `S` gates computes `f`. -/
def HasCircuit {ι κ : Type} (f : Bits ι → Bits κ) (S : ℕ) : Prop :=
  ∃ s ≤ S, ∃ (C : Circuit ι s) (out : κ → Wire ι s), ∀ x k, f x k = (out k).val x (C.gates x)

/-- Threshold formulas of depth `d` whose gates have fan-in `m`. Each leaf is the sum of a constant and
either an input or 0. -/
inductive Threshold (ι : Type) (m : ℕ) : ℕ → Type
  | leaf (i : Option ι) (c : ZMod 2) : Threshold ι m 0
  | gate {d : ℕ} (θ : Fin (m + 2)) (g : Fin m → Threshold ι m d) : Threshold ι m (d + 1)

/-- The value of a threshold formula: a gate gives 1 exactly when `θ` or more of its arguments equal 1. -/
def Threshold.val {ι : Type} {m : ℕ} (x : Bits ι) : {d : ℕ} → Threshold ι m d → ZMod 2
  | _, .leaf i c => i.elim 0 x + c
  | _, .gate θ g => if θ.val ≤ (Finset.univ.filter fun j => (g j).val x = 1).card then 1 else 0

open Classical in
/-- The probability that `E` holds for a uniformly chosen element of `Ω`. -/
noncomputable def prob {Ω : Type} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) : ℚ := Crypto.Pr (Crypto.uniform Ω) E

/-- For uniform `ω` and `ω'`, every circuit with at most `S` gates has advantage at most `1 / S` in
distinguishing `X ω` from `Y ω'`. -/
def Indistinguishable {Ω Ω' κ : Type} [Fintype Ω] [Nonempty Ω] [Fintype Ω'] [Nonempty Ω']
    (X : Ω → Bits κ) (Y : Ω' → Bits κ) (S : ℕ) : Prop :=
  ∀ A : Bits κ → Bits Unit, HasCircuit A S → |prob (fun ω => A (X ω) = 1) - prob fun ω => A (Y ω) = 1| ≤ 1 / S

/-- Function families that map a key of `n` bits and an argument of `n` bits to a single bit. -/
abbrev Family : Type := (n : ℕ) → Bits (Fin (n + n)) → ZMod 2

/-- Exponential security of a PRF: for some `q > 0` and all large `n`, the truth table under a uniform key is
indistinguishable from uniform at size `2 ^ (n / q)`. -/
def ExponentiallySecure (F : Family) : Prop :=
  ∃ q > 0, ∀ᶠ n in Filter.atTop,
    Indistinguishable (fun k : Bits (Fin n) => fun x : Bits (Fin n) => F n (Fin.append k x)) id (2 ^ (n / q))

end Notions
