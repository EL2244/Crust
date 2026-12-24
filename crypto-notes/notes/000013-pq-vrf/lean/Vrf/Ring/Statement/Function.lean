import Vrf.Math.Ideal.Statement
/-! # The function of a ring VRF and what is asked of it (proofs.md, section 2)

The function is evaluated at a label: the word "key", or an input. Hashing the label to a point is part of the
function here, so the games are indexed by labels where the page speaks of hashed points. The public oracles
on which the function and the ring's tree may rest (the hash of labels, an ideal permutation) form
a `World`.

A proof system evaluates the permutation's circuit, so Theorem 1 is used with a fixed permutation. The bounds for an ideal
one (Statement/Ascon.lean) are bounds on these games alone, and are not put into Theorem 1. -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal

/-- Marks the calls of the first family. -/
abbrev first {A B : Type} : A ⊕ B → Bool := Sum.isLeft
/-- Marks the calls of the second family. -/
abbrev second {A B : Type} : A ⊕ B → Bool := Sum.isRight
/-- A program on the first family of calls, as one on both. -/
def up {A B α : Type} {R : A → Type} {R' : B → Type} (p : Prog A R α) : Prog (A ⊕ B) (Two R R') α :=
  p.via fun z => call (R := Two R R') (.inl z)

/-- A keyed function: keys `K`, labels `A`, values `V`. -/
abbrev Fn (W : World) (K A V : Type) := K → A → Calc W V

variable {W : World} {K A V : Type}

/-! ## Committing -/
/-- A labeller sees the oracles' tables and the calls made so far, and names a key that fits the pair, or none. -/
structure Labeller (F : Fn W K A V) where
  label : W.Ω → List W.Z → A → V → Option K
  fits : ∀ ω log a v k, label ω log a v = some k → (F k a).val ω = v

/-- The labeller that fixed tables allow: some key that fits, whatever was called. -/
def anyLabeller (F : Fn W K A V) : Labeller F where
  label ω _ a v := if h : ∃ k, (F k a).val ω = v then some h.choose else none
  fits ω _ a v k h := by
    split at h
    · rename_i e; cases h; exact e.choose_spec
    · cases h

/-- The calls so far, and the first label of each pair that was presented. -/
abbrev Seen (W : World) (K A V : Type) := List W.Z × (A × V → Option (Option K))
/-- Presents a pair. It keeps its first label. -/
def Labeller.present {F : Fn W K A V} (L : Labeller F) (ω : W.Ω) (p : A × V) (s : Seen W K A V) : Seen W K A V :=
  if (s.2 p).isSome then s else (s.1, update s.2 p (some (L.label ω s.1 p.1 p.2)))

/-- An attacker on the committing property calls the oracles, presents pairs, and ends with a list of pairs and keys. -/
abbrev ComAdv (W : World) (K A V : Type) := Prog (W.Z ⊕ A × V) (Two W.R fun _ => Unit) (List ((A × V) × K))
def comHost {F : Fn W K A V} (L : Labeller F) (ω : W.Ω) :
    (c : W.Z ⊕ A × V) → Seen W K A V → Prog W.Z W.R (Two W.R (fun _ => Unit) c × Seen W K A V)
  | .inl z, s => (·, (z :: s.1, s.2)) <$> call z
  | .inr p, s => pure ((), L.present ω p s)
/-- ε_com: the attacker lists a key that fits a presented pair and is not its label. -/
def com {F : Fn W K A V} (L : Labeller F) (B : ComAdv W K A V) : ℝ := W.Pr fun ω => do
  let r ← B.serve (comHost L ω) ([], fun _ => none)
  pure (∃ c ∈ r.1, (F c.2 c.1.1).val ω = c.1.2 ∧ ∃ l, r.2.2 c.1 = some l ∧ l ≠ some c.2)

/-- Collisions in the key: the attacker names a label and two keys with one value there. -/
def coll (F : Fn W K A V) (B : Prog W.Z W.R (Option (A × K × K))) : ℝ := W.Pr fun ω => do
  let r ← B
  pure (∃ a k k', r = some (a, k, k') ∧ k ≠ k' ∧ (F k a).val ω = (F k' a).val ω)
/-- From a collision to the committing game: evaluate, present the pair and list both keys. -/
def collToCom (F : Fn W K A V) (B : Prog W.Z W.R (Option (A × K × K))) : ComAdv W K A V := show Prog _ _ _ from do
  match ← up B with
  | none => pure []
  | some (a, k, k') =>
    let v ← up (F k a).prog
    call (R := Two W.R fun _ => Unit) (.inr (a, v))
    pure [((a, v), k), ((a, v), k')]
/-- A collision beats every labeller. -/
def CollLeCom : Prop := ∀ (W : World) (K A V : Type) (F : Fn W K A V) (L : Labeller F) (B),
  coll F B ≤ com L (collToCom F B)

/-! ## Weak PRF under all honest keys -/
/-- A distinguisher calls the oracles and asks for the values of `U` members at labels of its choice. -/
abbrev PrfAdv (W : World) (U : ℕ) (A V : Type) := Prog (W.Z ⊕ Fin U × A) (Two W.R fun _ => V) Prop
/-- Runs a program with the members' values read from the table `f`. -/
def withValues {U : ℕ} {α : Type} (f : Fin U × A → V) (D : Prog (W.Z ⊕ Fin U × A) (Two W.R fun _ => V) α) :
    Prog W.Z W.R α :=
  D.via fun | .inl z => call z | .inr p => pure (f p)
variable [Fintype K] [Nonempty K] [Fintype A] [Fintype V] [Nonempty V] {U : ℕ}
def prfReal (F : Fn W K A V) (D : PrfAdv W U A V) : ℝ := W.Pr fun ω => do
  let k ← sample (unif (Fin U → K))
  withValues (fun p => (F (k p.1) p.2).val ω) D
def prfIdeal (D : PrfAdv W U A V) : ℝ := W.Pr fun _ => do
  let f ← sample (unif (Fin U × A → V))
  withValues f D
/-- ε_prf: the advantage in telling the members' values from independent uniform strings. -/
def prf (F : Fn W K A V) (D : PrfAdv W U A V) : ℝ := |prfReal F D - prfIdeal D|

end Vrf.Ring
