import Mathlib
import Foundations.Circuit.Threshold
import Foundations.Prob.Family
import Foundations.PolyTime.Bits.Affine

/-! Defines threshold gates on lists of literals over F2 and layered threshold circuits written in polynomial
time, with lemmas on renaming wires and padding a gate with a literal of value 0. -/

noncomputable section

namespace Pke.Unif

universe u v

variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree} {X Y Z ι : α → Type} [∀ a, Bits (X a)]
  [∀ a, Coded (Idx (X a))] [∀ a, Bits (Y a)] [∀ a, Coded (Idx (Y a))] [∀ a, Bits (Z a)] [∀ a, Coded (Idx (Z a))]
  [∀ a, Coded (ι a)]
variable {d d' : ℕ} {s s' : α → ℕ}

/-- The bit saying that, under the wire values `v`, at least `θ` literals of the list equal 1; a literal is a
wire with a negation bit. -/
def listThreshold {W : Type} (θ : ℕ) (l : List (W × F2)) (v : W → F2) : F2 :=
  if θ ≤ l.countP fun c => v c.1 + c.2 = 1 then 1 else 0

/-- The value of a gate after its wires are renamed. -/
theorem listThreshold_map {W W' : Type} (θ : ℕ) (l : List (W × F2)) (τ : W → W') (v : W' → F2) :
    listThreshold θ (l.map fun c => (τ c.1, c.2)) v = listThreshold θ l fun w => v (τ w) := by
  simp only [listThreshold, List.countP_map, Function.comp_def]

/-- Threshold circuits written in polynomial time: the gates `G a` form `d` layers of at most `s a` gates, and
each gate has a list of at most `s a` literals. -/
def UThr (e : α → Tree) (f : ∀ a, X a → Y a) (d : ℕ) (s : α → ℕ) : Prop :=
  ∃ (G : α → Type) (_ : ∀ a, Coded (G a)) (_ : ∀ a, Fintype (G a)) (lay : ∀ a, G a → Fin d)
    (ins : ∀ a, G a → List (((Idx (X a) ⊕ F2) ⊕ G a) × F2)) (θ : ∀ a, G a → ℕ)
    (out : ∀ a, Idx (Y a) → (Idx (X a) ⊕ F2) ⊕ G a) (val : ∀ a, G a → X a → F2),
    (Listed e fun a => Idx (X a)) ∧ PTime e lay ∧ PTime e ins ∧ PTime e θ ∧
    (PTime (ext e fun a => Idx (Y a)) fun p => out p.1 p.2) ∧ ∀ a,
      (∀ l, (Finset.univ.filter fun g => lay a g = l).card ≤ s a) ∧ (∀ g, (ins a g).length ≤ s a) ∧
      (∀ g, ∀ c ∈ ins a g, ∀ g', c.1 = .inr g' → lay a g' < lay a g) ∧
      (∀ g x, val a g x = listThreshold (θ a g) (ins a g) (Sum.elim (wire · x) (val a · x))) ∧
      ∀ x j, bit j (f a x) = (out a j).elim (wire · x) (val a · x)

variable {f : ∀ a, X a → Y a}

/-! ## Single gates -/

/-- A list of at most `n` literals is padded with a literal whose value is 0. -/
theorem listThreshold_eq_threshold {W : Type} (θ : ℕ) {l : List (W × F2)} {v : W → F2} {n : ℕ} {z : W × F2}
    (hl : l.length ≤ n) (hz : v z.1 + z.2 ≠ 1) :
    listThreshold θ l v = threshold (fun j : Fin n => (l.getD j z).2) θ fun j => v (l.getD j z).1 := by
  rw [listThreshold, threshold]
  congr 2
  induction l generalizing n with
  | nil => simp [hz]
  | cons c l ih =>
    obtain _ | n := n
    · simp at hl
    · simp [Fin.card_filter_univ_succ', List.countP_cons, ih (Nat.le_of_succ_le_succ hl), Nat.add_comm]
      all_goals rfl

section Gates
variable [∀ a, Fintype (ι a)] (hι : Listed e ι)
include hι

@[ptime] theorem PTime.threshold {neg y : ∀ a, ι a → F2} {θ : α → ℕ} (hneg : PTime e neg) (hθ : PTime e θ)
    (hy : PTime e y) : PTime e fun a => threshold (neg a) (θ a) (y a) := by
  unfold Pke.threshold
  ptime

end Gates

end Pke.Unif
