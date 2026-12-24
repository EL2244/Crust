import ThreeXors.Definitions
import Shared.Probability.Basic
import Shared.Cryptography.Definitions.Attackers

/-! # Lists of equally likely outcomes, as laws

Three XORs describes a random experiment by a list of its outcomes. Its bits, `Fin 2`, are by definition the same type as `F2`. -/

namespace Bridges
open Complexity Cryptography

variable {α β γ : Type} {l : List α} {k : List β} {μ : Law α} {ν : Law β}

theorem snoc_eq {s : ℕ} (g : Fin s → α) (v : α) : ThreeXors.snoc g v = Fin.snoc g v := by
  funext i
  induction i using Fin.lastCases <;> simp [ThreeXors.snoc]

theorem append_eq {a b : ℕ} (x : Fin a → Fin 2) (y : Fin b → Fin 2) : ThreeXors.append x y = Fin.append x y := by
  funext i
  induction i using Fin.addCases <;> simp [ThreeXors.append]

/-- A uniformly chosen entry of the list `l` has the law `μ`. -/
def Describes (l : List α) (μ : Law α) : Prop := ∃ c : ℝ, c ≠ 0 ∧ ∀ φ : α → ℝ, (l.map φ).sum = c * μ.ex φ

theorem Describes.prob_eq (h : Describes l μ) (E : α → Prop) : (ThreeXors.prob l E : ℝ) = μ.pr E := by
  classical
  obtain ⟨c, hc, h⟩ := h
  have count (p : α → Bool) : ((l.filter p).length : ℝ) = (l.map fun a => if p a then (1 : ℝ) else 0).sum := by
    clear h
    induction l with
    | nil => simp
    | cons a l ih => cases ha : p a <;> simp [ha, ih, add_comm]
  have total : (l.length : ℝ) = c := by simpa using (count fun _ => true).trans (h _)
  rw [ThreeXors.prob, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, count, h, total, mul_div_cancel_left₀ _ hc,
    Law.pr_eq]
  simp

theorem Describes.map (h : Describes l μ) (f : α → β) : Describes (l.map f) (μ.map f) :=
  h.imp fun _ h => ⟨h.1, fun φ => by rw [List.map_map]; exact h.2 _⟩

theorem Describes.flatMap (h : Describes l μ) (h' : Describes k ν) (f : α → β → γ) :
    Describes (l.flatMap fun a => k.map (f a)) (μ.bind fun a => ν.map (f a)) := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨d, hd, h'⟩ := h'
  refine ⟨c * d, mul_ne_zero hc hd, fun φ => ?_⟩
  have sum : ((l.flatMap fun a => k.map (f a)).map φ).sum = (l.map fun a => d * ν.ex fun b => φ (f a b)).sum := by
    clear h
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_map, h']
      rfl
  rw [sum, h, Law.ex_const_mul, mul_assoc]
  rfl

theorem Describes.pairs (h : Describes l μ) (h' : Describes k ν) : Describes (ThreeXors.pairs l k) (μ.prod ν) :=
  h.flatMap h' Prod.mk

theorem Describes.tuples (h : Describes l μ) (n : ℕ) : Describes (ThreeXors.tuples l n) (μ.iid (Fin n)) := by
  induction n with
  | zero =>
    rw [Law.iid, Law.pi_of_isEmpty _ Fin.elim0]
    refine ⟨1, one_ne_zero, fun φ => ?_⟩
    simpa [ThreeXors.tuples] using congrArg φ (Subsingleton.elim _ _)
  | succ n ih =>
    have e : @ThreeXors.snoc α n = fun g v => Fin.snoc (α := fun _ => α) g v := funext₂ snoc_eq
    rw [Law.iid, Law.pi_finSnoc, ThreeXors.tuples, e]
    exact ih.flatMap h _

theorem describes_finRange (n : ℕ) [NeZero n] : Describes (List.finRange n) (unif (Fin n)) :=
  ⟨n, Nat.cast_ne_zero.2 (NeZero.ne n), fun φ => by
    rw [← Fin.sum_univ_def, sum_eq_card_mul_ex_unif, Fintype.card_fin]⟩

section Uniform
variable [Finite α] [Nonempty α] [Finite β] [Nonempty β]

theorem Describes.pairs_unif (h : Describes l (unif α)) (h' : Describes k (unif β)) :
    Describes (ThreeXors.pairs l k) (unif (α × β)) := unif_prod_unif (Ξ := α) (Ω := β) ▸ h.pairs h'

theorem Describes.tuples_unif (h : Describes l (unif α)) (n : ℕ) : Describes (ThreeXors.tuples l n) (unif (Fin n → α)) :=
  unif_fun (Fin n) α ▸ h.tuples n

end Uniform

theorem describes_bits (n : ℕ) : Describes (α := Str n) (ThreeXors.bits n) (unif (Str n)) :=
  (describes_finRange 2).tuples_unif n

theorem Describes.prob_le_iff (h : Describes l μ) (E : α → Prop) (p : ℚ) : ThreeXors.prob l E ≤ p ↔ μ.pr E ≤ p := by
  rw [← h.prob_eq, Rat.cast_le]

theorem close_iff (p q : ℚ) (S : ℕ) : ThreeXors.Close p q S ↔ |(p : ℝ) - q| ≤ 1 / S := by
  rw [abs_sub_le_iff, ThreeXors.Close, ← Rat.cast_le (K := ℝ), ← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

end Bridges
