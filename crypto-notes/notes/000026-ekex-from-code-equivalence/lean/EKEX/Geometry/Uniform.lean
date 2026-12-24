import EKEX.Basic
import Shared.Probability.Basic

/-! # Uniform choices among the elements with a property -/

noncomputable section
namespace EKEX.Geometry
open Finset
variable {α β : Type} {P Q E : α → Prop} {R : β → Prop} {a : α}

/-- The number of elements with a property. -/
def num (P : α → Prop) : ℝ := Nat.card {a // P a}

theorem num_nonneg (P : α → Prop) : 0 ≤ num P := Nat.cast_nonneg _

theorem num_congr (e : ∀ a, P a ↔ Q a) : num P = num Q := congrArg num (funext fun a => propext (e a))

theorem num_false (m : ∀ a, ¬P a) : num P = 0 := by simp [num, m]

theorem num_equiv (e : β ≃ α) (P : α → Prop) : (num fun b => P (e b)) = num P :=
  congrArg Nat.cast (Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl))

theorem num_le_of_inj [Finite β] (f : α → β) (m : ∀ a, P a → R (f a))
    (i : ∀ a b, P a → P b → f a = f b → a = b) : num P ≤ num R :=
  Nat.cast_le.2 (Nat.card_le_card_of_injective (fun a : {a // P a} => (⟨f a.1, m _ a.2⟩ : {b // R b}))
    fun a b e => Subtype.ext (i _ _ a.2 b.2 (congrArg Subtype.val e)))

theorem num_eq_sum [Fintype α] (P : α → Prop) [DecidablePred P] : num P = ∑ a, if P a then 1 else 0 := by
  rw [num, Nat.card_eq_fintype_card, Fintype.card_subtype]; simp

theorem num_mul [Fintype α] (P : α → Prop) [DecidablePred P] (c : ℝ) : num P * c = ∑ a, if P a then c else 0 := by
  rw [num_eq_sum, sum_mul]; exact sum_congr rfl fun a _ => by split <;> simp

theorem sum_ite_num [Fintype α] (s : Finset α) (P : α → Prop) [DecidablePred P] (c : ℝ) :
    (∑ a ∈ s, if P a then c else 0) = c * num fun a => a ∈ s ∧ P a := by
  classical
  simp only [mul_comm c, num_mul, ite_and, sum_ite_mem, univ_inter]

variable [Finite α]

theorem num_mono (m : ∀ a, P a → Q a) : num P ≤ num Q := num_le_of_inj id m fun _ _ _ _ e => e

theorem num_pos (h : ∃ a, P a) : 0 < num P :=
  have := nonempty_subtype.2 h
  Nat.cast_pos.2 Nat.card_pos

theorem num_split (P Q : α → Prop) : num P = (num fun a => P a ∧ Q a) + num fun a => P a ∧ ¬Q a := by
  classical
  have := Fintype.ofFinite α
  simp only [num_eq_sum, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => by by_cases p : P a <;> by_cases q : Q a <;> simp [p, q]

theorem num_le_add (m : ∀ a, P a → ¬Q a → E a) : num P ≤ num Q + num E :=
  (num_split P Q).trans_le (add_le_add (num_mono fun _ h => h.2) (num_mono fun a h => m a h.1 h.2))

variable [Inhabited α]

theorem uniformOn_eq_cond (h : ∃ a, P a) : uniformOn P = (unif α).cond P := ite_eq_left h

theorem uniformOn_of_not (h : ¬∃ a, P a) : uniformOn P = .pure default := ite_eq_right h

theorem uniformOn_congr (e : ∀ a, P a ↔ Q a) : uniformOn P = uniformOn Q :=
  congrArg uniformOn (funext fun a => propext (e a))

theorem mem_support_uniformOn (h : ∃ a, P a) : a ∈ (uniformOn P).support ↔ P a := by
  rw [uniformOn_eq_cond h, Law.mem_support_cond (pr_unif_pos h)]; exact and_iff_right (mem_support_unif a)

theorem pr_uniformOn (h : ∃ a, P a) (E : α → Prop) : (uniformOn P).pr E = (num fun a => P a ∧ E a) / num P := by
  have : (0 : ℝ) < Nat.card α := Nat.cast_pos.2 Nat.card_pos
  rw [uniformOn_eq_cond h, Law.pr_cond (pr_unif_pos h), pr_unif', pr_unif', div_div_div_cancel_right₀ this.ne']; rfl

theorem mass_uniformOn (h : P a) : (uniformOn P).mass a = 1 / num P := by
  rw [Law.mass, pr_uniformOn ⟨a, h⟩, num_congr (Q := (· = a)) fun b => and_iff_right_of_imp fun e => e ▸ h]
  simp [num]

theorem ex_uniformOn [Fintype α] [DecidablePred P] (h : ∃ a, P a) (φ : α → ℝ) :
    (uniformOn P).ex φ = (∑ a, if P a then φ a else 0) / num P := by
  rw [Law.ex_eq_sum_mass, sum_div]
  refine sum_congr rfl fun a _ => ?_
  split
  · next k => rw [mass_uniformOn k]; ring
  · next k => rw [Law.mass_eq_zero (mt (mem_support_uniformOn h).1 k)]; simp

/-- A law that lives on `P` and gives its elements equal weight is uniform. -/
theorem eq_uniformOn {μ : Law α} (on : ∀ a ∈ μ.support, P a) (flat : ∀ a b, P a → P b → μ.mass a = μ.mass b) :
    μ = uniformOn P := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨a, m⟩ := μ.support_nonempty
  have h : ∃ a, P a := ⟨a, on a m⟩
  have e (φ : α → ℝ) : μ.ex φ = μ.mass a * ∑ b, if P b then φ b else 0 := by
    rw [Law.ex_eq_sum_mass, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    split
    · next k => rw [flat a b (on a m) k]
    · next k => rw [Law.mass_eq_zero (mt (on b) k)]; simp
  have one := e fun _ => 1
  rw [Law.ex_const, ← num_eq_sum] at one
  refine Law.ext' fun φ => ?_
  rw [ex_uniformOn h, e, eq_div_iff (num_pos h).ne', mul_right_comm, ← one, one_mul]

theorem map_uniformOn [Finite β] [Inhabited β] (h : ∃ a, P a) {f : α → β} (maps : ∀ a, P a → R (f a))
    (inj : ∀ a b, P a → P b → f a = f b → a = b) (onto : ∀ b, R b → ∃ a, P a ∧ f a = b) :
    (uniformOn P).map f = uniformOn R := by
  have key (b) (r : R b) : ((uniformOn P).map f).mass b = 1 / num P := by
    obtain ⟨a, k, rfl⟩ := onto b r
    rw [Law.mass_map, ← mass_uniformOn k]
    exact Law.pr_congr_support _ fun c m => ⟨inj c a ((mem_support_uniformOn h).1 m) k, congrArg f⟩
  refine eq_uniformOn (fun b m => ?_) fun b c r s => by rw [key b r, key c s]
  obtain ⟨a, k, rfl⟩ := Law.mem_support_map.1 m
  exact maps a ((mem_support_uniformOn h).1 k)

theorem map_uniformOn_equiv [Finite β] [Inhabited β] (h : ∃ a, P a) (e : α ≃ β) (same : ∀ a, R (e a) ↔ P a) :
    (uniformOn P).map e = uniformOn R :=
  map_uniformOn h (fun a => (same a).2) (fun _ _ _ _ k => e.injective k)
    fun b r => ⟨e.symm b, (same _).1 (by simpa using r), by simp⟩

theorem ex_uniformOn_equiv [Finite β] [Inhabited β] (h : ∃ a, P a) (e : α ≃ β) (same : ∀ a, R (e a) ↔ P a)
    (φ : β → ℝ) : ((uniformOn P).ex fun a => φ (e a)) = (uniformOn R).ex φ := by
  rw [← map_uniformOn_equiv h e same, Law.ex_map]

theorem cond_uniformOn (h : ∃ a, P a ∧ E a) : (uniformOn P).cond E = uniformOn fun a => P a ∧ E a := by
  rw [uniformOn_eq_cond h, uniformOn_eq_cond (h.imp fun _ k => k.1), Law.cond_cond (pr_unif_pos h)]

end EKEX.Geometry
