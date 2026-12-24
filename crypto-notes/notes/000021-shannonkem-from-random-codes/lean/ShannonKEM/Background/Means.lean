import ShannonKEM.GeneralForm.OracleCircuits
/-!
# The rules for rational means and indicators

A mean is linear and monotone, two means commute, and a bijection does not change it.
-/
noncomputable section
namespace ShannonKEM
open Classical
variable {α β ι : Type}

/-- The elements of a finite type, in the order in which a circuit goes through them. -/
def elements (α : Type) [Fintype α] : List α := Finset.univ.toList

theorem enum_spec [Fintype α] : (elements α).Nodup ∧ ∀ a, a ∈ elements α :=
  ⟨Finset.nodup_toList _, by simp [elements]⟩
theorem length_elements [Fintype α] : (elements α).length = Nat.card α := by simp [elements]

/-! ## Numbers of elements, as rational numbers -/

theorem sum_const_eq_mul_card [Fintype α] (c : ℚ) : ∑ _ : α, c = c * Nat.card α := by
  simp [mul_comm]
theorem cast_card_eq_sum [Fintype α] : (Nat.card α : ℚ) = ∑ _ : α, 1 := by simp
theorem cast_card_pos [Finite α] [Nonempty α] : 0 < (Nat.card α : ℚ) := mod_cast Nat.card_pos
theorem card_inv_nonneg : 0 ≤ (Nat.card α : ℚ)⁻¹ := by positivity
theorem cast_card_le [Finite β] (e : α → β) (he : ∀ a a', e a = e a' → a = a') :
    (Nat.card α : ℚ) ≤ Nat.card β := mod_cast Nat.card_le_card_of_injective e he
theorem cast_card_prod : (Nat.card (α × β) : ℚ) = Nat.card β * Nat.card α := by simp [mul_comm]
theorem cast_card_fun [Finite α] : (Nat.card (α → β) : ℚ) = (Nat.card β : ℚ) ^ Nat.card α :=
  mod_cast Nat.card_fun

/-! ## Indicators -/

theorem ind_pos {p : Prop} (h : p) : ind p = 1 := ite_eq_left h
theorem ind_neg {p : Prop} (h : ¬ p) : ind p = 0 := ite_eq_right h
theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> norm_num
theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> norm_num
theorem ind_01 (p : Prop) : 0 ≤ ind p ∧ ind p ≤ 1 := ⟨ind_nonneg p, ind_le_one p⟩
theorem ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by rw [propext h]
theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]
theorem ind_not (p : Prop) : ind (¬ p) = 1 - ind p := by by_cases hp : p <;> simp [ind, hp]
theorem ind_le {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all [ind]
theorem ind_or {p a b : Prop} (h : p → a ∨ b) : ind p ≤ ind a + ind b := by
  by_cases hp : p <;> by_cases ha : a <;> by_cases hb : b <;> simp_all [ind]

/-! ## Means -/

theorem avg_def [Fintype α] (f : α → ℚ) : avg f = (∑ a, f a) * (Nat.card α : ℚ)⁻¹ := by
  rw [avg, finsum_eq_sum_of_fintype, div_eq_mul_inv]
open scoped BigOperators in
theorem avg_eq_expect [Fintype α] (f : α → ℚ) : avg f = 𝔼 a, f a := by
  rw [avg, finsum_eq_sum_of_fintype, Fintype.expect_eq_sum_div_card, Nat.card_eq_fintype_card]
open scoped BigOperators in
/-- On an infinite type, every mean is 0. So the following rules need no hypothesis. -/
theorem exists_avg_eq_expect (α : Type) : ∃ s : Finset α, ∀ f, avg f = 𝔼 a ∈ s, f a := by
  rcases fintypeOrInfinite α with _ | _
  · exact ⟨.univ, avg_eq_expect⟩
  · exact ⟨∅, by simp [avg]⟩

theorem avg_congr {f g : α → ℚ} (h : ∀ a, f a = g a) : avg f = avg g := by rw [funext h]
theorem avg_add (f g : α → ℚ) : avg (fun a => f a + g a) = avg f + avg g := by
  obtain ⟨s, h⟩ := exists_avg_eq_expect α
  simp only [h, Finset.expect_add_distrib]
theorem avg_sub (f g : α → ℚ) : avg (fun a => f a - g a) = avg f - avg g := by
  obtain ⟨s, h⟩ := exists_avg_eq_expect α
  simp only [h, Finset.expect_sub_distrib]
theorem avg_mul (c : ℚ) (f : α → ℚ) : avg (fun a => c * f a) = c * avg f := by
  obtain ⟨s, h⟩ := exists_avg_eq_expect α
  simp only [h, Finset.mul_expect]
theorem avg_mul' (c : ℚ) (f : α → ℚ) : avg (fun a => f a * c) = avg f * c := by
  simp only [mul_comm _ c, avg_mul]
theorem avg_le {f g : α → ℚ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g := by
  obtain ⟨s, e⟩ := exists_avg_eq_expect α
  simpa only [e] using Finset.expect_le_expect fun a _ => h a
theorem avg_nonneg {f : α → ℚ} (h : ∀ a, 0 ≤ f a) : 0 ≤ avg f :=
  div_nonneg (finsum_nonneg h) (Nat.cast_nonneg _)
theorem avg_sum {t : Finset β} (f : α → β → ℚ) :
    (avg fun a => ∑ b ∈ t, f a b) = ∑ b ∈ t, avg fun a => f a b := by
  obtain ⟨s, h⟩ := exists_avg_eq_expect α
  simp only [h, Finset.expect_sum_comm]
theorem avg_comm (f : α → β → ℚ) :
    (avg fun a => avg fun b => f a b) = avg fun b => avg fun a => f a b := by
  obtain ⟨s, hs⟩ := exists_avg_eq_expect α
  obtain ⟨t, ht⟩ := exists_avg_eq_expect β
  simpa only [hs, ht] using Finset.expect_comm s t f
theorem avg_const [Finite α] [Nonempty α] (c : ℚ) : (avg fun _ : α => c) = c := by
  have := Fintype.ofFinite α
  rw [avg_eq_expect, Fintype.expect_const]
theorem avg_le_const [Finite α] [Nonempty α] {f : α → ℚ} {c : ℚ} (h : ∀ a, f a ≤ c) : avg f ≤ c :=
  (avg_le h).trans_eq (avg_const c)
theorem const_le_avg [Finite α] [Nonempty α] {f : α → ℚ} {c : ℚ} (h : ∀ a, c ≤ f a) : c ≤ avg f :=
  (avg_const c).symm.trans_le (avg_le h)
theorem avg_01 [Finite α] [Nonempty α] {f : α → ℚ} (h : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    0 ≤ avg f ∧ avg f ≤ 1 :=
  ⟨const_le_avg fun a => (h a).1, avg_le_const fun a => (h a).2⟩
theorem avg_bij (e : α → β) (he : ∀ a a', e a = e a' → a = a') (hs : ∀ b, ∃ a, e a = b) (f : β → ℚ) :
    (avg fun a => f (e a)) = avg f := by
  rw [avg, avg, finsum_comp e ⟨he, hs⟩, Nat.card_eq_of_bijective e ⟨he, hs⟩]
theorem avg_inv (e : α → β) (e' : β → α) (h : ∀ a, e' (e a) = a) (h' : ∀ b, e (e' b) = b) (f : β → ℚ) :
    (avg fun a => f (e a)) = avg f :=
  avg_bij e (Function.LeftInverse.injective h) (fun b => ⟨e' b, h' b⟩) f
theorem avg_prod [Finite α] [Finite β] (f : α × β → ℚ) : avg f = avg fun a => avg fun b => f (a, b) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  simp only [avg_eq_expect, ← Finset.univ_product_univ, Finset.expect_product]
theorem avg_eq (a : α) : (avg fun b => ind (b = a)) = (Nat.card α : ℚ)⁻¹ := by
  rw [avg, finsum_eq_single _ a fun b ne => ind_neg ne, ind_pos rfl, one_div]
/-- Suppose that each `τ y` is a bijection of `α`, and that for each `a` the value `f (τ y a)` runs
through all of `β` as `y` varies. Then `f` maps the uniform distribution on `α` to the uniform
distribution on `β`. -/
theorem avg_push [Finite α] [Finite β] [Nonempty α] [Nonempty β] (f : α → β) (τ : β → α → α)
    (h1 : ∀ y a a', τ y a = τ y a' → a = a') (h2 : ∀ a y y', f (τ y a) = f (τ y' a) → y = y')
    (φ : β → ℚ) : (avg fun a => φ (f a)) = avg φ := by
  have e1 (y) : (avg fun a => φ (f (τ y a))) = avg fun a => φ (f a) :=
    avg_bij (τ y) (h1 y) (Finite.surjective_of_injective (h1 y)) fun a => φ (f a)
  have e2 (a) : (avg fun y => φ (f (τ y a))) = avg φ :=
    avg_bij (fun y => f (τ y a)) (h2 a) (Finite.surjective_of_injective (h2 a)) φ
  rw [← avg_const (α := β) (avg fun a => φ (f a)), ← avg_congr e1, avg_comm, avg_congr e2, avg_const]
/-- A function on the disjoint union `α ⊕ β` is a pair of functions, one on `α` and one on `β`, so
a mean over such functions can be taken over the two parts in turn. -/
theorem avg_elim {γ : Type} [Finite α] [Finite β] [Finite γ] (φ : (α ⊕ β → γ) → ℚ) :
    avg φ = avg fun f : α → γ => avg fun g : β → γ => φ (Sum.elim f g) :=
  let e := (Equiv.sumArrowEquivProdArrow α β γ).symm
  (avg_bij e e.injective e.surjective φ).symm.trans (avg_prod _)

end ShannonKEM
