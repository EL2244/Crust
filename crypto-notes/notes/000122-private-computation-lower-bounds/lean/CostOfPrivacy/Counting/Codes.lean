import Shared.Probability.Basic
import Shared.LinearAlgebra.Logb

/-!
# The length of a description

We never write a description out as a bit string. All that counting needs is that the lengths satisfy Kraft's
inequality, and this is preserved by the usual ways of putting descriptions together.
-/

namespace CostOfPrivacy

open Finset

variable {α β : Type*} {len len' : α → ℝ}

/-- The numbers `len a` satisfy Kraft's inequality, as the lengths of the words of a prefix-free code do. -/
def IsCode (len : α → ℝ) : Prop := ∀ s : Finset α, ∑ a ∈ s, (2 : ℝ) ^ (-len a) ≤ 1

/-- One of `2ᵇ` things is written with `b` bits. -/
theorem isCode_const [Finite α] {b : ℝ} (h : (Nat.card α : ℝ) ≤ 2 ^ b) : IsCode fun _ : α => b := by
  intro s
  have := Fintype.ofFinite α
  have : (#s : ℝ) ≤ Nat.card α := by rw [Nat.card_eq_fintype_card]; exact_mod_cast card_le_univ s
  rw [sum_const, nsmul_eq_mul, Real.rpow_neg zero_le_two, ← div_eq_mul_inv, div_le_one (by positivity)]
  linarith

theorem isCode_bits [Finite α] {b : ℕ} (h : Nat.card α ≤ 2 ^ b) : IsCode fun _ : α => (b : ℝ) :=
  isCode_const (by rw [Real.rpow_natCast]; exact_mod_cast h)

namespace IsCode

theorem mono (h : IsCode len) (le : ∀ a, len a ≤ len' a) : IsCode len' := fun s =>
  (sum_le_sum fun a _ => Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (le a))).trans (h s)

theorem comp (h : IsCode len) {g : β → α} (inj : Function.Injective g) : IsCode fun b => len (g b) := fun s => by
  simpa using h (s.map ⟨g, inj⟩)

/-- A pair is written as one part after the other. -/
theorem prod {len₂ : β → ℝ} (h : IsCode len) (h₂ : IsCode len₂) : IsCode fun p : α × β => len p.1 + len₂ p.2 := by
  classical
  intro s
  calc _ ≤ ∑ p ∈ s.image Prod.fst ×ˢ s.image Prod.snd, (2 : ℝ) ^ (-(len p.1 + len₂ p.2)) :=
        sum_le_sum_of_subset_of_nonneg subset_product fun _ _ _ => by positivity
    _ = (∑ a ∈ s.image Prod.fst, (2 : ℝ) ^ (-len a)) * ∑ b ∈ s.image Prod.snd, (2 : ℝ) ^ (-len₂ b) := by
        simp only [sum_product, sum_mul_sum, neg_add, Real.rpow_add two_pos]
    _ ≤ 1 := mul_le_one₀ (h _) (by positivity) (h₂ _)

/-- So is a tuple. -/
theorem tuple (h : IsCode len) (k : ℕ) : IsCode fun a : Fin k → α => ∑ j, len (a j) := by
  induction k with
  | zero => simpa using isCode_bits (α := Fin 0 → α) (b := 0) (by simp)
  | succ k ih =>
    exact ((h.prod ih).comp (Fin.consEquiv fun _ => α).symm.injective).mono
      fun a => (Fin.sum_univ_succ fun j => len (a j)).ge

/-- In a list, one bit before each item and one at the end say whether more follows. -/
theorem list (h : IsCode len) : IsCode fun l : List α => 1 + (l.map (len · + 1)).sum := by
  classical
  let weight (l : List α) : ℝ := 2 ^ (-(1 + (l.map (len · + 1)).sum))
  have nonneg (l) : 0 ≤ weight l := Real.rpow_nonneg zero_le_two _
  have nil : weight [] = 2⁻¹ := by simp [weight, Real.rpow_neg_one]
  have cons (a l) : weight (a :: l) = 2⁻¹ * (2 ^ (-len a) * weight l) := by
    simp only [weight, ← Real.rpow_neg_one, ← Real.rpow_add two_pos, List.map_cons, List.sum_cons]
    congr 1; ring
  suffices ∀ m (s : Finset (List α)), (∀ l ∈ s, l.length < m) → ∑ l ∈ s, weight l ≤ 1 from
    fun s => this (s.sup List.length + 1) s fun l hl => Nat.lt_succ_of_le (le_sup hl)
  intro m
  induction m with
  | zero => exact fun s short => (sum_eq_zero fun l hl => absurd (short l hl) (by omega)).trans_le zero_le_one
  | succ m ih =>
    intro s short
    let heads := s.biUnion List.toFinset
    let tails := (s.image List.tail).filter (·.length < m)
    have sub : s ⊆ insert [] ((heads ×ˢ tails).image fun p => p.1 :: p.2) := by
      rintro (_ | ⟨a, l⟩) hl
      · simp
      · exact mem_insert_of_mem (mem_image.2 ⟨(a, l), mem_product.2 ⟨mem_biUnion.2 ⟨_, hl, by simp⟩,
          mem_filter.2 ⟨mem_image.2 ⟨_, hl, rfl⟩, by simpa using short _ hl⟩⟩, rfl⟩)
    have rest := mul_le_one₀ (h heads) (sum_nonneg fun l _ => nonneg l) (ih tails fun l hl => (mem_filter.1 hl).2)
    refine (sum_le_sum_of_subset_of_nonneg sub fun l _ _ => nonneg l).trans ?_
    rw [sum_insert (by simp), sum_image fun p _ q _ e => Prod.ext_iff.2 (List.cons.inj e), sum_product]
    simp only [nil, cons, ← mul_sum, ← sum_mul]
    linarith

/-- A set is written as a list. -/
theorem finset (h : IsCode len) : IsCode fun s : Finset α => 1 + ∑ a ∈ s, (len a + 1) :=
  (h.list.comp (g := Finset.toList) fun s t e => by ext a; rw [← mem_toList, e, mem_toList]).mono
    fun s => by rw [sum_map_toList]

theorem finset_const {b : ℝ} (h : IsCode fun _ : α => b) : IsCode fun s : Finset α => 1 + #s * (b + 1) :=
  h.finset.mono fun s => by rw [sum_const, nsmul_eq_mul]

/-- The union bound over all descriptions. -/
theorem pr_exists_le {Ω : Type*} (h : IsCode len) (μ : Law Ω) {E : α → Ω → Prop} {p : ℝ} (hp : 0 ≤ p)
    (rare : ∀ a, μ.pr (E a) ≤ 2 ^ (-len a) * p) : μ.pr (fun ω => ∃ a, E a ω) ≤ p := by
  classical
  let s : Finset α := μ.support.biUnion fun ω => if h : ∃ a, E a ω then {h.choose} else ∅
  calc _ ≤ μ.pr fun ω => ∃ a ∈ s, E a ω :=
        μ.pr_mono_support fun ω hω h => ⟨h.choose, mem_biUnion.2 ⟨ω, hω, by simp [h]⟩, h.choose_spec⟩
    _ ≤ ∑ a ∈ s, 2 ^ (-len a) * p := (μ.pr_exists_mem_le s E).trans (sum_le_sum fun a _ => rare a)
    _ ≤ p := by rw [← sum_mul]; exact mul_le_of_le_one_left hp (h s)

end IsCode

end CostOfPrivacy
