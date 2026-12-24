import Shared.Complexity.Definitions.Bits

/-! The two-element field. -/

noncomputable section

namespace Complexity

theorem F2.eq_zero_or_one (c : F2) : c = 0 ∨ c = 1 := by decide +revert
theorem F2.eq_one_of_ne_zero {c : F2} (h : c ≠ 0) : c = 1 := (F2.eq_zero_or_one c).resolve_left h
theorem F2.ne_one_iff {c : F2} : c ≠ 1 ↔ c = 0 := by decide +revert
theorem F2.add_eq_one_iff {a b : F2} : a + b = 1 ↔ a ≠ b := by decide +revert
theorem F2.add_one_eq_of_ne {a b : F2} (h : a ≠ b) : b + 1 = a := by decide +revert
theorem F2.mul_self (a : F2) : a * a = a := by decide +revert
theorem F2.mul_eq_one_iff {a b : F2} : a * b = 1 ↔ a = 1 ∧ b = 1 := mul_eq_one
theorem F2.eq_ite (a : F2) : a = if a = 1 then 1 else 0 := by decide +revert

theorem F2.add_one_eq_one_iff {a : F2} : a + 1 = 1 ↔ ¬a = 1 := by decide +revert

/-- Choosing between two values according to a bit. -/
theorem F2.ite_one (c a b : F2) : (if c = 1 then a else b) = c * a + (c + 1) * b := by decide +revert

/-- The indicator that two bits are equal. -/
theorem F2.ite_eq (a b : F2) [Decidable (a = b)] : (if a = b then 1 else 0 : F2) = a + b + 1 := by
  have key : ∀ a b : F2, (if a = b then 1 else 0 : F2) = a + b + 1 := by decide
  convert key a b

/-- Any function from bits to bits is affine. -/
theorem F2.apply_eq (g : F2 → F2) (c : F2) : g c = g 0 + (g 0 + g 1) * c := by decide +revert

theorem F2.cast_val {R : Type} [AddMonoidWithOne R] (b : F2) : (b.val : R) = if b = 1 then 1 else 0 := by
  rcases F2.eq_zero_or_one b with rfl | rfl <;> simp [ZMod.val_one]

/-- The product of a family of bits indicates whether all of them equal 1. -/
theorem F2.prod_eq_ite {ι : Type} (s : Finset ι) (f : ι → F2) {c : Prop} [Decidable c] (h : c ↔ ∀ i ∈ s, f i = 1) :
    (if c then 1 else 0) = ∏ i ∈ s, f i := by
  split_ifs with hc
  · exact (Finset.prod_eq_one (h.1 hc)).symm
  · obtain ⟨i, hi, hne⟩ : ∃ i ∈ s, f i ≠ 1 := by simpa [h] using hc
    exact (Finset.prod_eq_zero hi ((F2.eq_zero_or_one _).resolve_right hne)).symm

theorem F2.prod_union {ι : Type} [DecidableEq ι] (s t : Finset ι) (f : ι → F2) :
    ∏ i ∈ s ∪ t, f i = (∏ i ∈ s, f i) * ∏ i ∈ t, f i := by
  classical
  simp only [← F2.prod_eq_ite _ f .rfl, Finset.forall_mem_union, ite_zero_mul_ite_zero, one_mul]

/-- The indicator function of one point of the cube, as a product. -/
theorem F2.prod_add_add_one {ι : Type} [Fintype ι] (x v : ι → F2) [Decidable (x = v)] :
    ∏ i, (x i + v i + 1) = if x = v then 1 else 0 :=
  (F2.prod_eq_ite _ _ (by simp [← F2.ite_eq, funext_iff])).symm

/-- A product is unchanged when its factors are placed along an embedding and the remaining places hold 1. -/
theorem F2.prod_pad {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (u : ι ↪ κ) (y : ι → F2) :
    ∏ k, (∑ i, (if u i = k then 1 else 0) * (y i + 1) + 1) = ∏ i, y i := by
  classical
  refine (Finset.prod_of_injOn u u.injective.injOn (by simp) (fun k _ hk => ?_) fun i _ => ?_).symm
  · have : ∀ i, u i ≠ k := fun i e => hk ⟨i, by simp, e⟩
    simp [this]
  · simp [add_assoc, CharTwo.add_self_eq_zero]

theorem F2.sum_univ {M : Type} [AddCommMonoid M] (f : F2 → M) : ∑ b, f b = f 0 + f 1 := Fin.sum_univ_two f

/-- A linear combination over `F2` equals the sum of the vectors in its support. -/
theorem F2.sum_smul_eq {ι M : Type} [AddCommMonoid M] [Module F2 M] (s : Finset ι) (c : ι → F2) (v : ι → M) :
    ∑ j ∈ s, c j • v j = ∑ j ∈ s with c j = 1, v j := by
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by rcases F2.eq_zero_or_one (c j) with h | h <;> simp [h]

/-- The sum of a family of bits equals the number of ones, read in `F2`. -/
theorem F2.sum_eq_card {ι : Type} (s : Finset ι) (z : ι → F2) : ∑ i ∈ s, z i = (s.filter fun i => z i = 1).card := by
  rw [Finset.natCast_card_filter]
  exact Finset.sum_congr rfl fun i _ => F2.eq_ite (z i)

/-- A telescoping sum: each term other than the last appears twice. -/
theorem F2.sum_prev_add {M : ℕ} (x : Fin (M + 1) → F2) :
    ∑ s : Fin (M + 1), ((Fin.cases 0 (fun s => x s.castSucc) s : F2) + x s) = x (Fin.last M) := by
  rw [Finset.sum_add_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc x]
  simp [← add_assoc, CharTwo.add_self_eq_zero]

section Module
variable {M : Type} [AddCommGroup M] [Module F2 M]

theorem F2.module_add_self (x : M) : x + x = 0 := ZModModule.add_self x

/-- An additive map between vector spaces over `F2` is linear. -/
abbrev F2.linearMap {N : Type} [AddCommGroup N] [Module F2 N] (φ : M →+ N) : M →ₗ[F2] N := φ.toZModLinearMap 2

theorem F2.linearMap_apply {N : Type} [AddCommGroup N] [Module F2 N] (φ : M →+ N) (x : M) :
    F2.linearMap φ x = φ x := rfl

theorem add_add_cancel_right (x y : M) : x + y + y = x := by rw [add_assoc, F2.module_add_self, add_zero]

theorem add_add_cancel_left (x y : M) : x + (x + y) = y := by rw [← add_assoc, F2.module_add_self, zero_add]

theorem add_add_cancel_middle (x y : M) : x + y + x = y := by rw [add_comm x, add_add_cancel_right]

end Module

end Complexity
