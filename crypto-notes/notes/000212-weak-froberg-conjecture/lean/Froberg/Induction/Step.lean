import Froberg.TwoConstructions
import Froberg.GrowthOfQuotients.ReplacingForms
import Froberg.Induction.Series
/-!
# The step of the induction (Proposition 9.4)

Give the l-th block the length Nₗ = dₗ K_{D-dₗ}^(l) / K_D. By the product rule for K these lengths fit the two
constructions exactly, so βᵢ vanishes at K_D^(i) / K_{D-dᵢ}^(i). That is, no quotient of Z^(i) grows faster than Z^(i)
itself. By the marriage theorem the last power then has maximal rank, in the limit, and h_D = K_D.
-/
namespace Froberg.Dual
open Module
universe u

variable {F : Type u} [Field F]
variable {n : ℕ} {Λ : Type}

variable (F) in
/-- The claim of Proposition 9.4. If h_D is positive, then h_D = K_D, and each βᵢ vanishes at
K_D^(i) / K_{D-dᵢ}^(i). -/
def InductionClaim [DecidableEq Λ] (n : ℕ) (D : ℕ) (S : Finset Λ) (d : Λ → ℕ) : Prop :=
  (∀ l ∈ S, 1 ≤ d l) → 0 < hInf F n S d D → hInf F n S d D = seriesCoeff n S d D ∧
    ∀ i ∈ S, d i ≤ D → beta F n (S.erase i) d D (d i)
      ((seriesCoeff n (S.erase i) d D : ℝ) / (seriesCoeff n (S.erase i) d (D - d i) : ℝ)) = 0

variable {S : Finset Λ} {d : Λ → ℕ} {D : ℕ}

/-- If h_D is positive, so are the earlier coefficients. -/
theorem hInf_pos_below (h : 0 < hInf F n S d D) {s : ℕ} (hs : s ≤ D) : 0 < hInf F n S d s := by
  induction hs with
  | refl => exact h
  | step _ ih => exact ih (pos_of_mul_pos_right (h.trans_le (hInf_succ_le F n S d _)) n.cast_nonneg)

variable [DecidableEq Λ]

/-- Positivity also persists when dᵢ and the degree are lowered together. -/
theorem hInf_pos_smaller_power (i : Λ) (e : ℕ) {j j' : ℕ} (h1 : 1 ≤ j) (hj : j ≤ j')
    (h : 0 < hInf F n S (Function.update d i j') (e + j')) : 0 < hInf F n S (Function.update d i j) (e + j) := by
  induction hj with
  | refl => exact h
  | @step m hm ih =>
    exact ih (pos_of_mul_pos_right (h.trans_le (hInf_raise S d i (e + m) m (h1.trans hm))) (by positivity))

/-- **Step 1.** The induction hypothesis, with `j` in place of dₗ, gives the zeros of β in lower degrees that
Proposition 9.3 requires. -/
theorem zeros_in_lower_degrees (ih : ∀ s < D, ∀ (S : Finset Λ) d, InductionClaim F n s S d)
    (hd : ∀ l ∈ S, 1 ≤ d l) (h : 0 < hInf F n S d D) {l : Λ} (hl : l ∈ S) (hD : d l ≤ D)
    (hp : (0 : ℝ) < seriesCoeff n (S.erase l) d (D - d l)) {j : ℕ} (hj : j < d l) :
    beta F n (S.erase l) d (D - d l + j) j
      ((seriesCoeff n (S.erase l) d (D - d l + j) : ℝ) /
        (seriesCoeff n (S.erase l) d (D - d l) : ℝ)) = 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | j_pos
  · rw [Nat.add_zero, div_self hp.ne', beta_same_degree]
  have pos : 0 < hInf F n S (Function.update d l j) (D - d l + j) :=
    hInf_pos_smaller_power l _ j_pos hj.le (by rwa [Function.update_eq_self, Nat.sub_add_cancel hD])
  have hd' : ∀ i ∈ S, 1 ≤ Function.update d l j i := fun i hi => by
    rw [Function.update_apply]
    split_ifs
    · exact j_pos
    · exact hd i hi
  have same : ∀ i ∈ S.erase l, Function.update d l j i = d i := fun i hi =>
    Function.update_of_ne (Finset.mem_erase.1 hi).1 _ _
  have zero := (ih _ (by omega) S _ hd' pos).2 l hl (by rw [Function.update_self]; omega)
  rwa [Function.update_self, Nat.add_sub_cancel, seriesCoeff_congr n _ same, seriesCoeff_congr n _ same,
    beta_degrees F n _ _ _ _ _ _ same] at zero

/-- **Step 2.** The function βᵢ vanishes at 1 + x / K_{D-dᵢ}^(i), for every positive rational x ≥ K_D. In the paper's
notation x = ε L_{D-1}. -/
theorem zeros_of_beta [Infinite F] [Fintype Λ] (ih : ∀ s < D, ∀ (S : Finset Λ) d, InductionClaim F n s S d)
    (hd : ∀ l ∈ S, 1 ≤ d l) (h : 0 < hInf F n S d D) (hD : ∀ l ∈ S, d l ≤ D)
    (hp : ∀ l ∈ S, ∀ s ≤ D, (0 : ℝ) < seriesCoeff n (S.erase l) d s)
    {x : ℚ} (hx : (0 : ℝ) < x) (hK : (seriesCoeff n S d D : ℝ) ≤ x) {i : Λ} (hi : i ∈ S) :
    beta F n (S.erase i) d D (d i) (1 + x / (seriesCoeff n (S.erase i) d (D - d i) : ℝ)) = 0 := by
  have K_pos (l) (hl : l ∈ S) := hp l hl (D - d l) (Nat.sub_le _ _)
  have d_pos (l) (hl : l ∈ S) : (0 : ℝ) < d l := Nat.cast_pos.2 (hd l hl)
  obtain ⟨N, hN⟩ : ∃ N : Λ → ℚ, ∀ l, (N l : ℝ) = d l * (seriesCoeff n (S.erase l) d (D - d l) : ℝ) / x :=
    ⟨fun l => d l * seriesCoeff n (S.erase l) d (D - d l) / x, fun l => by push_cast; rfl⟩
  have N_pos (l) (hl : l ∈ S) : (0 : ℝ) < N l := hN l ▸ div_pos (mul_pos (d_pos l hl) (K_pos l hl)) hx
  have slope (l) (hl : l ∈ S) : (d l / N l : ℝ) = x / (seriesCoeff n (S.erase l) d (D - d l) : ℝ) := by
    rw [hN, div_div_eq_mul_div, mul_div_mul_left _ _ (d_pos l hl).ne']
  -- The total length N + D is at least n L_{D-1} / x, by the product rule.
  have long : n * (∑ s ∈ Finset.range D, (seriesCoeff n S d s : ℝ)) / (∑ l ∈ S, (N l : ℝ) + D) ≤ x := by
    have rule := seriesCoeff_product_rule n S d D
    rw [Finset.sum_congr rfl fun l hl => ite_eq_left (hD l hl)] at rule
    replace rule := congrArg (Int.cast : ℤ → ℝ) rule
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_sum, Int.cast_natCast] at rule
    rw [div_le_iff₀ (add_pos_of_pos_of_nonneg (Finset.sum_pos N_pos ⟨i, hi⟩) D.cast_nonneg)]
    simp only [hN, ← Finset.sum_div, mul_add, mul_div_cancel₀ _ hx.ne']
    linarith [mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  rw [← slope i hi]
  refine two_constructions S d D N
    (fun l j => (seriesCoeff n (S.erase l) d (D - d l + j) : ℝ) / (seriesCoeff n (S.erase l) d (D - d l) : ℝ))
    hd hD (fun l hl => by exact_mod_cast N_pos l hl)
    (fun l hl j hj => (div_pos (hp l hl _ (by have := hD l hl; omega)) (K_pos l hl)).le)
    (fun l hl j hj => zeros_in_lower_degrees ih hd h hl (hD l hl) (K_pos l hl) hj) (fun l hl => ?_) i hi
  -- The sum σₗ of the growth factors is L_{D-1} / K_{D-dₗ}^(l).
  have sum := congrArg (Int.cast : ℤ → ℝ) (seriesCoeff_sum n d hl (D - d l))
  rw [Nat.sub_add_cancel (hD l hl), Int.cast_sum, Int.cast_sum] at sum
  rw [slope l hl, ← Finset.sum_div, ← sum, ← mul_div_assoc, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right long (K_pos l hl).le

/-- **Step 3.** The step of the induction, when no degree dₗ exceeds `D`. -/
theorem induction_step [Infinite F] [Fintype Λ] (ih : ∀ s < D, ∀ (S : Finset Λ) d, InductionClaim F n s S d)
    (ihS : ∀ l ∈ S, InductionClaim F n D (S.erase l) d) (hD : ∀ l ∈ S, d l ≤ D) {i : Λ} (hi : i ∈ S) :
    InductionClaim F n D S d := by
  intro hd h
  have hpos : ∀ l, ∀ s ≤ D, 0 < hInf F n (S.erase l) d s := fun l s hs =>
    lt_of_lt_of_le (hInf_pos_below h hs) (hInf_le_erase F n S d l s)
  -- By induction, h^(l) = K^(l) up to degree D.
  have agrees : ∀ l ∈ S, ∀ s ≤ D, hInf F n (S.erase l) d s = seriesCoeff n (S.erase l) d s := by
    intro l hl s hs
    have H : InductionClaim F n s (S.erase l) d := by
      obtain lt | rfl := hs.lt_or_eq
      exacts [ih s lt _ _, ihS l hl]
    exact (H (fun a ha => hd a (Finset.mem_of_mem_erase ha)) (hpos l s hs)).1
  have hp : ∀ l ∈ S, ∀ s ≤ D, (0 : ℝ) < seriesCoeff n (S.erase l) d s := fun l hl s hs => by
    rw [← agrees l hl s hs]; exact hpos l s hs
  have hp' := fun l hl => hp l hl (D - d l) (Nat.sub_le _ _)
  -- The upper bound h_D ≤ βᵢ(1) ≤ x, by Step 2 and the Lipschitz bound.
  have upper (x : ℚ) (hx : (0 : ℝ) < x) (hK : (seriesCoeff n S d D : ℝ) ≤ x) : hInf F n S d D ≤ x := by
    have lipschitz := beta_lipschitz (F := F) (n := n) (S.erase i) d (D - d i) (d i) 1 _ zero_le_one
      (le_add_of_nonneg_right (div_pos hx (hp' i hi)).le)
    rw [Nat.sub_add_cancel (hD i hi), zeros_of_beta ih hd h hD hp hx hK hi, agrees i hi _ (Nat.sub_le _ _),
      add_sub_cancel_left, div_mul_cancel₀ _ (hp' i hi).ne', zero_add] at lipschitz
    exact (hInf_le_beta S d i D hi).trans lipschitz
  -- If K_D ≤ 0, then x may tend to zero, which contradicts h_D > 0.
  have K_pos : (0 : ℝ) < seriesCoeff n S d D := not_le.1 fun nonpos => by
    obtain ⟨x, hx, small⟩ := exists_rat_btwn h
    exact small.not_ge (upper x hx (nonpos.trans hx.le))
  -- So we may take x = K_D. The obvious induction gives the matching lower bound.
  obtain ⟨x, hx⟩ : ∃ x : ℚ, (seriesCoeff n S d D : ℝ) = x := ⟨seriesCoeff n S d D, (Rat.cast_intCast _).symm⟩
  have difference (l) (hl : l ∈ S) :
      (x : ℝ) = (seriesCoeff n (S.erase l) d D : ℝ) - (seriesCoeff n (S.erase l) d (D - d l) : ℝ) := by
    rw [← hx, seriesCoeff_erase n d hl, ite_eq_left (hD l hl), Int.cast_sub]
  refine ⟨?_, fun l hl _ => ?_⟩
  · have lower := one_more_power (F := F) (n := n) S d i (D - d i)
    rw [Nat.sub_add_cancel (hD i hi), agrees i hi D le_rfl, agrees i hi _ (Nat.sub_le _ _)] at lower
    linarith [upper x (K_pos.trans_eq hx) hx.le, difference i hi]
  · have zero := zeros_of_beta ih hd h hD hp (K_pos.trans_eq hx) hx.le hl
    rwa [difference l hl, sub_div, div_self (hp' l hl).ne', add_sub_cancel] at zero

/-- A degree dₗ > D affects none of the quantities in the claim. -/
theorem remove_large_degree {l : Λ} (hl : l ∈ S) (hD : D < d l)
    (H : InductionClaim F n D (S.erase l) d) : InductionClaim F n D S d := by
  intro hd h
  have hK : ∀ S' : Finset Λ, l ∈ S' → ∀ s ≤ D, seriesCoeff n S' d s = seriesCoeff n (S'.erase l) d s :=
    fun S' h' s hs => by rw [seriesCoeff_erase n d h', ite_eq_right (by omega), sub_zero]
  rw [hInf_drop F n S d l D hD] at h ⊢
  obtain ⟨h1, h2⟩ := H (fun a ha => hd a (Finset.mem_of_mem_erase ha)) h
  refine ⟨by rw [h1, hK S hl D le_rfl], fun i hi hid => ?_⟩
  have hne : i ≠ l := fun e => by rw [e] at hid; omega
  have hl' : l ∈ S.erase i := Finset.mem_erase.2 ⟨hne.symm, hl⟩
  rw [beta_drop F n _ d l D _ _ hD, hK _ hl' D le_rfl, hK _ hl' _ (Nat.sub_le _ _),
    Finset.erase_right_comm]
  exact h2 i (Finset.mem_erase.2 ⟨hne, hi⟩) hid

end Froberg.Dual
