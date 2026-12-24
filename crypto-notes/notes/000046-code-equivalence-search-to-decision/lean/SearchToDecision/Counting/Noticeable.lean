import SearchToDecision.Counting.EqualIndices
import SearchToDecision.Counting.FarIndices

/-!
# Step 3: counting gives a common invariant (Lemma 9.2)

Suppose that every invariant is fragile, and that some invariant `u` has a noticeable variance, which may be due to rare codes.
Take the product of a signed term of `u` on two codes that are many steps apart. By fragility, each joint moment of these
products is very nearly the squared mean of the corresponding joint moment of the terms. That mean is zero if a column is
unrepeated, is large for two equal indices, and is small for far ones. So the products are nearly independent, and their count
is common.
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter Matrix MonomialMap
open Fintype (card)

/-- Rescaling an unrepeated column changes the sign of a product of terms, so the product has mean zero. -/
theorem mean_jointMoment_of_unrepeated {F E ρ ι : Type} [Field F] [Fintype F] [Fintype E] [Fintype ρ] [Fintype ι] [DecidableEq ι]
    {u : Matrix ρ ι F → ℝ} {B : Finset ι} {n : ℕ} {π : Fin n → Index F E ι} (hu : Marked u B) (α : Fˣ)
    (valid : ∀ j, (π j).Valid B) (unrepeated : HasUnrepeated π) : 𝔼 Y, jointMoment (signedTerm α u) π Y = 0 := by
  classical
  obtain ⟨j, i, alone⟩ := unrepeated
  let withRest (ν : Index F E ι) : ℝ :=
    𝔼 Y, 𝔼 D, 𝔼 V, indexTerm u ν Y D V * ∏ j' ∈ Finset.univ.erase j, signedTerm α u (π j') Y D V
  -- The map `g` rescales the unrepeated column. It keeps the other factors, and exchanges the two signs in this one.
  let g : MonomialMap F ι := ⟨1, fun c => if c = (π j i).1 then α else 1⟩
  have fixes {C : Finset ι} (outside : (π j i).1 ∉ C) : g ∈ fixing F C :=
    fun c hc => ⟨rfl, ite_eq_right (ne_of_mem_of_not_mem hc outside)⟩
  have hg := fixes ((valid j).unmarked i)
  have unchanged (ν : Index F E ι) : withRest (g • ν) = withRest ν := by
    refine Eq.trans (Law.ex_congr _ fun Y => Law.ex_congr _ fun D => ?_) (mean_mul_unit g.isUnit_matrix fun Y =>
      𝔼 D, 𝔼 V, indexTerm u ν Y D V * ∏ j' ∈ Finset.univ.erase j, signedTerm α u (π j') Y D V)
    refine Eq.trans (Law.ex_congr _ fun V => ?_) (mean_mul_unit g.isUnit_matrix _)
    refine congrArg₂ (· * ·) (indexTerm_monomial Y D V ν hu hg).symm (Finset.prod_congr rfl fun j' other => ?_)
    have untouched := fixes (alone j' (Finset.ne_of_mem_erase other))
    rw [signedTerm_monomial Y D V α _ hu hg, Index.smul_eq_self untouched (π j').mem_columns]
  have flips (S : E → Bool) : g • (π j).rescale α (Function.update S i false) = (π j).rescale α (Function.update S i true) := by
    funext i'
    by_cases same : i' = i
    · simp [Index.rescale, g, same]
    · simp [Index.rescale, g, same, (valid j).distinct.ne same]
  have either (S : E → Bool) (b : Bool) :
      withRest ((π j).rescale α (Function.update S i b)) = withRest ((π j).rescale α (Function.update S i false)) := by
    cases b
    · rfl
    · rw [← flips, unchanged]
  refine Eq.trans ?_ (mean_subsetSign_mul (f := fun S => withRest ((π j).rescale α S)) i fun S b => ?_)
  · have split (Y D V) : ∏ j', signedTerm α u (π j') Y D V = 𝔼 S : E → Bool,
        subsetSign S * (indexTerm u ((π j).rescale α S) Y D V * ∏ j' ∈ Finset.univ.erase j, signedTerm α u (π j') Y D V) := by
      simp only [← mul_assoc, Law.ex_mul_const]
      exact (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    simp only [jointMoment, split, Law.ex_comm _ (unif (E → Bool)), Law.ex_const_mul, withRest]
  · rw [either S b, ← either S (S i), Function.update_eq_self]

/-- A field with at least three elements has a scalar other than 0 and 1. -/
theorem exists_unit_ne_one {F : Type} [Field F] [Fintype F] (hq : 3 ≤ card F) : ∃ α : Fˣ, α ≠ 1 := by
  classical
  exact Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_units]; omega) 1

variable (F : Type) [Field F] [Fintype F] [Bits F] (A : ℕ)

/-- Unless there is a weak solver, every invariant is *fragile*: for every power of `N`, a constant number of steps bring its
variance below the inverse of that power. -/
def AllFragile : Prop := ∀ x : ℕ, ∀ᶠ d in atTop, ∀ h : ℕ, ∀ᶠ X in hard F A,
  ∀ (y : X.Mat → ℝ) (B : Finset X.Col), X.Invariant y B X.s → B.card ≤ h → Var (T d y) ≤ 1 / X.N ^ x

/-- **Lemma 9.2.** If all invariants are fragile then, unless there is a weak solver, no invariant has a noticeable variance. -/
theorem no_noticeable_invariant (hq : 4 ≤ card F) (fragile : AllFragile F A) (h a : ℕ) : ∀ᶠ X in hard F A,
    ∀ (y : X.Mat → ℝ) (B : Finset X.Col), X.Invariant y B X.s → B.card ≤ h → Var y < 1 / X.N ^ a := by
  obtain ⟨α, hα⟩ := exists_unit_ne_one (F := F) (by omega)
  obtain ⟨d, fragile₁, d_gt⟩ := ((fragile ((a + 1) * 8)).and (eventually_gt_atTop ((a + 1) * 8))).exists
  obtain ⟨e, he⟩ : ∃ e, e = 6 * d + 4 * (a + 2) := ⟨_, rfl⟩
  have : Nonempty (Fin e) := ⟨⟨0, by omega⟩⟩
  obtain ⟨d', fragile₂⟩ := (fragile (2 * e + 2 * ((a + 2) * 2))).exists
  obtain ⟨c, c_pos, equal⟩ := equal_moment_ge F A (Fin e) hα
  filter_upwards [no_nearly_independent_family F A (Fin e) (d := 3 * d) (a := (a + 2) * 2) (by rw [Fintype.card_fin]; omega)
      (2 * (d' + e)) h 1 (C := 9 / c ^ 4 + 1) (by positivity),
    hard_resize (fragile₁ h) 1, hard_resize (fragile₂ (h + 4 * e)) 1, of_large (equal h (a + 1)),
    of_large (far_moment_le F A (Fin e) h (d := d) (by omega) α), of_large (large_fits F A (e + d')),
    of_large (large_le_length F A 50), of_large (large_le_length F A (1 / c)), of_large (large_one_le_s F A)]
    with X counting fragile₁ fragile₂ equal far fits long longer s_ge y B hy few
  have : X.Fits (Fin e) := fits _ (by rw [Fintype.card_fin]; omega)
  have : X.Fits (Fin d') := fits _ (by rw [Fintype.card_fin]; omega)
  have one_le : (1 : ℝ) ≤ X.N := by linarith
  have cost : 50 * X.s ≤ X.N ^ 1 * X.s := by rw [pow_one]; gcongr
  refine not_le.1 fun noticeable => ?_
  -- Center the invariant.
  obtain ⟨u, hu, mean_sq, μ_ge⟩ :
      ∃ u : X.Mat → ℝ, X.Invariant u B (X.s + 1) ∧ 𝔼 Y, u Y ^ 2 = Var u ∧ 1 / X.N ^ (a + 1) ≤ Var u := by
    refine ⟨_, hy.center, by simp [Law.variance_eq, Law.ex_div_const, Law.ex_sub], ?_⟩
    simp only [sub_eq_add_neg]
    rw [Law.variance_div_const, Law.variance_add_const, pow_succ, ← div_div]
    gcongr
    linarith
  have μ_pow : 1 / (X.N : ℝ) ^ ((a + 1) * 8) ≤ Var u ^ 8 := by grw [← μ_ge, pow_mul, div_pow, one_pow]
  have v_ge : 1 / (X.N : ℝ) ^ ((a + 2) * 2) ≤ (c * Var u) ^ 2 :=
    calc _ = (1 / X.N * (1 / X.N ^ (a + 1)) : ℝ) ^ 2 := by ring
      _ ≤ _ := by grw [μ_ge, (div_le_comm₀ c_pos (by positivity)).1 longer]
  let f {n : ℕ} (π : Fin n → Index F (Fin e) X.Col) : X.Mat → ℝ := jointMoment (signedTerm α u) π
  have terms : X.HasMoments (fun _ π => f π) B e (X.s + 1 + 8) :=
    ⟨Fin e, inferInstance, _, Fintype.card_fin e, hu.family α, fun _ _ _ => rfl⟩
  -- By fragility, a moment of the products is nearly the squared mean of a moment of the terms.
  have settled (π : Fin 4 → Index F (Fin e) X.Col) :
      𝔼 Y, T d' (f π) Y ^ 2 ≤ (𝔼 Y, f π Y) ^ 2 + 1 / X.N ^ (2 * e + 2 * ((a + 2) * 2)) := by
    have small : Var (T d' (f π)) ≤ 1 / X.N ^ (2 * e + 2 * ((a + 2) * 2)) :=
      fragile₂ (50 * X.s) (by linarith) cost _ _ (((hu.family α).invariant π).mono (t := 50 * X.s) (by push_cast; linarith))
        (by grw [Finset.card_union_le, few, card_listColumns_le, Fintype.card_fin])
    rw [Law.variance_eq, mean_T] at small
    linarith
  refine counting _ B ((c * Var u) ^ 2) (((terms.T d').pow two_pos).mono (le_trans (by push_cast; linarith) cost)) few v_ge
    { first := fun π => ?_, second_nonneg := fun π => Law.ex_nonneg _ _ fun _ => sq_nonneg _, equal := fun ν valid => ?_,
      unrepeated := fun π valid unrepeated => ?_, far := fun π valid far₁ far₂ => ?_ }
  · simp [T, f, jointMoment_signedTerm_one]
  · grw [equal u B _ hu few μ_ge ν valid, ← Law.ex_sq_le, mean_T]
  · simpa [f, mean_jointMoment_of_unrepeated hu.marked α valid unrepeated] using settled π
  · have apart := far u B _ _ hu few mean_sq (le_trans (by gcongr) μ_pow) ((fragile₁ (50 * X.s) (by linarith) cost _ B
      (((hu.mul hu).mono (t := 50 * X.s) (by linarith)).congr fun Y => sq (u Y)) few).trans μ_pow)
    have small : |𝔼 Y, f π Y| ≤ 3 * Var u ^ 2 := by
      grw [Law.abs_ex_le, abs_jointMoment_le, Law.ex_div_const, Law.ex_add]
      linarith [apart _ _ (valid 1) far₁, apart _ _ (valid 3) far₂]
    have tiny : 1 / (X.N : ℝ) ^ (2 * e + 2 * ((a + 2) * 2)) ≤ ((c * Var u) ^ 2) ^ 2 := by
      grw [← v_ge, div_pow, one_pow, ← pow_mul]
      gcongr
      omega
    calc _ ≤ (3 * Var u ^ 2) ^ 2 + ((c * Var u) ^ 2) ^ 2 := by grw [settled π, ← sq_abs, small, tiny]
      _ = (9 / c ^ 4 + 1) * ((c * Var u) ^ 2) ^ 2 := by field

end SearchToDecision
