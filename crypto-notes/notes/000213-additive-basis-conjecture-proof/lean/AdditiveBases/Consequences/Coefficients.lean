import AdditiveBases.Consequences.Permanents
/-!
# 7.3. Other sets of coefficients

A nonzero permanent and the Combinatorial Nullstellensatz give coefficients for which each coordinate of the combination
avoids all of its `p - 1` wrong values.
-/
namespace AdditiveBases
open Finset Matrix Module MvPolynomial

/-- **Alon's permanent lemma.** Form a square matrix from the linear forms `a j`, using each variable `s` fewer than `|L s|`
times. If its permanent is nonzero, the variables have values in the sets `L s` at which each form avoids a given value. -/
theorem permanent_lemma {κ σ F : Type*} [Fintype κ] [DecidableEq κ] [Fintype σ] [Field F] {ρ : κ → σ} {a : κ → σ → F}
    (nonzero : (of fun i j => a j (ρ i)).permanent ≠ 0) {L : σ → Finset F} (large : ∀ s, multiplicities ρ s < #(L s))
    (avoid : κ → F) : ∃ c : σ → F, (∀ s, c s ∈ L s) ∧ ∀ j, ∑ s, a j s * c s ≠ avoid j := by
  let f := ∏ j, (linearForm (a j) + C (-avoid j))
  have total : (multiplicities ρ).degree = Fintype.card κ := by simp [multiplicities]
  have expand : f = ∑ U : Finset κ, (∏ j ∈ Uᶜ, -avoid j) • formProduct a U := by
    simp only [f, Fintype.prod_add, smul_eq_C_mul, map_prod, formProduct, mul_comm]
  have degree : f.totalDegree ≤ (multiplicities ρ).degree := by
    rw [expand, total]
    exact totalDegree_finsetSum_le fun U _ =>
      (totalDegree_smul_le _ _).trans ((isHomogeneous_formProduct a U).totalDegree_le.trans (card_le_univ U))
  have top : f.coeff (multiplicities ρ) = (formProduct a univ).coeff (multiplicities ρ) := by
    rw [expand, coeff_sum, Fintype.sum_eq_single univ fun U proper => ?_]
    · simp
    · rw [coeff_smul, (isHomogeneous_formProduct a U).coeff_eq_zero, smul_zero]
      exact fun h => proper (eq_univ_of_card U (h.symm.trans total))
  rw [permanent_eq_scaledCoeff, scaledCoeff, ← top] at nonzero
  replace nonzero := right_ne_zero_of_smul nonzero
  obtain ⟨c, allowed, value⟩ := combinatorial_nullstellensatz_exists_eval_nonzero f _ nonzero
    (degree.antisymm (le_totalDegree (mem_support_iff.2 nonzero))) L large
  refine ⟨c, allowed, fun j hit => value ?_⟩
  rw [map_prod]
  exact prod_eq_zero (mem_univ j) (by simp [eval_linearForm, hit])

open Classical in
/-- Corollary 7.3, for any finite set of indices. -/
theorem exists_combination {ι : Type*} [Fintype ι] {p n : ℕ} [hp : Fact p.Prime] {v : ι → Fin n → ZMod p}
    {L : ι → Finset (ZMod p)} (nonempty : ∀ i, (L i).Nonempty)
    (many : ∀ W : Submodule (ZMod p) (Fin n → ZMod p), W ≠ ⊤ →
      2 * (p - 1) * codim W - 1 ≤ ∑ i with v i ∉ W, (#(L i) - 1))
    (w : Fin n → ZMod p) : ∃ c : ι → ZMod p, (∀ i, c i ∈ L i) ∧ ∑ i, c i • v i = w := by
  -- Take `|L i| - 1` copies of each vector `v i`, and find columns among them with a nonzero permanent.
  obtain ⟨columns, distinct, nonzero⟩ := exists_permanent_ne_zero (v := fun e : Σ i, Fin (#(L i) - 1) => v e.1)
    fun W proper => (many W proper).trans_eq <| by
      rw [outside_map, card_filter, Fintype.sum_sigma, sum_filter]
      exact sum_congr rfl fun i _ => by by_cases h : v i ∈ W <;> simp [h]
  have few (i : ι) : multiplicities (fun j => (columns j).1) i < #(L i) := by
    refine Nat.lt_of_le_pred (nonempty i).card_pos ?_
    rw [multiplicities_apply]
    refine (card_le_card_of_injOn (t := Finset.sigma {i} fun _ => univ) columns (fun j => by simp) distinct.injOn).trans ?_
    simp
  -- Coordinate `j` is to avoid `w j + 1, …, w j + (p - 1)`.
  rw [← permanent_transpose] at nonzero
  obtain ⟨c, allowed, avoids⟩ := permanent_lemma (ρ := fun j => (columns j).1) (a := fun j i => v i j.1) nonzero few
    fun j => w j.1 + (j.2 + 1 : ℕ)
  refine ⟨c, allowed, funext fun j => by_contra fun wrong => ?_⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_one_of_ne_zero ((ZMod.val_ne_zero _).2 (sub_ne_zero.2 wrong))
  refine avoids (j, ⟨d, Nat.lt_sub_of_add_lt (hd ▸ ZMod.val_lt _)⟩) ?_
  simp only [← hd]
  simp [mul_comm]

/-- **Corollary 7.3.** -/
theorem coefficient_sets : CoefficientSets := fun _ _ _ _ _ _ => exists_combination

theorem bases_with_coefficient_sets : BasesWithCoefficientSets := by
  classical
  intro p n k s hp enough b L large w
  have : Fact p.Prime := ⟨hp⟩
  have pos : 0 < s := Nat.pos_of_ne_zero fun h => by have := hp.two_le; simp [h] at enough; omega
  have many (W : Submodule (ZMod p) (Fin n → ZMod p)) :=
    calc 2 * (p - 1) * codim W
      _ ≤ (s - 1) * (k * codim W) := by rw [← mul_assoc, mul_comm _ k]; gcongr
      _ ≤ (s - 1) * outside W (univ.val.map fun e : Fin k × Fin n => b e.1 e.2) := by
        gcongr; exact mul_codim_le_outside (fun i => (b i).span_eq) W
      _ = ∑ e : Fin k × Fin n with b e.1 e.2 ∉ W, (s - 1) := by rw [outside_map, sum_const, smul_eq_mul, mul_comm]; congr
      _ ≤ ∑ e : Fin k × Fin n with b e.1 e.2 ∉ W, (#(L e.1 e.2) - 1) := by gcongr with e; exact large e.1 e.2
  obtain ⟨c, allowed, sum⟩ := exists_combination (L := fun e : Fin k × Fin n => L e.1 e.2)
    (fun e => card_pos.1 (pos.trans_le (large _ _))) (fun W _ => (Nat.sub_le _ 1).trans (many W)) w
  exact ⟨fun i j => c (i, j), fun i j => allowed (i, j), by rwa [Fintype.sum_prod_type] at sum⟩

theorem three_bases_nowhere_zero : ThreeBasesNowhereZero := by
  intro p n hp five b w
  have : Fact p.Prime := ⟨hp⟩
  simpa using bases_with_coefficient_sets p n 3 (p - 1) hp (by omega) b (fun _ _ => univ.erase 0) (by simp) w

end AdditiveBases
