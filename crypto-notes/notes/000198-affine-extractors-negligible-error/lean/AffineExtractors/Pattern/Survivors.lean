import AffineExtractors.Pattern.GoodSlice
import AffineExtractors.Rank.Coins

/-!
# Step 4: the survivors are good coins on disjoint variables

On a good slice each inner product of a survivor is a sum of three products of two coordinates, for which `ρ = 7/16`.
The formula `Ψ` keeps `ρ` above 0.4, and each main switch halves it. Survivor number `u` uses only coordinates whose
offset lies in `[λ u, λ (u + 1))`.
-/

noncomputable section

namespace AffineExtractors

open Finset MvPolynomial

variable {𝕃 : Type} [Field 𝕃] [CharP 𝕃 2] {n T R g s u : ℕ} {main K : Finset ℕ} {y : ℕ → MvPolynomial (Coordinate g) 𝕃}

theorem isCoin_fresh (kind : Fin 3) {q : ℕ} (lt : q < g) :
    IsCoin {i : Coordinate g | i.1 = kind ∧ i.2.val = q} (1 / 2) (fresh (𝕃 := 𝕃) kind q) := by
  rw [fresh, dite_eq_left lt]
  exact (IsCoin.var _).mono (by simp) le_rfl

/-- In survivor `u`, inner product `e` has the run of switches with number `ℓ u + e`. -/
theorem alternatives_survivor {A : Type*} [CommSemiring A] (y : ℕ → A) {e : ℕ} (he : e < leaves R) :
    alternatives T R g (fun i => y (spacing T R * u + i)) e =
      ∑ q ∈ Ico (3 * T * (leaves R * u + e)) (3 * T * (leaves R * u + e + 1)), y (4 * g + q) * y (partner T R g q) := by
  have shift (e : ℕ) : 3 * T * (leaves R * u + e) = 3 * T * e + spacing T R * u := by unfold spacing; ring
  rw [add_assoc _ e, shift, shift, ← sum_Ico_add]
  refine sum_congr rfl fun c hc => ?_
  have run : (spacing T R * u + c) / (3 * T) = leaves R * u + e :=
    Nat.div_eq_of_lt_le (by linarith [shift e, (mem_Ico.1 hc).1]) (by linarith [shift e, (mem_Ico.1 hc).2])
  simp only [partner, run, Nat.mul_add_mod, Nat.mod_eq_of_lt he, add_left_comm (spacing T R * u)]

namespace IsGoodSlice

/-- An inner product keeps the products whose switch is on. -/
theorem inner_product (h : IsGoodSlice n T R g s main K y) {w : ℕ} (hw : w < leaves R * s) :
    IsCoin {i | i.1 ≠ 0 ∧ i.2.val / (3 * T) = w} 0.4
      (∑ q ∈ Ico (3 * T * w) (3 * T * (w + 1)), y (4 * g + q) * y (partner T R g q)) := by
  have lt {q} (hq : q ∈ Ico (3 * T * w) (3 * T * (w + 1))) : q < g :=
    (mem_Ico.1 hq).2.trans_le ((Nat.mul_le_mul_left _ hw).trans ((mul_assoc ..).ge.trans h.fit))
  have product : ∀ q ∈ {q ∈ Ico (3 * T * w) (3 * T * (w + 1)) | q ∈ K},
      IsCoin {i | i.1 ≠ 0 ∧ i.2.val = q} (1 / 4) (y (4 * g + q) * y (partner T R g q)) := fun q hq => by
    obtain ⟨hq, on⟩ := mem_filter.1 hq
    rw [h.switch q (lt hq), ite_eq_left on, h.alternative q on]
    exact ((isCoin_fresh 1 (lt hq)).mul (isCoin_fresh 2 (lt hq)) (by simp +contextual)).mono
      (by rintro i (⟨kind, offset⟩ | ⟨kind, offset⟩) <;> exact ⟨by simp [kind], offset⟩) (by norm_num)
  rw [← sum_filter_of_ne (p := (· ∈ K)) fun q hq => not_imp_comm.1 fun off => by
    rw [h.switch q (lt hq), ite_eq_right off, zero_mul]]
  refine (IsCoin.sum product fun _ _ _ _ _ hi hi' => hi.2.symm.trans hi'.2).mono ?_ ?_
  · rintro i ⟨q, hq, kind, rfl⟩
    obtain ⟨low, high⟩ := mem_Ico.1 (mem_filter.1 hq).1
    exact ⟨kind, Nat.div_eq_of_lt_le (by linarith) (by linarith)⟩
  · linarith [pow_le_pow_of_le_one (a := (1 - 2 * (1 / 4) : ℝ)) (by norm_num) (by norm_num) (h.three_on w hw)]

/-- The form `Θ` of a survivor. -/
theorem formula (h : IsGoodSlice n T R g s main K y) (hu : u < s) :
    IsCoin {i | i.1 ≠ 0 ∧ i.2.val / spacing T R = u} 0.4
      (Ψ R (alternatives T R g fun i => y (spacing T R * u + i))) := by
  refine (IsCoin.formula R (S := fun e => {i | i.1 ≠ 0 ∧ i.2.val / (3 * T) = leaves R * u + e}) (fun e he => ?_)
    fun _ _ _ _ _ hi hi' => Nat.add_left_cancel (hi.2.symm.trans hi'.2)).mono ?_ le_rfl
  · rw [alternatives_survivor y he]
    exact h.inner_product ((Nat.add_lt_add_left he _).trans_le (Nat.mul_le_mul_left _ hu))
  · rintro i ⟨e, he, kind, run⟩
    refine ⟨kind, ?_⟩
    rw [spacing, ← Nat.div_div_eq_div_mul, run, Nat.mul_add_div (leaves_pos R), Nat.div_eq_of_lt he, add_zero]

theorem main_on (h : IsGoodSlice n T R g s main K y) (hu : u < s) (a : ℕ) (on : a ∈ main := by simp)
    (small : a ≤ 3 := by norm_num) :
    IsCoin {i | i.1 = 0 ∧ i.2.val / spacing T R = u ∧ i.2.val = spacing T R * u + a} (1 / 2)
      (y (spacing T R * u + a)) := by
  have := h.survivor_le hu
  have := h.lt_spacing
  rw [h.main_switch _ (by omega), ite_eq_left ⟨u, hu, a, on, rfl⟩]
  refine (isCoin_fresh 0 (by omega)).mono (fun i ⟨kind, offset⟩ => ⟨kind, ?_, offset⟩) le_rfl
  rw [offset, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]

/-- In case (i) a survivor is `Θ` times three main switches. -/
theorem survivor (h : IsGoodSlice n T R g s {0, 1, 3} K y) (hu : u < s) :
    IsCoin {i | i.2.val / spacing T R = u} 0.05 (Φ T R g fun i => y (spacing T R * u + i)) := by
  refine ((((h.main_on hu 0).mul (h.main_on hu 1) ?_).mul (h.main_on hu 3) ?_).mul (h.formula hu) ?_).mono
    ?_ (by norm_num)
  all_goals intro i; simp only [Set.mem_union, Set.mem_ofPred_eq]; omega

/-- In case (ii) the third main switch is off, and the derivative of a survivor is `Θ` times the other two. -/
theorem survivor_derivative (h : IsGoodSlice n T R g s {0, 1} K y) (hu : u < s) {δ : ℕ → 𝕃} (ne : δ 3 ≠ 0) :
    IsCoin {i | i.2.val / spacing T R = u} 0.1 (Φ' T R g (fun i => y (spacing T R * u + i)) fun i => C (δ i)) := by
  have := h.survivor_le hu
  have := h.lt_spacing
  have off : y (spacing T R * u + 3) = 0 := (h.main_switch _ (by omega)).trans <| ite_eq_right fun ⟨v, _, a, on, eq⟩ => by
    simp only [mem_insert, mem_singleton] at on
    obtain rfl := h.same_survivor eq (by omega) (by omega)
    omega
  rw [Φ'_of_eq_zero off]
  refine ((((h.main_on hu 0).mul (h.main_on hu 1) ?_).mul (h.formula hu) ?_).mono ?_ (by norm_num)).C_mul ne
  all_goals intro i; simp only [Set.mem_union, Set.mem_ofPred_eq]; omega

end IsGoodSlice

end AffineExtractors
