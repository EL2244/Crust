import DecodingToLWE.Tools.FixedWeight
import DecodingToLWE.Tools.SearchToDecision

/-! # Shortening the code, and from search to decision (Lemma 8.1, Step 1)

A few given positions are free of errors with noticeable probability, so decoding stays hard when they are deleted. And by
Lemma 7.3, if the errors are hard to find then the syndrome is pseudorandom. -/

noncomputable section
namespace DecodingToLWE.Decoding
open Classical Matrix
local prefix:max "#" => Fintype.card
local notation "F₂" => ZMod 2
variable {t K j : ℕ}

/-! ## Deleting positions -/

/-- All `t` errors avoid the last `u` of `n + u` positions with probability at least 2 ^ (-4 t u / n). -/
theorem choose_add_le {n u : ℕ} (ht : 2 * t ≤ n) (few : 4 * t * u ≤ j * n) : (n + u).choose t ≤ 2 ^ j * n.choose t := by
  rcases n.eq_zero_or_pos with rfl | pos
  · obtain rfl : t = 0 := by omega
    simpa using Nat.one_le_two_pow
  replace pos : (0 : ℝ) < n := Nat.cast_pos.2 pos
  obtain ⟨x, x0, hx⟩ : ∃ x : ℝ, 0 ≤ x ∧ x * n = 2 * u := ⟨2 * u / n, by positivity, div_mul_cancel₀ _ pos.ne'⟩
  -- Each error costs a factor of at most 1 + x.
  have falling (k) (le : k ≤ t) : ((n + u).descFactorial k : ℝ) ≤ Real.exp x ^ k * n.descFactorial k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have half : (2 * k : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * k ≤ n)
      have factor : ((n + u - k : ℕ) : ℝ) ≤ Real.exp x * (n - k : ℕ) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Nat.cast_nonneg _))
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add]
        linarith [mul_le_mul_of_nonneg_left half x0]
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul]
      exact (mul_le_mul factor (ih (by omega)) (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans factor)).trans_eq (by ring)
  have total : Real.exp x ^ t ≤ 2 ^ j := by
    replace few : (4 * t * u : ℝ) ≤ j * n := by exact_mod_cast few
    have root : Real.exp (1 / 2) ≤ 2 := (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le root j)
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (le_of_mul_le_mul_right (by rw [mul_assoc, hx]; linarith) pos)
  have all : (n + u).descFactorial t ≤ 2 ^ j * n.descFactorial t := by
    exact_mod_cast (falling t le_rfl).trans (mul_le_mul_of_nonneg_right total (Nat.cast_nonneg _))
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose, mul_left_comm] at all
  exact Nat.le_of_mul_le_mul_left all t.factorial_pos

section
variable {r N M : Type} [Fintype r] [Fintype N] [Fintype M] (f : N ↪ M) {F : ℕ}

theorem mass_errors (fits : t ≤ #N) (e : N → F₂) :
    (exactWeight F₂ N t).mass e = if hammingNorm e = t then ((#N).choose t : ℝ)⁻¹ else 0 := by
  norm_num [exactWeight_mass fits]

/-- With probability at least `1 / F` all errors lie in the image of `f`, and then they are uniform there. -/
theorem ex_errorFree_le (fits : t ≤ #N) (ratio : (#M).choose t ≤ F * (#N).choose t) {φ : (M → F₂) → ℝ} (nonneg : ∀ x, 0 ≤ φ x) :
    ((exactWeight F₂ N t).ex fun e => φ (zeroExtend f e)) ≤ F * (exactWeight F₂ M t).ex φ := by
  have fits' := fits.trans (Fintype.card_le_of_embedding f)
  have mass (e : N → F₂) : (exactWeight F₂ N t).mass e ≤ F * (exactWeight F₂ M t).mass (zeroExtend f e) := by
    have weight : hammingNorm (zeroExtend f e) = hammingNorm e := by
      simp only [hammingNorm_eq_sum]
      exact sum_zeroExtend f (fun _ x => if x = 0 then 0 else 1) (by simp) e
    rw [mass_errors fits, mass_errors fits', weight]
    split
    · rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (Nat.cast_pos.2 (Nat.choose_pos fits))
        (Nat.cast_pos.2 (Nat.choose_pos fits')), one_mul]
      exact_mod_cast ratio
    · rw [mul_zero]
  rw [ex_eq_sum_mass, ex_eq_sum_mass, Finset.mul_sum]
  exact hasSum_le_inj (zeroExtend f) (Function.extend_injective f.injective 0)
    (fun x _ => mul_nonneg F.cast_nonneg (mul_nonneg (Law.mass_nonneg _ x) (nonneg x)))
    (fun e => (mul_le_mul_of_nonneg_right (mass e) (nonneg _)).trans_eq (mul_assoc ..)) (hasSum_fintype _) (hasSum_fintype _)

include f in
/-- A decoder for the shorter code is one for the longer code: it ignores the other columns and reports no errors there. -/
theorem delete_positions (B : Prims) (fits : t ≤ #N) (ratio : (#M).choose t ≤ F * (#N).choose t) :
    Reduces B (searchSyndrome r (exactWeight F₂ M t)).adv (searchSyndrome r (exactWeight F₂ N t)).adv 1
      (#r * (#N + 1) + 2 * #M) (F * ·) := by
  have pad : Fn B (zeroExtend (R := F₂) f) (#M * 2) := Fn.array (c := 1) fun k => by
    by_cases h : ∃ i, f i = k
    · obtain ⟨i, rfl⟩ := h
      exact Fn.congr ((Fn.get (i := i) Fn.id).le (by omega)) (by simp)
    · exact Fn.congr (Fn.const (y := (0 : F₂))) fun v => zeroExtend_off f v h
  refine .one (W := fun D x => D (x.1.submatrix id f, x.2) >>= fun y => pure (zeroExtend f y))
    (fun B' _ Ω _ run T decoder => by beta_reduce; wire [decoder, pad]; cost)
    fun D ε success => le_trans ?_ (mul_le_mul_of_nonneg_left success F.cast_nonneg)
  simp only [Search.adv, noisySearch, ex_bind, ex_pure, add_zero, bind_pure_comp, pr_map, ex_map]
  rw [← ex_const_mul, ← ex_unif_onto (fun A : Matrix r M F₂ => A.submatrix id f) (fun _ _ => rfl) fun A =>
    ⟨of fun i => zeroExtend f (A i), Matrix.ext fun i => zeroExtend_apply f (A i)⟩]
  refine ex_mono fun A => le_trans (ex_mono fun e => ?_) (ex_errorFree_le f fits ratio fun _ => pr_nonneg _ _)
  rw [mulVec_zeroExtend]
  exact pr_mono fun _ => congrArg _

end

/-- **Decoding stays hard when positions are deleted.** Deleting `u` of them costs a factor 2 ^ (4 t u / n). -/
theorem shorten [Subroutines] {r M n : ℕ}
    (h : ProgramHard (searchSyndrome (Fin r) (exactWeight F₂ (Fin M) t)).adv (K ^ 5 * 2 ^ j)) (two : 2 ≤ K) (hr : r ≤ K)
    (hM : M ≤ K) (le : n ≤ M) (ht : 2 * t ≤ n) (few : 4 * t * (M - n) ≤ j * n) :
    ProgramHard (searchSyndrome (Fin r) (exactWeight F₂ (Fin n) t)).adv K := by
  have hn := le.trans hM
  have ratio := choose_add_le ht few
  have large : K ^ 5 ≤ K ^ 5 * 2 ^ j := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos j)
  rw [Nat.add_sub_cancel' le] at ratio
  exact h.reduces (delete_positions (F := 2 ^ j) (Fin.castLEEmb le) (gates 0) (by rw [Fintype.card_fin]; omega)
    (by simpa only [Fintype.card_fin] using ratio)) (Nat.zero_le _) (le_trans (by poly) large) (le_trans (by poly) large)
    (mul_inv_le_inv (by omega) ((mul_comm ..).trans_le (Nat.mul_le_mul_right _ (by poly))))

/-! ## From search to decision -/

variable {r N : Type} [Fintype r] [Fintype N]

/-- A binary vector, read as a vector of integers. -/
def toInts (e : N → F₂) : N → ℤ := fun j => ((e j).val : ℤ)

omit [Fintype N] in
theorem cast_toInts (e : N → F₂) : (fun j => (toInts e j : F₂)) = e := by simp [toInts]

theorem modulo_ones : modulo 2 (ones N t) = exactWeight F₂ N t :=
  ext_ex fun F => ex_congr (μ := exactWeight F₂ N t) fun v => congrArg F (cast_toInts v)

/-- A syndrome is a subset sum of the columns of the parity-check matrix. -/
theorem as_subsetSum (B : Prims) (χ : Law (N → F₂)) :
    Tight B (searchSyndrome r χ).adv (findSolution (G := r → F₂) ((·, 0) <$> toInts <$> χ)).adv (#N * (#r + 1)) := by
  let columns : Matrix r N F₂ ≃ (N → r → F₂) := Equiv.piComm _
  have sum (A : Matrix r N F₂) (e) : ∑ j, toInts e j • columns A j = A *ᵥ e := funext fun i => by
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, zsmul_eq_mul, congrFun (cast_toInts e) j, mul_comm]; rfl
  refine .one (.pre (f := fun x : Samples F₂ r N => pure (fun j i => x.1 i j, x.2)) (by wire; cost)) fun A ε success =>
    le_trans (le_of_eq ?_) success
  simp only [Search.adv, findSolution, noisySearch, planted, ex_bind, ex_map, ex_pure, pure_bind, cast_toInts, add_zero]
  rw [← ex_unif_equiv columns]
  simp only [sum]; rfl

/-- **If decoding is hard, then the syndrome is pseudorandom,** even if the errors are conditioned on a noticeable event `E`. -/
theorem pseudorandom [Subroutines] (h : ProgramHard (searchSyndrome r (exactWeight F₂ N t)).adv (K ^ 41)) (two : 2 ≤ K)
    (hr : #r ≤ K) (hN : #N ≤ K) (E : (N → ℤ) → Prop) (likely : (K : ℝ)⁻¹ ≤ (ones N t).pr E) :
    ProgramHard (knapsack (r → F₂) ((ones N t).cond E)).adv K := by
  have conditioning (A) : (findSolution (G := r → F₂) ((·, 0) <$> (ones N t).cond E)).adv A ≤
      K * (findSolution (G := r → F₂) ((·, 0) <$> ones N t)).adv A := by
    rw [← inv_mul_le_iff₀ (Nat.cast_pos.2 (by omega))]
    refine (mul_le_mul_of_nonneg_right likely (ex_nonneg fun _ => pr_nonneg _ _)).trans ?_
    simp only [Search.adv, findSolution, planted, ex_bind, ex_map, ex_pure]
    rw [← ex_const_mul]
    exact ex_mono fun a => pr_mul_ex_cond_le _ E fun _ => pr_nonneg _ _
  rw [knapsack_eq_noisyKnapsack]
  refine .pseudorandom (J := 1) ?_ rfl two two hr hN
  exact h.reduces (loss := (K * ·)) (fun A ε fail => (conditioning A).trans
    (mul_le_mul_of_nonneg_left (as_subsetSum (gates 0) (exactWeight F₂ N t) A ε fail) K.cast_nonneg))
    (k := 1) (c := #N * (#r + 1)) (Nat.zero_le _) (by poly) (by poly) (mul_inv_le_inv (Nat.pow_pos (by omega)) (by poly))

end DecodingToLWE.Decoding
