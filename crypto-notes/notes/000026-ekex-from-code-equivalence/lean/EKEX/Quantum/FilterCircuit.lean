import EKEX.Quantum.Interference
import EKEX.Quantum.Math.Chebyshev

/-! # The circuit of the Chebyshev filter

After `t` iterations of amplitude amplification, a coin with the amplitude `sin θ` is back at its start with the amplitude `cos (2 t θ)`. If
the number of iterations is in superposition, any mean of these waves can be had. -/

noncomputable section
namespace EKEX
open Matrix Complexity Shared.Quantum
open Real (sin cos exp)
variable [Model] {X C W : Type} [Register X] [Register C] [Register W] {g q : ℝ} {n : ℕ}

/-- From a number with one bit for each value to its unary form, in linear size. -/
theorem OneHot.unary (hot : OneHot C (n + 1)) (e : Fin (n + 1) ≃ C) :
    HasCirc (fun c (l : Fin n) => decide ((e.symm c).val ≤ l)) (n * 16) := by
  refine (HasCirc.rank (s := 16) (δ := fun _ : Fin n => Bool) Fin.val
    (step := fun l x => decide (x.1 = e l.castSucc) || if l.val = 0 then false else x.2 ⟨l - 1, by omega⟩)
    (fun l => hasCirc_gate or ((hot.bit _).comp IsProj.id.fst) (.ite _ (.const _) ((IsProj.apply _).comp IsProj.id.snd)))
    (fun l c y y' same => ?_) fun l c => ?_).mono (by simp)
  · dsimp only
    split_ifs
    exacts [rfl, congrArg _ (same _ (by simp only; omega))]
  · rw [Bool.eq_iff_iff]
    simp [← e.symm_apply_eq, Fin.ext_iff]
    omega

/-- Iterations that start at step `i`. Before that only the reflection about the start is applied, and it changes just the sign. -/
theorem late_iterations {N : Oracle → X → Bool → Op W} (h : Measures g N) (w : W) : ∀ j ≤ n,
    ∃ U : Oracle → X × (Fin n → Bool) → Op W, Reads (j * (2 * g + 2 * len W + 2 ^ 10)) U ∧ ∀ H x (i : ℕ),
      U H (x, fun l => decide (i ≤ l.val)) *ᵥ ket w = (-1 : ℂ) ^ min i j • (iteration (proj (· = w)) (N H x true) ^ (j - i)) *ᵥ ket w := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨_, runs_one.reads.mono (by simp), fun H x i => by simp only [Nat.zero_sub, Nat.min_zero, pow_zero, one_smul]⟩
  | succ j ih =>
    intro le
    obtain ⟨U, reads, ih⟩ := ih (by omega)
    have once := ((measures_fst (Y := Fin n → Bool) h).reflection
      (hasCirc_gate and ((IsProj.apply (⟨j, le⟩ : Fin n)).comp IsProj.id.fst.snd) IsProj.id.snd)).andThen (reads_reflectAt w)
    refine ⟨_, (reads.andThen once).mono (by push_cast; linarith), fun H x i => ?_⟩
    rw [← mulVec_mulVec, ih, mulVec_smul, Finset.sum_filter, Fintype.sum_bool]
    by_cases started : i ≤ j
    · rw [min_eq_left started, min_eq_left (by omega), Nat.sub_add_comm started, pow_succ', mulVec_mulVec]
      simp only [started, decide_true, Bool.and_true, Bool.and_false, ite_true, Bool.false_eq_true, ite_false, add_zero, iteration]
    · rw [min_eq_right (by omega), min_eq_right (by omega), Nat.sub_eq_zero_of_le (by omega), Nat.sub_eq_zero_of_le (by omega), pow_succ, mul_smul]
      congr 1; ext v
      simp only [started, decide_false, Bool.false_and, Bool.false_eq_true, ite_false, add_zero, smul_zero, sub_zero, mul_one, pow_zero,
        one_mulVec, sub_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, proj_mulVec, ket_apply]
      split_ifs <;> norm_num

/-- Any mean of waves is an amplitude. -/
theorem gives_waves {R : Oracle → X → Law Bool} (h : Gives g q R) {weight : Fin (n + 1) → ℝ} (nonneg : ∀ i, 0 ≤ weight i)
    (total : ∑ i, weight i = 1) : ∃ R' : Oracle → X → Law Bool, Gives (2 * n * (g + q) + 600 * q + 2 ^ 30 * (n + 1)) (q + (n + 1)) R' ∧
      ∀ H x θ, (R H x).mass true = sin θ ^ 2 → (R' H x).mass true = (∑ i, weight i * cos (2 * (n - i : ℕ) * θ)) ^ 2 := by
  obtain ⟨W, _, w, N, h, short, law⟩ := h
  obtain ⟨C, _, e, hot⟩ := exists_oneHot (Fin (n + 1))
  rw [Fintype.card_fin] at hot
  obtain ⟨A, runs, creates⟩ := hot.preparation (e 0) (s := fun c => √(weight (e.symm c)))
    (by simp only [Real.sq_sqrt (nonneg _)]; exact (e.symm.sum_comp weight).trans total)
  obtain ⟨U, reads, hU⟩ := late_iterations h w n le_rfl
  obtain ⟨K, gives, mass⟩ := interference runs (reads_computed reads (hot.unary e)) runs.conjTranspose (e 0) w
  have n0 := Nat.cast_nonneg (α := ℝ) n
  have test : Computes (300 * (q + n + 2)) fun v : C × W => decide (v = (e 0, w)) :=
    ⟨_, HasCirc.of_bits fun _ => (hasCirc_eq_const (e 0, w)).congr fun v => by simp [bit_bool], by
      simp only [len_bool, len_prod, hot.len]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (len W)]⟩
  refine ⟨_, (gives.map test).mono ?_ (by rw [hot.len]; push_cast; linarith), fun H x θ angle => ?_⟩
  · simp only [len_fun, len_bool, Fintype.card_fin]; push_cast; linarith [mul_le_mul_of_nonneg_left short n0]
  have at_w (ψ : Ket W) : proj (· = w) *ᵥ ψ = ψ w • ket w := by
    ext a; by_cases same : a = w <;> simp [proj_mulVec, ket_apply, same]
  have term (i : Fin (n + 1)) : Aᴴ (e 0) (e i) * A (e i) (e 0) * U H (x, fun l => decide (i.val ≤ l.val)) w w =
      (-1) ^ n * (weight i * cos (2 * (n - i : ℕ) * θ) : ℝ) := by
    obtain ⟨a, b, state, -, back, -⟩ := iteration_pow_mulVec (Ω := proj (· = w)) (θ := θ) (w := ket w)
      ((h.isResolution H x).isProjection true).mul_self (by rw [at_w, ket_self, one_smul]) (by rw [at_w, mulVec_ket, ← angle, ← law]) (n - i)
    have column := congrFun creates (e i)
    have returns := congrFun (hU H x i) w
    rw [state, smul_smul, ← pow_add, show min i.val n + (n - i) = n by omega] at returns
    simp only [mulVec_ket, e.symm_apply_apply, Pi.smul_apply, Pi.add_apply, law, angle, ket_self, smul_eq_mul] at column returns
    rw [conjTranspose_apply, column, returns, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (nonneg i), ← back]
    simp only [Complex.ofReal_mul, Complex.ofReal_add]
    ring
  simp only [Law.mass_map, decide_eq_true_eq]
  rw [← Law.mass_def, mass, ← e.sum_comp]
  simp only [e.symm_apply_apply, term, ← Finset.mul_sum, ← Complex.ofReal_sum, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The filter with `n` iterations. Its amplitude is at least that of the lowest wave. -/
theorem gives_filter {R : Oracle → X → Law Bool} (h : Gives g q R) {a : ℝ} (a0 : 0 ≤ a) (small : a < 1) (n : ℕ) :
    ∃ R' : Oracle → X → Law Bool, Gives (2 * n * (g + q) + 600 * q + 2 ^ 30 * (n + 1)) (q + (n + 1)) R' ∧
      ∀ H x θ, (R H x).mass true = sin θ ^ 2 → ∃ amplitude, (R' H x).mass true = amplitude ^ 2 ∧
        (∀ b, (∀ t ≤ n, b ≤ cos (2 * t * θ)) → b ≤ amplitude) ∧ (a ^ 2 ≤ sin θ ^ 2 → |amplitude| ≤ 2 * exp (-(2 * n * a))) := by
  obtain ⟨w, nonneg, total, far⟩ := exists_chebyshev_weights a0 small (2 * n)
  -- The waves `k` and `2n - k` are the same.
  let fold (k : Fin (2 * n + 1)) : Fin (n + 1) := ⟨min k (2 * n - k), by omega⟩
  have mean (f : Fin (n + 1) → ℝ) : ∑ i, (∑ k, if fold k = i then w k else 0) * f i = ∑ k, w k * f (fold k) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]; simp
  obtain ⟨R', gives, waves⟩ := gives_waves h (weight := fun i => ∑ k, if fold k = i then w k else 0)
    (fun i => Finset.sum_nonneg fun k _ => by split_ifs; exacts [nonneg k, le_rfl]) (by simpa only [mul_one, total] using mean fun _ => 1)
  refine ⟨R', gives, fun H x θ angle => ⟨_, waves H x θ angle, fun b lowest => ?_, fun large => ?_⟩⟩ <;> rw [mean]
  · rw [← one_mul b, ← total, Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (lowest _ (Nat.sub_le _ _)) (nonneg k)
  · have far := far θ large
    push_cast at far
    refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun k _ => congrArg _ ?_)) far
    obtain early | late : n - fold k + k = n ∨ n - fold k + n = k := by simp only [fold]; omega
    · rw [← Real.cos_neg]
      exact congrArg _ (by linear_combination -2 * θ * (by exact_mod_cast early : ((n - fold k : ℕ) + (k : ℕ) : ℝ) = n))
    · exact congrArg _ (by linear_combination 2 * θ * (by exact_mod_cast late : ((n - fold k : ℕ) + n : ℝ) = (k : ℕ)))

end EKEX
