import Shared.LinearAlgebra.Rank
import Shared.Probability.Fourier.Abelian
import RandomShortening.Theorem
import RandomShortening.LPN.Equivalence

/-!
# The definitions mean what they should

Objects that meet the hypotheses, and broken ones that fail them. Other theorems of the project serve the same purpose:
`eventually_large`, `exists_balanced_independent`, `exists_short_dualBCH` and `solvesLPN_by_elimination`.
-/

noncomputable section

namespace RandomShortening

open Complexity Cryptography Finset Matrix Real

variable {k k₀ n L M T r : ℕ} {μ ε : ℝ}

/-! ## Codes -/

/-- A balanced matrix with `k₀` columns generates a code of dimension `k₀`. -/
theorem Balanced.dim_code {ι : Type} [Fintype ι] [Nonempty ι] {A : Matrix ι (Fin k₀) F2} (balanced : Balanced A)
    (two : 2 ≤ k₀) : (code A).dim = k₀ :=
  (LinearMap.finrank_range_of_inj (balanced.injective two)).trans (Module.finrank_fin_fun F2)

/-- A matrix with at most two ones in each row is not balanced: one of its columns is nearly zero. -/
theorem not_balanced_of_two_ones {ι : Type} [Fintype ι] [Nonempty ι] {A : Matrix ι (Fin k₀) F2}
    (sparse : ∀ i, hammingNorm (A i) ≤ 2) (large : 6 ≤ k₀) : ¬Balanced A := fun balanced => by
  have column (j : Fin k₀) : 3 / 8 * (Fintype.card ι : ℝ) ≤ hammingNorm (Aᵀ j) := by
    have := balanced.le_hammingDist (by omega) (x := Pi.single j 1) (x' := 0) (by simp)
    rwa [mulVec_zero, hammingDist_zero_right, mulVec_single_one] at this
  have ones : ∑ j, hammingNorm (Aᵀ j) = ∑ i, hammingNorm (A i) := by
    simp only [hammingNorm_eq_sum]
    exact sum_comm
  have lower := sum_le_sum fun j (_ : j ∈ univ) => column j
  have upper : ((∑ i, hammingNorm (A i) : ℕ) : ℝ) ≤ (∑ _i : ι, 2 : ℕ) := Nat.cast_le.2 (sum_le_sum fun i _ => sparse i)
  rw [← Nat.cast_sum, ones] at lower
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at lower upper
  have pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have := mul_le_mul_of_nonneg_right (show (6 : ℝ) ≤ k₀ by exact_mod_cast large) pos.le
  linarith

/-- The uniform distribution meets the condition on characters in Theorem 4.1, whatever the bias. -/
theorem charFun_unif_le {F : Type} [Field F] [Finite F] (g : ℝ) (χ : AddChar (Fin k₀ → F) ℂ) (hχ : χ ≠ 1) :
    ‖(unif (Fin k₀ → F)).charFun χ‖ ≤ 2 ^ (-g) := by
  classical
  have := Fintype.ofFinite F
  rw [charFun_unif, ite_eq_right hχ, norm_zero]
  positivity

/-- Far shorter codes will do. Over any finite field, some code of length about `k₀ q / ε²` has the fraction of zeros of
every nonzero codeword within `ε` of `1/q`, and it has `n` positions with linearly independent rows. -/
theorem exists_code_of_small_bias (F : Type) [Field F] [Finite F] (pos : 0 < k₀) (hn : n ≤ k₀) (ε_pos : 0 < ε)
    (ε_lt : ε < 1 / 2) [NeZero L] (long : k₀ * Nat.card F ≤ L * ε ^ 2) :
    ∃ (A : Matrix (Fin L) (Fin k₀) F) (J : Fin n → Fin L),
      (∀ x ≠ 0, |(unif (Fin L)).pr (fun i => (A *ᵥ x) i = 0) - 1 / Nat.card F| ≤ ε) ∧
      LinearIndependent F fun j => A (J j) := by
  classical
  have := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at long ⊢
  have two_le : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have one (x : Fin k₀ → F) : (unif (Fin L → Fin k₀ → F)).pr
      (fun A => x ≠ 0 ∧ ε < |(unif (Fin L)).pr (fun i => A i ⬝ᵥ x = 0) - 1 / Fintype.card F|) ≤
        2 * exp (-(2 * (k₀ * Fintype.card F))) := by
    by_cases zero : x = 0
    · exact (Law.pr_eq_zero _ fun _ h => h.1 zero).trans_le (by positivity)
    refine (Law.pr_mono _ fun A far => ?_).trans
      ((hoeffding_unif_frequency (ι := Fin L) (· ⬝ᵥ x = 0) ε_pos.le).trans ?_)
    · rw [pr_eq_of_unif (law_dotProduct_left zero) 0, ← pr_unif]
      exact far.2.le
    · rw [Fintype.card_fin]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) zero_le_two
  have rare : (Fintype.card (Fin k₀ → F) : ℝ) * (2 * exp (-(2 * (k₀ * Fintype.card F)))) < 1 := by
    have words : (Fintype.card (Fin k₀ → F) : ℝ) ≤ exp (k₀ * Fintype.card F) := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, exp_nat_mul]
      gcongr
      linarith [add_one_le_exp (Fintype.card F : ℝ)]
    have size := mul_le_mul (show (1 : ℝ) ≤ k₀ by exact_mod_cast pos) two_le (by norm_num) (by positivity)
    generalize (k₀ * Fintype.card F : ℝ) = t at words size
    have grows := add_one_le_exp t
    have := mul_le_mul_of_nonneg_right words (by positivity : 0 ≤ 2 * exp (-(2 * t)))
    refine this.trans_lt ?_
    rw [two_mul t, Real.exp_neg, exp_add, ← div_eq_mul_inv, ← mul_div_assoc, div_lt_one (by positivity)]
    gcongr
    linarith
  obtain ⟨A, -, good⟩ := Law.exists_not_of_pr_lt_one _ ((Law.pr_exists_le_card_mul_const _ one).trans_lt rare)
  have near (x) (hx : x ≠ 0) : |(unif (Fin L)).pr (fun i => (of A *ᵥ x) i = 0) - 1 / Fintype.card F| ≤ ε :=
    not_lt.1 fun far => good ⟨x, hx, far⟩
  have rank : (of A).rank = Fintype.card (Fin k₀) := rank_eq_card_width_iff.2 fun x zero => by_contra fun hx => by
    have := (abs_le.1 (near x hx)).2
    rw [Law.pr_eq_one _ (E := fun i => (of A *ᵥ x) i = 0) (congrFun zero)] at this
    linarith [one_div_le_one_div_of_le two_pos two_le]
  obtain ⟨J, rows⟩ := exists_rows_rank_eq (A := of A) (hn.trans (rank.trans (Fintype.card_fin k₀)).ge)
  exact ⟨of A, J, near, rank_eq_card_height_iff_linearIndependent.1 (rows.trans (Fintype.card_fin n).symm)⟩

/-! ## The two problems -/

theorem pr_secret_eq (c : Str k) : (lpn k M μ).planted.pr (fun w => c = w.2) = 1 / 2 ^ k := by
  have noise (s : Str k) : (bernoulliBits (Fin M) μ).pr (fun _ => c = s) = (Law.pure s).pr (· = c) := by
    rw [Law.pr_pure]
    by_cases h : s = c <;> simp [h, eq_comm (a := c)]
  simp only [NoisyEquations.planted, lpn, Law.pr_bind, Law.pr_map, noise, Law.ex_const]
  rw [← Law.pr_bind, Law.bind_pure, pr_unif_eq]
  simp

/-- Guessing finds the secret of LPN with probability `2⁻ᵏ`. -/
theorem solvesLPN_by_guessing : SolvesLPN k M μ 0 (1 / 2 ^ k) :=
  ⟨fun _ => 0, (IsProj.const 0).hasCirc, (pr_secret_eq 0).ge⟩

/-- Without samples, no circuit does better. -/
theorem SolvesLPN.le_of_no_samples (h : SolvesLPN k 0 μ T ε) : ε ≤ 1 / 2 ^ k := by
  obtain ⟨solve, -, solves⟩ := h
  refine solves.trans_eq (.trans (Law.pr_congr _ fun ⟨sample, _⟩ => ?_) (pr_secret_eq (solve (0, 0))))
  rw [Subsingleton.elim sample (0, 0)]

/-- Decoding with hints has one right answer, so a large enough circuit finds it. -/
theorem exists_decodesWithHints [NeZero L] (coins : Law (Str r)) (two : 2 ≤ k₀) (rate : μ ≤ 1 / 64) :
    ∃ T, DecodesWithHints coins k k₀ L μ T := by
  classical
  let nearest (s : System L k₀) : Str k₀ := Classical.epsilon fun x => (hammingDist (s.1 *ᵥ x) s.2 : ℝ) ≤ μ * L
  refine ⟨_, fun input => nearest input.1, .table _, fun A y x balanced near => ?_⟩
  have found : nearest (A, y) = x := by_contra fun ne => by
    have near' : (hammingDist (A *ᵥ nearest (A, y)) y : ℝ) ≤ μ * L :=
      Classical.epsilon_spec (p := fun x => (hammingDist (A *ᵥ x) y : ℝ) ≤ μ * L) ⟨x, near⟩
    have far := balanced.le_hammingDist two ne
    have triangle : (hammingDist (A *ᵥ nearest (A, y)) (A *ᵥ x) : ℝ) ≤
        hammingDist (A *ᵥ nearest (A, y)) y + hammingDist (A *ᵥ x) y := by
      exact_mod_cast hammingDist_triangle_right ..
    have pos : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
    rw [Fintype.card_fin] at far
    linarith [mul_le_mul_of_nonneg_right rate pos.le]
  rw [Law.pr_eq_one _ fun _ => found]
  norm_num

/-- With no hints and no bound on the errors, no circuit can: every message is a right answer. -/
theorem not_decodesWithHints [NeZero L] (coins : Law (Str r)) (two : 2 ≤ k₀) {A : Matrix (Fin L) (Fin k₀) F2}
    (balanced : Balanced A) : ¬DecodesWithHints coins k₀ k₀ L 1 T := by
  rintro ⟨solve, -, solves⟩
  have empty : IsEmpty (Fin (k₀ - k₀)) := by rw [Nat.sub_self]; infer_instance
  let answer := ((unif (Fin (k₀ - k₀) → Fin L)).prod coins).map fun w => solve ((A, 0), isEmptyElim, w.2)
  have likely (x : Str k₀) : 1 / 2 ≤ answer.mass x := by
    refine (solves A 0 x balanced ?_).trans_eq (Law.pr_congr _ fun w => ?_)
    · rw [one_mul]
      exact_mod_cast hammingDist_le_card_fintype.trans_eq (Fintype.card_fin L)
    · exact Eq.congr_left (congrArg (fun h => solve ((A, 0), h, w.2)) (Subsingleton.elim ..))
  have total := sum_le_sum fun x (_ : x ∈ univ) => likely x
  have four : (2 : ℝ) ^ 2 ≤ 2 ^ k₀ := pow_le_pow_right₀ one_le_two two
  rw [answer.sum_mass] at total
  simp at total
  linarith

/-! ## The objects of the proof -/

/-- Every finite field has parameters. -/
theorem nonempty_params (F : Type) [Field F] [Finite F] : Nonempty (Params F) := by
  obtain ⟨n, hn, field⟩ := (eventually_large.and (Filter.eventually_ge_atTop (Nat.card F))).exists
  have := Fintype.ofFinite F
  let k₀ := 2 ^ ell n ^ 8
  have : Admissible n (max (((ell n : ℝ) ^ 8 + Nat.clog 2 (Nat.card F)) * ell n ^ 6) (logb 2 k₀ + 4 * logb 2 n))
      (unif (Fin k₀ → F)) :=
    ⟨smallBias_of_characters (P := unif _) (charFun_unif_le _) fun v =>
        le_div_self (Law.mass_nonneg ..) (by norm_num) (by norm_num),
      field.trans Nat.lt_two_pow_self.le, by simp [k₀, logb_pow], le_max_left .., le_max_right ..⟩
  exact (this.suitable hn).elim fun p _ => ⟨p⟩

/-- There are towers as in Proposition 9.8: a short code of small bias at every layer, and the identity between layers. -/
theorem exists_tower {F : Type} [Field F] [Finite F] (p : Params F) :
    ∃ T : Tower p 1 ((p.D : ℝ)⁻¹ ^ 50) p.D 0 0, ∀ j, T.dim j = p.D ^ 100 := by
  classical
  have sizes := p.sizes
  let L := p.D ^ 100 * 2 ^ p.a * (2 * 2 ^ p.g) ^ 2
  have short : L ≤ 2 ^ p.D := by
    simp only [L]
    rw [← pow_succ', ← pow_mul, show p.D ^ 100 = 2 ^ (p.ℓ * 100) by rw [p.D_eq, pow_mul], ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have : NeZero L := ⟨by have := p.D_pos; positivity⟩
  obtain ⟨A, -, zeros, -⟩ := exists_code_of_small_bias (k₀ := p.D ^ 100) (n := 0) (L := L) (ε := p.β / 2) F
    (Nat.pow_pos p.D_pos) (Nat.zero_le _) (half_pos p.β_pos) (by linarith [p.β_le]) <| by
      have : (Nat.card F : ℝ) ≤ 2 ^ p.a := by exact_mod_cast p.card_le
      simp only [L, Params.β]
      push_cast
      rw [mul_assoc _ (_ ^ 2), ← mul_pow, show (2 * 2 ^ p.g * (2⁻¹ ^ p.g / 2) : ℝ) = 1 by rw [inv_pow]; field_simp, one_pow,
        mul_one]
      gcongr
  let ν := allowedRow A ∅
  have few : #ν.support ≤ 2 ^ p.D := by
    refine le_trans (card_le_card (t := univ.image fun i => A i) fun x hx => ?_)
      (card_image_le.trans (by simpa using short))
    obtain ⟨i, -, rfl⟩ := Law.mem_support_map.1 hx
    exact mem_image_of_mem _ (mem_univ i)
  have spread {K : ℕ} (Ψ : Finset (Map F K K)) (ψ₀ U) : #(agreeing Ψ ψ₀ U) * (2 : ℝ) ^ ((0 : ℝ) * K) ≤ #Ψ := by
    rw [zero_mul, rpow_zero, mul_one]
    exact_mod_cast card_filter_le ..
  refine ⟨{ dim _ := p.D ^ 100, rows _ := {ν}, maps _ := {LinearMap.id}, list _ := ν.support, Θ _ := ⊥
            top := Set.singleton_nonempty ν
            feeds := fun _ _ ν' hν μ hμ => ?_
            onto := fun _ _ ψ hψ => mem_singleton.1 hψ ▸ Function.surjective_id
            spread := fun _ _ => ⟨singleton_nonempty _, fun ψ₀ U _ => spread _ ψ₀ U, fun ψ₀ U _ => spread _ ψ₀ U⟩
            short := fun _ _ => few
            excess := fun _ _ => by simp
            flat := fun _ _ ν' hν => hν ▸ (smallBias_allowedRow zeros (by simp)).flat p.β_pos.le
            misses := fun _ _ ν' hν => hν ▸ (Law.pr_eq_zero_iff.2 fun _ h => not_not.2 h).trans_le (by positivity)
            entropy := fun _ _ ν' hν => ?_ }, fun _ => rfl⟩
  · rw [hν, μ.bind_congr_support (g := fun _ => ν) fun ψ hψ => by rw [mem_singleton.1 (hμ hψ)]; rfl, Law.bind_const]
    rfl
  · rw [hν]
    refine (ν.entropy_map_le _).trans (ν.entropy_le_logb_card_support.trans ?_)
    exact (logb_le_iff_le_pow one_lt_two (Nat.cast_pos.2 (card_pos.2 ν.support_nonempty))).2 (by exact_mod_cast few)

end RandomShortening
