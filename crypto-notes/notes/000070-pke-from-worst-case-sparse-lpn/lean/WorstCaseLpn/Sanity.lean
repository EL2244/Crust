import WorstCaseLpn.HardMatrix.Ordinary
import WorstCaseLpn.Sanity.Elimination
import WorstCaseLpn.Sanity.Labels
import WorstCaseLpn.Sanity.Programs
import WorstCaseLpn.Sanity.SmallCircuits
import Shared.Cryptography.Monotonic
import Shared.Cryptography.Spaces

/-! # Tests of the definitions

The assumption follows from the paper's, and from the usual one about random matrices. It is true of pure noise, and at every rate
it is true of very small circuits (`Sanity/SmallCircuits`). It is not true for free: with enough gates, one circuit solves every
instance, and without noise polynomially many are enough (`Sanity/Elimination`). Large circuits also solve the problems of Theorem 5.4
and Proposition 8.1 (`Sanity/Labels`). The counts of Section 6 are tested in `Sanity/Programs`. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Finset

variable {P : SparseLPN} {N m k S : ℕ} {μ ε : ℝ}

/-- The paper's probabilistic circuit is a uniformly chosen member of any finite family of circuits. So its assumption implies
ours. -/
theorem hard_of_families (hard : ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (family : Ω → Tuples N ⌊(N : ℝ) ^ P.σ⌋₊ P.k × Str _ → F2),
    (∀ ω, HasCirc (family ω) S) → ¬IsWorstCaseDistinguisher (P.rate N) fun input => law (family · input)) : P.Hard N S :=
  fun ⟨D, ⟨r, _, g, small, same⟩, solves⟩ =>
    hard (Str r) (fun ω input => g (input, ω)) (fun ω => small.comp_proj (IsProj.id.prodMk (.const ω))) (funext same ▸ solves :)

/-- So does the usual assumption, as the shared library states it: sparse LPN with a uniform matrix, and any advantage below
1/2. -/
theorem hard_of_random_matrix [NeZero N] (half : P.rate N ≤ 1 / 2) (small : ε < 1 / 2)
    (hard : (plantedLocal (unif (Tuples N ⌊(N : ℝ) ^ P.σ⌋₊ P.k)) (noisyXor (P.rate N))).map Prod.fst ≈[S, ε] unif _) :
    P.Hard N S := by
  simp only [plantedLocal, noisyXor, Law.pi_map, ← unif_prod_unif] at hard
  exact hard_of_distribution (𝒜 := unif _) le_rfl le_rfl half small hard

/-- At the rate 1/2 the problem is hard against every size. -/
theorem hard_at_rate_half [NeZero N] (half : P.rate N = 1 / 2) : P.Hard N S := fun ⟨D, _, solves⟩ => by
  have accepts := (solves 0).2 0
  rw [half, show rightSides (1 / 2) 0 0 = unif _ by simp [rightSides, -one_div, bernoulli_half]] at accepts
  linarith [(solves 0).1]

/-- So is its form for matrices, provided that some row has `k` ones. -/
theorem hardOnMatrices_at_rate_half (half : P.rate N = 1 / 2) {row : Str N} (sparse : hammingNorm row = P.k) :
    P.HardOnMatrices N S := fun ⟨D, _, solves⟩ => by
  obtain ⟨rejects, accepts⟩ := solves (.of fun _ => row) fun _ => sparse
  specialize accepts 0
  simp only [half, bernoulli_half, Matrix.mulVec_zero, zero_add] at accepts
  linarith

/-- With `O(N)` equations, trying all secrets is a worst-case distinguisher. So the assumption is about the cost alone. -/
theorem brute_force (nonneg : 0 ≤ μ) (rate : μ ≤ 1 / 2) (many : N + 2 ≤ 2 * m * ((1 / 2 - μ) / 2) ^ 2) :
    ∃ (D : Test N m k) (S : ℕ), HasRandomCirc D S ∧ IsWorstCaseDistinguisher μ D := by
  let Near (e : Str m) : Prop := #{i | e i = 1} ≤ m * (1 / 2 - (1 / 2 - μ) / 2)
  let test (q : Tuples N m k × Str m) : F2 := if ∃ x, Near (parities q.1 x + q.2) then 1 else 0
  have accepts (A Y) : acceptance (fun q => .pure (test q)) A Y = Y.pr fun y => ∃ x, Near (parities A x + y) :=
    Y.pr_congr (E := fun y => test (A, y) = 1) fun _ => by simp only [test, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  have ones {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) : (bernoulliBit p).pr (· = 1) = p := (mass_bernoulliBit p0 p1 1).trans (ite_eq_left rfl)
  have tail : Real.exp (-(2 * m * ((1 / 2 - μ) / 2) ^ 2)) ≤ 1 / 2 ^ (N + 2) := by
    rw [Real.exp_neg, ← one_div]
    gcongr
    calc (2 : ℝ) ^ (N + 2) ≤ Real.exp 1 ^ (N + 2) := pow_le_pow_left₀ zero_le_two Real.exp_one_gt_two.le _
      _ ≤ _ := by rw [← Real.exp_nat_mul, mul_one, Real.exp_le_exp]; exact_mod_cast many
  have uniform := Law.hoeffding_count_lower (fun _ : Fin m => bernoulliBit (1 / 2)) univ (fun _ b => b = 1) (ε := (1 / 2 - μ) / 2)
    (fun _ _ => (ones (by norm_num) (by norm_num)).ge) (by linarith)
  have noisy := Law.hoeffding_count_upper (fun _ : Fin m => bernoulliBit μ) univ (fun _ b => b = 1) (ε := (1 / 2 - μ) / 2)
    (fun _ _ => (ones nonneg (by linarith)).le) (by linarith)
  rw [card_univ, Fintype.card_fin] at uniform noisy
  refine ⟨fun q => .pure (test q), _,
    ⟨0, Nat.zero_le _, _, (HasCirc.table test).comp_proj IsProj.id.fst, fun q => (law_const (test q)).symm⟩,
    fun A => ⟨?_, fun x => ?_⟩⟩
  · have each (x : Str N) : ((unif (Str m)).pr fun y => Near (parities A x + y)) ≤ 1 / 2 ^ (N + 2) := by
      rw [pr_unif_comp (law_add_left _) Near, ← bernoulli_half]
      exact uniform.trans tail
    rw [accepts]
    refine (Law.pr_exists_le_card_mul_const _ each).trans_eq ?_
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    field_simp
    norm_num
  · have far : (bernoulliBits (Fin m) μ).pr (¬Near ·) ≤ 1 / 2 ^ 2 :=
      le_trans (Law.pr_mono _ fun e far => by linarith [not_le.1 far]) ((noisy.trans tail).trans
        (one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ one_le_two (by omega))))
    rw [Law.pr_not] at far
    rw [accepts]
    refine le_trans (by linarith) ((bernoulliBits (Fin m) μ).pr_mono (E := Near) fun e near => ⟨x, ?_⟩)
    exact (congrArg Near (LinearBits.add_add_cancel_left (parities A x) e)).mpr near

/-- So the running example is easy for large circuits, in both forms. -/
theorem running_example_fails : ∀ᶠ N : ℕ in Filter.atTop, ∃ S, ¬SparseLPN.Hard ⟨4, 1.62, fun _ => 1 / 10⟩ N S ∧
    ¬SparseLPN.HardOnMatrices ⟨4, 1.62, fun _ => 1 / 10⟩ N S := by
  filter_upwards [show ∀ᶠ N : ℕ in Filter.atTop, 13 * (N + 3 : ℝ) ≤ (N : ℝ) ^ (1.62 : ℝ) by growth, Filter.eventually_ge_atTop 52]
    with N many large
  obtain ⟨D, S, small, solves⟩ := brute_force (N := N) (m := ⌊(N : ℝ) ^ (1.62 : ℝ)⌋₊) (k := 4) (μ := 1 / 10) (by norm_num)
    (by norm_num) (by linarith [Nat.lt_floor_add_one ((N : ℝ) ^ (1.62 : ℝ)), N.cast_nonneg (α := ℝ)])
  have more : S ≤ N ^ 6 * (S + 1) := S.le_succ.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  exact ⟨N ^ 6 * (S + 1), fun hard => hard ⟨D, small.mono more, solves⟩,
    fun hard => hard_of_worst_matrix large S.succ_pos hard le_rfl ⟨D, small.mono S.le_succ, solves⟩⟩

/-- Both cases occur. The running example is in `headline`, and this is the example of Section 4. -/
theorem lowNoise_example : SparseLPN.LowNoise ⟨3, 1.1, fun N => (N : ℝ) ^ (-0.01 : ℝ)⟩ :=
  ⟨show (1 : ℝ) < 1.1 by norm_num, 0.01, by norm_num, .of_forall fun _ => le_rfl⟩

end WorstCaseLpn
