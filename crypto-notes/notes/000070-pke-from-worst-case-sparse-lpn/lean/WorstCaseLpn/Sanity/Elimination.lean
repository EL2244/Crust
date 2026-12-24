import WorstCaseLpn.Background.Scales
import WorstCaseLpn.HardMatrix.Basic
import Shared.Cryptography.Noise.Elimination
import Shared.Cryptography.Spaces
import Shared.Probability.Concentration.CountingEvents

/-! # The assumption needs the noise

If all the equations are probably free of noise, then Gaussian elimination solves every instance in polynomial size. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Finset Matrix Noise

variable {N m k : ℕ} {μ : ℝ}

/-- Accept if the system of equations has a solution. -/
theorem elimination (rare : m * μ ≤ 1 / 4) (nonneg : 0 ≤ μ) (many : N + 2 ≤ m) :
    ∃ D : Test N m k, HasRandomCirc D ((2 * k + 27) * m ^ 5) ∧ IsWorstCaseDistinguisher μ D := by
  classical
  let dense (A : Tuples N m k) : Matrix (Fin m) (Fin N) F2 := .of fun i v => ∑ j, if A i j = v then 1 else 0
  have sides (A : Tuples N m k) (x : Str N) : dense A *ᵥ x = parities A x := by
    funext i
    simp only [dense, mulVec, dotProduct, of_apply, parities, sum_mul, ite_mul, one_mul, zero_mul]
    rw [sum_comm]
    simp
  let solve (q : Matrix (Fin m) (Fin N) F2 × Str m) : F2 := if q.1 *ᵥ generalizedInverse q.1 *ᵥ q.2 = q.2 then 1 else 0
  let test (q : Tuples N m k × Str m) : F2 := solve (dense q.1, q.2)
  have p := IsProj.id (α := Matrix (Fin m) (Fin N) F2 × Str m)
  have inverse := (hasCirc_generalizedInverse (ι := Fin m) (κ := Fin N) (n := m) ringCirc_F2
    (IsProj.op (fun x _ => x⁻¹) .id .id) (by simp) (by simp; omega)).comp_proj p.fst
  have solving := (ringCirc_F2.mulVec (p.fst.hasCirc (s := 0)) (ringCirc_F2.mulVec inverse (p.snd.hasCirc (s := 0)))).eqTest
    (p.snd.hasCirc (s := 0))
  have digits : len (Fin N) ≤ N := len_fin.trans_le (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)
  have entries : HasCirc dense _ := hasCirc_matrix fun i v => HasCirc.sum univ fun j _ =>
    (hasCirc_eq_const v).comp_proj ((IsProj.apply j).comp (IsProj.apply (δ := fun _ : Fin m => Fin k → Fin N) i))
  have q := IsProj.id (α := Tuples N m k × Str m)
  have small : HasCirc test ((2 * k + 27) * m ^ 5) := by
    refine (solving.comp ((entries.comp_proj q.fst).prodMk (q.snd.hasCirc (s := 0)))).mono ?_
    simp only [Fintype.card_fin, card_univ, len_fun, len_F2]
    have fewer : N ≤ m := by omega
    have short : len (Fin N) + 1 ≤ m := by omega
    have square : m * m ≤ m ^ 5 := (sq m).ge.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
    have line : m ≤ m ^ 5 := Nat.le_self_pow (by norm_num) m
    have cube : m * (N * (k * (len (Fin N) + 1))) ≤ k * m ^ 5 :=
      calc _ ≤ m * (m * (k * m)) := by gcongr
        _ = k * m ^ 3 := by ring
        _ ≤ _ := Nat.mul_le_mul_left k (Nat.pow_le_pow_right (by omega) (by norm_num))
    have : N * m ≤ m * m := by gcongr
    nlinarith [Nat.zero_le (k * m ^ 5)]
  have accepts (A Y) : acceptance (fun q => .pure (test q)) A Y =
      Y.pr fun y => dense A *ᵥ generalizedInverse (dense A) *ᵥ y = y :=
    Y.pr_congr (E := fun y => test (A, y) = 1) fun _ => by
      simp only [test, solve, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  refine ⟨fun q => .pure (test q), ⟨0, Nat.zero_le _, _, small.comp_proj IsProj.id.fst, fun q => (law_const (test q)).symm⟩,
    fun A => ⟨?_, fun x => ?_⟩⟩
  · rw [accepts]
    refine (Law.pr_mono _ (E' := fun y => ∃ x : Str N, y = dense A *ᵥ x) fun y fits => ⟨_, fits.symm⟩).trans
      ((Law.pr_exists_le_card_mul_const _ fun x => (pr_unif_eq _).le).trans ?_)
    have : (2 : ℝ) ^ (N + 2) ≤ 2 ^ m := pow_le_pow_right₀ one_le_two many
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [pow_add] at this
    linarith
  · have small_rate : μ ≤ 1 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      nlinarith
    have flip (i : Fin m) : ((bernoulliBits (Fin m) μ).pr fun e => e i ≠ 0) ≤ μ := by
      have := pr_noise_ne_zero (I := Fin m) (β := 1 - 2 * μ) (by nlinarith [show (1 : ℝ) ≤ m by exact_mod_cast (by omega : 1 ≤ m)])
        (by linarith) i
      rw [noise, show (1 - (1 - 2 * μ)) / 2 = μ by ring] at this
      exact this.le
    have noisy := (Law.pr_exists_le_card_mul_const _ flip).trans (by simpa using rare)
    rw [accepts]
    refine le_trans ?_ ((bernoulliBits (Fin m) μ).pr_mono (E := fun e => ¬∃ i, e i ≠ 0) fun e clean => ?_)
    · rw [Law.pr_not]
      linarith
    · obtain rfl : e = 0 := funext fun i => not_not.1 fun h => clean ⟨i, h⟩
      have : (fun i => ∑ j, x (A i j) + (0 : Str m) i) = dense A *ᵥ x := by
        rw [sides]
        funext i
        simp [parities]
      simp only [this, mulVec_mulVec, ← Matrix.mul_assoc, mul_generalizedInverse_mul]

/-- So both cases of the theorems contain problems that are easy. -/
theorem not_polynomiallyHard_without_noise (k : ℕ) :
    let P : SparseLPN := ⟨k, 2, fun _ => 0⟩
    P.ConstantNoise ∧ P.LowNoise ∧ ¬P.PolynomiallyHard := by
  refine ⟨⟨Real.goldenRatio_lt_two, 0, by norm_num, .of_forall fun _ => le_rfl⟩,
    ⟨one_lt_two, 1, one_pos, .of_forall fun N => Real.rpow_nonneg N.cast_nonneg _⟩, fun hard => ?_⟩
  obtain ⟨u, hard, large⟩ := ((hard 11).and (Filter.eventually_ge_atTop (2 * k + 27))).exists
  have rows : ⌊((2 ^ u : ℕ) : ℝ) ^ (2 : ℝ)⌋₊ = (2 ^ u) ^ 2 := by
    rw [Real.rpow_two, ← Nat.cast_pow, Nat.floor_natCast]
  have big : 2 * k + 27 ≤ 2 ^ u := large.trans Nat.lt_two_pow_self.le
  obtain ⟨D, small, solves⟩ := elimination (N := 2 ^ u) (m := ⌊((2 ^ u : ℕ) : ℝ) ^ (2 : ℝ)⌋₊) (k := k) (μ := 0) (by norm_num) le_rfl
    (by rw [rows]; nlinarith)
  refine hard ⟨D, small.mono ?_, solves⟩
  rw [rows, pow_mul' 2 11 u, ← pow_mul, pow_succ' _ 10]
  gcongr

end WorstCaseLpn
