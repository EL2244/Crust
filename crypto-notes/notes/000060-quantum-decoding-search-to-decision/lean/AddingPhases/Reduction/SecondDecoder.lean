import AddingPhases.Reduction.Copies
import AddingPhases.Reduction.Gap
import AddingPhases.Reduction.ReadOut
import Shared.LinearAlgebra.Estimates
import Shared.LinearAlgebra.Numerical

/-!
# The second decoder: single passes

A single pass finds `e` with probability about `δ²`, so `1 / v` independent passes are likely to find it.

The paper recognizes `e` among the outcomes by its weight and its syndrome. Here an outcome is kept if the workspace is clean. By
Lemma 4.1 the gap is nearly a multiple of `χ`, so a clean workspace hardly ever comes with another outcome than `e`.
-/

noncomputable section
namespace AddingPhases
open Complexity Cryptography Matrix Finset Cube

variable {n r c t L : ℕ} {e : Str n} {ε : ℝ}

/-! ## One pass -/

section OnePass
variable [NeZero c] (D : Test n r) (H : Matrix (Fin (r + c)) (Fin n) F2)

/-- The mean square of `G(x) - χ(x) δ` over all `x`. -/
def noise (e : Str n) : ℝ := (unif (Str n)).ex fun x => deviation D e H x ^ 2

/-- After one pass, the outcome `e` has the amplitude `δ` and the others have none, apart from the Fourier coefficients of the
deviation. -/
theorem mass_readOut_gap (e : Str n) {y : Str n} (hy : y ≠ 0) :
    (readOut fun x => gap D (H, H *ᵥ e) x).mass y = ((if y = e then edge D e else 0) + coeffAt (deviation D e H) y) ^ 2 := by
  have signal : coeffAt (fun x => bitSign (x ⬝ᵥ e) * edge D e) y = if y = e then edge D e else 0 := by
    simpa [dotProduct_comm e, mul_comm] using coeffAt_sum_mul_bitSign (fun y => if y = e then edge D e else 0) y
  rw [mass_readOut (fun x => by simpa using abs_gap_le_one D _ x) hy, norm_amplitude_sq, ← signal, ← coeffAt_add]
  simp [deviation, coeffAt]

/-- A single pass finds `e` with probability about `δ²`. -/
theorem single_pass_finds (he : e ≠ 0) :
    9 / 10 * edge D e ^ 2 - 9 * noise D H e ≤ (readOut fun x => gap D (H, H *ᵥ e) x).mass e := by
  have small : coeffAt (deviation D e H) e ^ 2 ≤ noise D H e :=
    (single_le_sum (fun y _ => sq_nonneg (coeffAt (deviation D e H) y)) (mem_univ e)).trans_eq (parseval_coeffAt _)
  rw [mass_readOut_gap D H e he, ite_eq_left rfl]
  linarith [sq_nonneg (edge D e + 10 * coeffAt (deviation D e H) e)]

/-- It hardly ever returns another nonzero vector. -/
theorem single_pass_rarely_errs (e : Str n) :
    (readOut fun x => gap D (H, H *ᵥ e) x).pr (fun y => y ≠ 0 ∧ y ≠ e) ≤ noise D H e := by
  rw [noise, ← parseval_coeffAt, Law.pr_eq_sum, sum_filter]
  refine sum_le_sum fun y _ => ?_
  split_ifs with hy
  · rw [mass_readOut_gap D H e hy.1, ite_eq_right hy.2, zero_add]
  · exact sq_nonneg _

end OnePass

/-! ## Many passes -/

/-- The bitwise OR of independent samples is `e` if one of them is `e` and the rest are `e` or zero. -/
theorem le_mass_bitwise_or (ν : Law (Str n)) (e : Str n) (m : ℕ) :
    1 - (1 - ν.mass e) ^ m - m * ν.pr (fun y => y ≠ 0 ∧ y ≠ e) ≤
      ((ν.iid (Fin m)).map fun y i => anyBit fun j => y j i).mass e := by
  have never : (ν.iid (Fin m)).pr (fun y => ∀ j, y j ≠ e) = (1 - ν.mass e) ^ m := by
    rw [Law.pr_iid_forall ν (· ≠ e), Law.pr_not, Fintype.card_fin, Law.mass_def]
  have stray : (ν.iid (Fin m)).pr (fun y => ∃ j, y j ≠ 0 ∧ y j ≠ e) ≤ m * ν.pr fun y => y ≠ 0 ∧ y ≠ e := by
    simpa only [Fintype.card_fin] using Law.pr_exists_le_card_mul_const _ fun j : Fin m =>
      (Law.pr_pi_apply (fun _ => ν) j fun y => y ≠ 0 ∧ y ≠ e).le
  have failure (y : Fin m → Str n) (wrong : ¬(fun i => anyBit fun j => y j i) = e) :
      (∀ j, y j ≠ e) ∨ ∃ j, y j ≠ 0 ∧ y j ≠ e := by
    contrapose! wrong
    obtain ⟨⟨j, found⟩, rest⟩ := wrong
    funext i
    have zero : (fun j => y j i) = 0 ↔ e i = 0 :=
      ⟨fun h => found ▸ congrFun h j, fun h => funext fun k => by by_cases hk : y k = 0 <;> [simp [hk]; simp [rest k hk, h]]⟩
    simp only [anyBit, zero]
    exact (by decide : ∀ b : F2, (if b = 0 then 0 else 1) = b) (e i)
  have union := (ν.iid (Fin m)).pr_le_add failure
  rw [Law.pr_not] at union
  rw [Law.mass_map]
  linarith

/-- If `m` trials have an expected number of successes of nearly 9/10, then they all fail less than half of the time. -/
theorem all_trials_fail_le {p z : ℝ} {m : ℕ} (nonneg : 0 ≤ p) (le_one : p ≤ 1) (hz : 0 ≤ z) (expected : 9 / 10 - z ≤ m * p) :
    (1 - p) ^ m ≤ 41 / 100 + z := by
  have at_most_one : Real.exp (-(m * p)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have shifted : Real.exp (-(m * p)) * (-z + 1) ≤ 41 / 100 :=
    calc _ ≤ Real.exp (-(m * p)) * Real.exp (-z) := by gcongr; exact Real.add_one_le_exp _
      _ ≤ Real.exp (-(9 / 10)) := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      _ ≤ 41 / 100 := by numerical
  linarith [Real.one_sub_pow_le_exp_neg_mul le_one m, mul_le_of_le_one_left hz at_most_one]

/-- The success probability of at least `1 / v` single passes, for one matrix `H`. -/
theorem singlePasses_on_one_matrix [NeZero c] (μ : Law (Test n r)) (he : e ≠ 0) (H : Matrix (Fin (r + c)) (Fin n) F2) {m : ℕ}
    (many : 1 ≤ m * μ.ex (edge · e ^ 2)) :
    59 / 100 - 10 * (m * μ.ex (noise · H e)) ≤ (μ.iid (Fin m)).ex fun D => (singlePasses D (H, H *ᵥ e)).mass e := by
  let ν := μ.bind fun D => readOut fun x => gap D (H, H *ᵥ e) x
  have independent : ((μ.iid (Fin m)).ex fun D => (singlePasses D (H, H *ᵥ e)).mass e) =
      ((ν.iid (Fin m)).map fun y i => anyBit fun j => y j i).mass e := by
    simp only [ν, Law.iid, Law.pi_bind]
    rfl
  have finds : 9 / 10 * μ.ex (edge · e ^ 2) - 9 * μ.ex (noise · H e) ≤ ν.mass e := by
    simpa only [Law.ex_sub, Law.ex_const_mul, ν, Law.mass_bind] using μ.ex_mono fun D => single_pass_finds D H he
  have errs : ν.pr (fun y => y ≠ 0 ∧ y ≠ e) ≤ μ.ex (noise · H e) := μ.ex_mono fun D => single_pass_rarely_errs D H e
  have nonneg : 0 ≤ μ.ex (noise · H e) := μ.ex_nonneg _ fun _ => Law.ex_nonneg _ _ fun _ => sq_nonneg _
  have missed : (1 - ν.mass e) ^ m ≤ 41 / 100 + 9 * (m * μ.ex (noise · H e)) :=
    all_trials_fail_le (ν.mass_nonneg e) (ν.mass_le_one e) (by positivity)
      (by linarith [mul_le_mul_of_nonneg_left finds m.cast_nonneg])
  linarith [le_mass_bitwise_or ν e m, mul_le_mul_of_nonneg_left errs m.cast_nonneg]

/-- The spare checks make the noise of all the copies together negligible. -/
theorem Scale.total_noise_le (h : Scale ε L) : ⌈2 * L / ε⌉₊ * (1 / 2 ^ (2 * L) : ℝ) ≤ 1 / 256 := by
  have pos := h.pos
  have linear : (L + 1 : ℝ) ≤ 2 ^ L := by exact_mod_cast Nat.lt_two_pow_self
  calc _ = ⌈2 * L / ε⌉₊ * (1 / 2 ^ L : ℝ) / 2 ^ L := by rw [two_mul L, pow_add]; field_simp
    _ ≤ (2 * L / ε + 1) * (ε / 512) / 2 ^ L := div_le_div_of_nonneg_right
        (mul_le_mul (Nat.ceil_lt_add_one (by positivity)).le h.inv_pow_le (by positivity) (by positivity)) (by positivity)
    _ = (2 * L + ε) / 512 / 2 ^ L := by field_simp
    _ ≤ 1 / 256 := (div_le_iff₀ (by positivity)).2 (by linarith [h.small])

/-- **If the advantage varies widely from copy to copy, then `⌈2L / ε⌉` single passes decode.** -/
theorem second_decoder [NeZero (2 * L)] (h : Scale ε L) (ht : 1 ≤ t) (htn : t ≤ n) (𝒟 : Law (Test n r))
    (hv : ε / (2 * L) < spread t 𝒟) :
    1 / 2 < success t (withCopies 𝒟 (singlePasses (m := ⌈2 * L / ε⌉₊) (c := 2 * L))) := by
  have pos := h.pos
  have L_pos : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.lt_of_lt_of_le (by norm_num) h.nineteen_le)
  refine lt_of_lt_of_le (b := 55 / 100) (by norm_num) (le_success ht htn fun e weight he => ?_)
  have many : 1 ≤ ⌈2 * L / ε⌉₊ * (copy 𝒟).ex (edge · e ^ 2) :=
    calc 1 = 2 * L / ε * (ε / (2 * L)) := by field_simp
      _ ≤ ⌈2 * L / ε⌉₊ * spread t 𝒟 := mul_le_mul (Nat.le_ceil _) hv.le (by positivity) (Nat.cast_nonneg _)
      _ = _ := by rw [ex_copy_edge weight 𝒟 (· ^ 2), spread]
  have representative :
      ((unif (Matrix (Fin (r + 2 * L)) (Fin n) F2)).ex fun H => (copy 𝒟).ex (noise · H e)) ≤ 1 / 2 ^ (2 * L) := by
    simp only [noise, Law.ex_comm (unif (Matrix (Fin (r + 2 * L)) (Fin n) F2))]
    exact Law.ex_le_const _ fun D => Law.ex_le_const _ (one_matrix_stands_for_all D e)
  refine le_trans ?_ (Law.ex_mono _ fun H => singlePasses_on_one_matrix (copy 𝒟) he H many)
  simp only [Law.ex_sub, Law.ex_const_mul, Law.ex_const]
  linarith [h.total_noise_le, mul_le_mul_of_nonneg_left representative (Nat.cast_nonneg ⌈2 * L / ε⌉₊)]

end AddingPhases
