import RefutingSat.Sparse.Systems
import Shared.LinearAlgebra.GrowthTactic

/-!
# Long systems with few errors (Proposition 11.11)

Stage `i` has `2 ^ 4 ^ i` equations, and both its error exponent and the logarithm of its dimension are proportional to
`2 ^ i`. We reach the next stage by stretching many times, which lowers the error exponent a little, and then voting,
which doubles it. The parities have negligible advantage from the start, so the paper's last step is not needed.
-/

noncomputable section
namespace RefutingSat.Sparse
open Filter

/-- One formula in `2 ^ v` variables stretches by the factor `2 ^ gain v`. A gain just above `√v` is enough, which is
why the sparse formulas need an exponent above `1 / 2`. -/
def gain (v : ℕ) : ℕ := v.sqrt * Nat.log 2 v ^ 4

/-- The conclusion of Lemma 11.9, for `2 ^ v` variables and at the level `L`. -/
def Parities (v L : ℕ) : Prop := HasParities (2 ^ v) (2 ^ (v + gain v) + 2) (1 / 2 ^ gain v) L

variable {v g dim L top : ℕ} {ρ : ℝ}

/-- Each stretch multiplies the number of equations by about `2 ^ g`, and the error by at most 8. -/
theorem HasSystem.stretch_many {V : ℕ} (nonneg : 0 ≤ ρ) (start : HasSystem (2 ^ v + 2) dim ρ top)
    (parities : ∀ v' ≥ v, HasParities (2 ^ v') (2 ^ (v' + g) + 2) ρ top) (r : ℕ) (short : v + r * g ≤ V)
    (level : L + r * (6 * V + 11) ≤ top) : HasSystem (2 ^ (v + r * g) + 2) dim (8 ^ r * ρ) L := by
  induction r generalizing L with
  | zero => exact start.mono (by simp) le_rfl (by simp) (by omega)
  | succ r ih =>
    rw [Nat.succ_mul] at short level
    have worse : ρ ≤ 8 ^ r * ρ := le_mul_of_one_le_left nonneg (one_le_pow₀ (by norm_num))
    refine ((ih (L := L + (6 * V + 11)) (by omega) (by omega)).stretch (L := L)
      ((parities _ (by omega)).mono le_rfl worse (by omega)) (by omega)).mono ?_ le_rfl ?_ le_rfl
    · rw [Nat.succ_mul, add_assoc v]
    · rw [pow_succ]; linarith

/-- The system of stage `i`. Its error exponent has a reserve `2 ^ i / i`, which pays for all later stretching. -/
def Stage (i dim L : ℕ) : Prop := HasSystem (2 ^ 4 ^ i + 2) dim (1 / 2 ^ (2 ^ i + 2 ^ i / i)) L

/-- Many stretches and one vote lead to the next stage, and about square the dimension. -/
theorem next_stage : ∀ᶠ i in atTop, ∀ dim L, (∀ v ≥ 4 ^ i, Parities v (L + 16 ^ i)) → Stage i dim (L + 16 ^ i) →
    Stage (i + 1) (3 * dim ^ 2) L := by
  -- There are `2 ^ i / i ^ 3` stretches, each with the gain `2 ^ i * i ^ 4`.
  let Fits (x i : ℕ) := 0 < i ∧ x + x / i ≤ x * i ^ 4 ∧ 3 * (x * x) ≤ x / i ^ 3 * (x * i ^ 4) ∧
    (6 * (x / i ^ 3) + 4) * (i + 1) ≤ x / i ∧ 2 + x / i ^ 3 * (6 * (x * x + x / i ^ 3 * (x * i ^ 4)) + 11) ≤ x ^ 4
  have numbers : ∀ᶠ x : ℕ in atTop, Fits x (Nat.log 2 x) := by dsimp only [Fits]; growth
  have powers : Tendsto (fun i : ℕ => 2 ^ i) atTop (atTop : Filter ℕ) := by growth
  filter_upwards [powers.eventually numbers] with i fits dim L parities stage
  obtain ⟨pos, accurate, enough, reserve, level⟩ : Fits (2 ^ i) i := by rwa [Nat.log_pow one_lt_two] at fits
  rw [← Nat.mul_pow 2 2] at enough level
  rw [← pow_mul, pow_mul'] at level
  generalize 2 ^ i / i ^ 3 = r at *
  have gains (v) (large : 4 ^ i ≤ v) : 2 ^ i * i ^ 4 ≤ gain v :=
    Nat.mul_le_mul (Nat.le_sqrt.2 (Nat.mul_pow 2 2 i ▸ large)) (Nat.pow_le_pow_left
      (Nat.le_log_of_pow_le one_lt_two ((Nat.pow_le_pow_left (by omega) i).trans large)) 4)
  have stretched := HasSystem.stretch_many (L := L + 2) (g := 2 ^ i * i ^ 4) (by positivity) stage
    (fun v large => (parities v large).mono
      (Nat.add_le_add_right (Nat.pow_le_pow_right two_pos (Nat.add_le_add_left (gains v large) v)) 2)
      (inv_two_pow_le (accurate.trans (gains v large))) le_rfl) r le_rfl (by norm_num at level; omega)
  refine stretched.vote.mono (Nat.add_le_add_right (Nat.pow_le_pow_right two_pos ?_) 2) le_rfl ?_ le_rfl
  · norm_num at enough; omega
  · have paid : 2 ^ (i + 1) / (i + 1) + (6 * r + 2) ≤ 2 * (2 ^ i / i) := by
      have above := Nat.lt_mul_div_succ (2 ^ i) pos
      have below := Nat.div_mul_le_self (2 ^ (i + 1)) (i + 1)
      refine Nat.le_of_mul_le_mul_right ?_ i.succ_pos
      generalize 2 ^ (i + 1) / (i + 1) = y at *
      generalize 2 ^ i / i = x at *
      rw [pow_succ] at below
      nlinarith
    refine le_trans (le_of_eq ?_) (mul_inv_two_pow_le (c := 3 * (8 ^ r) ^ 2) (L' := (2 ^ i + 2 ^ i / i) * 2)
      (6 * r + 2) ?_ (by omega))
    · rw [pow_mul]; field_simp
    · rw [← pow_mul, pow_mul', pow_add, pow_mul]; norm_num; linarith [pow_pos (show (0 : ℝ) < 64 by norm_num) r]

/-- Start at a stage `i` where the key is the message. The logarithm of the dimension then doubles with each stage. -/
theorem all_stages : ∀ᶠ i in atTop, ∀ top, (∀ v ≥ 4 ^ i, Parities v top) → ∀ j L, L + 16 ^ (i + j) ≤ top →
    ∃ dim, 3 * dim ≤ 2 ^ (2 * 4 ^ i * 2 ^ j) ∧ Stage (i + j) dim L := by
  obtain ⟨i₀, next⟩ := eventually_atTop.1 next_stage
  filter_upwards [eventually_ge_atTop (i₀ + 1)] with i large top parities j
  induction j with
  | zero =>
    refine fun L _ => ⟨2 ^ 4 ^ i + 2, ?_, (hasSystem_self _ L).mono le_rfl le_rfl (by positivity) le_rfl⟩
    have : 2 ^ 4 ≤ 2 ^ 4 ^ i := Nat.pow_le_pow_right two_pos (Nat.le_self_pow (by omega) 4)
    rw [pow_zero, mul_one, pow_mul']
    nlinarith
  | succ j ih =>
    intro L level
    rw [← add_assoc, pow_succ] at level
    obtain ⟨dim, small, stage⟩ := ih (L + 16 ^ (i + j)) (by omega)
    refine ⟨_, ?_, next (i + j) (by omega) dim L (fun v hv =>
      (parities v ((Nat.pow_le_pow_right (by omega) (by omega)).trans hv)).mono le_rfl le_rfl (by omega)) stage⟩
    rw [pow_succ 2 j, ← mul_assoc _ _ 2, pow_mul]
    exact (le_of_eq (by ring)).trans (Nat.pow_le_pow_left small 2)

/-- **Proposition 11.11.** An error exponent `E` costs only the dimension `2 ^ (w * E)`, for as many as `2 ^ E ^ 2`
equations. Here `w` may be any fixed root of `E` and of the level. -/
theorem exists_systems (parities : ∀ c, ∀ᶠ v in atTop, Parities v (v ^ c)) (c : ℕ) :
    ∀ᶠ w in atTop, ∀ E, w ≤ E → E ≤ w ^ c → HasSystem (2 ^ E ^ 2) (2 ^ (w * E)) (1 / 2 ^ E) (w ^ c) := by
  obtain ⟨i₀, stages⟩ := eventually_atTop.1 all_stages
  obtain ⟨v₀, parities⟩ := eventually_atTop.1 (parities (c * 4 + 1))
  filter_upwards [eventually_ge_atTop v₀, eventually_ge_atTop (2 ^ (i₀ + 5))] with w above large E lower upper
  have log := Nat.le_log_of_pow_le one_lt_two large
  have pos := Nat.two_pow_pos (i₀ + 5)
  -- The first stage has `2 ^ i` about `w / 4`, and the last has `2 ^ (i + j)` about `E`.
  obtain ⟨i, hi⟩ : ∃ i, Nat.log 2 w = i + 2 := ⟨Nat.log 2 w - 2, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j, Nat.log 2 E + 1 = i + j :=
    Nat.exists_eq_add_of_le (by have := Nat.log_mono_right (b := 2) lower; omega)
  have w_ge := Nat.pow_log_le_self 2 (x := w) (by omega)
  have w_lt := Nat.lt_pow_succ_log_self one_lt_two w
  have E_ge : 2 ^ (i + j) ≤ 2 * E := by have := Nat.pow_log_le_self 2 (x := E) (by omega); rw [← hj]; omega
  have E_lt : E < 2 ^ (i + j) := hj ▸ Nat.lt_pow_succ_log_self one_lt_two E
  have eight : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right two_pos (by omega)
  have four (i) : 4 ^ i = 2 ^ i * 2 ^ i := Nat.mul_pow 2 2 i
  simp only [hi, Nat.succ_eq_add_one, pow_succ] at w_ge w_lt
  have first : w ≤ 4 ^ i := by rw [four]; nlinarith
  obtain ⟨dim, small, stage⟩ := stages i (by omega) (w ^ (c * 4 + 1))
    (fun v hv => (parities v (by omega)).mono le_rfl le_rfl (Nat.pow_le_pow_left (by omega) _)) j (w ^ c) (by
      have loss : 16 ^ (i + j) ≤ (2 * w ^ c) ^ 4 := by
        rw [show 16 = 2 ^ 4 from rfl, ← pow_mul, pow_mul']; exact Nat.pow_le_pow_left (by omega) 4
      rw [mul_pow] at loss
      rw [pow_succ, pow_mul]
      linarith [Nat.le_self_pow (show 4 ≠ 0 by omega) (w ^ c),
        Nat.mul_le_mul_left ((w ^ c) ^ 4) (show 17 ≤ w by omega)])
  refine stage.mono (Nat.le_add_right_of_le (Nat.pow_le_pow_right two_pos (by rw [four]; nlinarith)))
    (le_trans (by omega) (small.trans (Nat.pow_le_pow_right two_pos ?_)))
    (inv_two_pow_le (Nat.le_add_right_of_le E_lt.le)) le_rfl
  rw [pow_add] at E_ge
  rw [four]
  nlinarith [Nat.mul_le_mul w_ge E_ge]

end RefutingSat.Sparse
