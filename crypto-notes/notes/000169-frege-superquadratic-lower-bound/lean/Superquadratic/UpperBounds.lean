import Superquadratic.Tautologies
import Superquadratic.UpperBounds.Abbreviations
import Superquadratic.UpperBounds.Encoding
import Superquadratic.UpperBounds.ExtendedSound
import Superquadratic.UpperBounds.Language
import Superquadratic.UpperBounds.Refutation
/-!
# Abbreviations make the tautologies easy (Section 5)

`UpperBounds/Refutation.lean` carries out the paper's sketch, with each name already replaced by its formula. This gives
a Frege proof with nearly linearly many lines. Their size is polynomial, because the selections are nested no deeper than the
cylinder is high. The extended Frege proof is obtained from it by putting names back, as in any proof with few lines.
-/
namespace Superquadratic
open ProofSystems.Frege Filter
attribute [local irreducible] tseitin

namespace UpperBounds
section
variable [Parameters] (pos : 0 < μ) {k : ℕ} (hk : 102 ≤ k)

theorem over_τ : τ.Over [.not, .and, .or] := by rw [τ]; exact over_tseitin constraints_ne_nil

theorem le_log_size_τ : 7 * μ ≤ Nat.log 2 τ.size := Nat.le_log_of_pow_le one_lt_two (N_eq_two_pow ▸ N_le_size_τ)

include pos in
theorem le_log_pow (c : ℕ) : c ≤ Nat.log 2 τ.size ^ c := (Nat.lt_pow_self (by have := le_log_size_τ; omega)).le

include pos in
theorem linear_le_log_cube : 6 * Nat.log 2 τ.size + 9 ≤ Nat.log 2 τ.size ^ 3 := by
  have large : 7 ≤ Nat.log 2 τ.size := by have := le_log_size_τ; omega
  have := Nat.mul_le_mul_right (Nat.log 2 τ.size) (Nat.pow_le_pow_left large 2)
  rw [pow_succ]; omega

include pos hk in
theorem linear_le_log_pow : 6 * Nat.log 2 τ.size + 9 ≤ Nat.log 2 τ.size ^ k :=
  (linear_le_log_cube pos).trans (Nat.pow_le_pow_right (by have := le_log_size_τ; omega) (by omega))

/-- A polylogarithmic breadth, and atoms that are large enough for the records below row y. -/
@[reducible] def budget (y : ℕ) : Budget where
  ruleSize := k
  breadth := Nat.log 2 τ.size ^ k
  atomSize := (τ.size ^ k) ^ 107 ^ y
  le_ruleSize := hk
  ruleSize_le := le_log_pow pos k
  breadth_le := (Nat.pow_le_pow_left (Nat.log_le_self 2 _) k).trans (Nat.le_self_pow (by positivity) _)

theorem size_τ_lt_atomSize (y : ℕ) : τ.size < (budget pos hk y).atomSize :=
  calc τ.size = τ.size ^ 1 := (pow_one _).symm
    _ < τ.size ^ k := Nat.pow_lt_pow_right (by have := le_log_size_τ.trans (Nat.log_le_self 2 _); omega) (by omega)
    _ ≤ _ := Nat.le_self_pow (by positivity) _

theorem memoriesFit (y : ℕ) : @MemoriesFit _ (budget pos hk y) :=
  letI := budget pos hk y
  ⟨le_trans (by have := le_log_size_τ; omega) (linear_le_log_pow pos hk),
    (N_eq_two_pow ▸ N_le_size_τ).trans (size_τ_lt_atomSize pos hk y).le⟩

include pos hk

/-- Each selection raises the size of a record to a constant power. -/
theorem size_record_le (y : ℕ) (x c part i) : (record y x c part i).size ≤ (τ.size ^ k) ^ 107 ^ (y + 1) := by
  rw [pow_succ 107, pow_mul]
  induction y generalizing c part i with
  | zero =>
    let _ := budget pos hk 0
    have := memoriesFit pos hk 0
    exact ((sized_bottomRecord c part i).mono (d' := 107)).size_le
  | succ y ih =>
    let _ := budget pos hk (y + 1)
    have := memoriesFit pos hk (y + 1)
    have named : Named (record y x) := fun c part i => ⟨(ih c part i).trans_eq (by rw [pow_one, ← pow_mul _ _ 107]; rfl)⟩
    exact (named.sized_recordAbove c part i).size_le

/-- τ has a proof with nearly linearly many lines of polynomial size. Neither k nor d has to depend on b. -/
theorem provable_τ (large : width + H + rowsSize width H (tableColumn w) + 2 ≤ k) {d : ℕ}
    (hd : k * 107 ^ (H + 1) * (100 * H + 3006) ≤ d) : Provable k (τ.size ^ d) (nearlyLinear d τ) τ := by
  let _ := budget pos hk (H + 1)
  have := memoriesFit pos hk (H + 1)
  have log := le_log_size_τ
  have size := size_τ_lt_atomSize pos hk (H + 1)
  have small {C} (hC : C ∈ constraints) : C.size ≤ breadth :=
    calc C.size ≤ (Nat.log 2 τ.size ^ 3) ^ 33 :=
          (size_constraint_le hC).trans (Nat.pow_le_pow_left (le_trans (by omega) (linear_le_log_cube pos)) _)
      _ ≤ Nat.log 2 τ.size ^ k := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have knows : Knows 100 (denying constraints) := fun C hC =>
    derives_constraint hC (small hC) (nesting_τ_le.trans (le_trans (by omega) (linear_le_log_pow pos hk))) size
  have named y (hy : y ≤ H) x : Named (record y x) := fun c part i => ⟨(size_record_le pos hk y x c part i).trans <|
    (Nat.pow_le_pow_right (Nat.pow_pos τ.size_pos) (Nat.pow_le_pow_right (by omega) (by omega))).trans (pow_one _).ge⟩
  have refuted := knows.refutation named (le_trans (by omega) (le_log_pow pos k)) (le_trans (by omega) (le_log_pow pos k))
    (show _ ≤ k by omega)
  refine (provable_tseitin refuted size).mono ?_ (Nat.mul_le_mul N_le_size_τ ?_)
  · show ((τ.size ^ k) ^ _) ^ _ ≤ _
    rw [← pow_mul τ.size, ← pow_mul τ.size]
    exact Nat.pow_le_pow_right τ.size_pos hd
  · show (Nat.log 2 τ.size ^ k) ^ _ ≤ _
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega)
      (le_trans (Nat.mul_le_mul (Nat.le_mul_of_pos_right k (by positivity)) (by omega)) hd)

end

theorem μ_pos_family {κ : ℕ} (hκ : 0 < κ) (b : ℕ) : 0 < @μ ⟨κ, max 1 b⟩ :=
  Nat.mul_pos (Nat.mul_pos two_pos (le_max_left 1 b)) hκ

theorem provable_family {κ : ℕ} (hκ : 0 < κ) :
    ∃ k d, ∀ n, Provable k ((family κ n).size ^ d) (nearlyLinear d (family κ n)) (family κ n) := by
  obtain ⟨k, hk⟩ : ∃ k, letI : Parameters := ⟨κ, 0⟩; width + H + rowsSize width H (tableColumn w) + 2 ≤ k := ⟨_, le_rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, letI : Parameters := ⟨κ, 0⟩; (k + 102) * 107 ^ (H + 1) * (100 * H + 3006) ≤ d := ⟨_, le_rfl⟩
  exact ⟨k + 102, d, fun n => @provable_τ ⟨κ, _⟩ (μ_pos_family hκ _) _ (Nat.le_add_left ..) (Nat.le_add_right_of_le hk) d hd⟩

theorem over_family (κ n : ℕ) : (family κ n).Over [.not, .and, .or] := @over_τ ⟨κ, _⟩

theorem over_family_of_complete {F : System} {basis} (hF : F.Complete basis) (and_mem : .and ∈ basis) (κ n : ℕ) :
    (family κ n).Over basis :=
  (over_family κ n).mono (by simp [hF.not_mem, hF.or_mem, and_mem])

/-- A constant factor is less than a power of the logarithm. -/
theorem mul_nearlyLinear_le {κ : ℕ} (hκ : 0 < κ) (n c d : ℕ) :
    c * nearlyLinear d (family κ n) ≤ nearlyLinear (c + d) (family κ n) := by
  rw [nearlyLinear, nearlyLinear, mul_left_comm, pow_add]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (@le_log_pow ⟨κ, _⟩ (μ_pos_family hκ _) c))

theorem nearlyLinear_mono {κ d d' : ℕ} (hκ : 0 < κ) (n : ℕ) (h : d ≤ d') :
    nearlyLinear d (family κ n) ≤ nearlyLinear d' (family κ n) :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ((@le_log_pow ⟨κ, _⟩ (μ_pos_family hκ _) 1).trans_eq (pow_one _)) h)

theorem nearlyLinear_le_pow (d : ℕ) (A : Formula ℕ) : nearlyLinear d A ≤ A.size ^ (d + 1) :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.log_le_self 2 _) d)).trans (pow_succ' ..).ge

end UpperBounds
open UpperBounds

/-- **Section 5.** Frege proofs of polynomial size, with nearly linearly many lines. -/
theorem polynomial_proofs : PolynomialProofs := by
  intro κ hκ F basis hF and_mem
  obtain ⟨k, d, provable⟩ := provable_family hκ
  obtain ⟨c, imitates⟩ := exists_imitates ⟨basis, hF, and_mem⟩ k
  refine ⟨c * c + d + 1 + d, .of_forall fun n => ?_⟩
  obtain ⟨lines, proof, length, size⟩ := imitates.proof (over_family κ n) (provable n)
  obtain ⟨lines', proof, within, smaller, same⟩ := proof_within hF (over_family_of_complete hF and_mem κ n) proof
  refine ⟨lines', proof, within, smaller.trans (size.trans ?_), same.trans_le (length.trans ?_)⟩
  · rw [mul_mul_mul_comm, ← mul_assoc, pow_add _ _ d]
    exact Nat.mul_le_mul_right _ ((mul_nearlyLinear_le hκ ..).trans (nearlyLinear_le_pow ..))
  · exact (mul_nearlyLinear_le hκ ..).trans (nearlyLinear_mono hκ n (by have := Nat.le_mul_self c; omega))

/-- **Section 5.** Extended Frege proofs of nearly linear size. -/
theorem nearly_linear_extended_proofs : NearlyLinearExtendedProofs := by
  intro κ hκ F basis hF and_mem
  obtain ⟨k, d, provable⟩ := provable_family hκ
  obtain ⟨c, abbreviate⟩ := exists_extendedProof ⟨basis, hF, and_mem⟩ k
  refine ⟨c * 2 + (d + 3), .of_forall fun n => ?_⟩
  obtain ⟨lines, proof, size⟩ := abbreviate (over_family κ n) (provable n)
  have shallow : nesting (family κ n) ≤ Nat.log 2 (family κ n).size + 4 := @nesting_τ_le ⟨κ, _⟩
  have cube : 6 * Nat.log 2 (family κ n).size + 9 ≤ Nat.log 2 (family κ n).size ^ 3 :=
    @linear_le_log_cube ⟨κ, _⟩ (μ_pos_family hκ _)
  have unfolding : (family κ n).size * (nesting (family κ n) + 1) ≤ nearlyLinear (d + 3) (family κ n) :=
    le_trans (Nat.mul_le_mul_left _ (by omega)) (nearlyLinear_mono hκ n (Nat.le_add_left 3 d))
  have := nearlyLinear_mono hκ n (Nat.le_add_right d 3)
  obtain ⟨lines', proof, within, smaller⟩ :=
    extendedProof_within hF and_mem (over_family_of_complete hF and_mem κ n) proof
  refine ⟨lines', proof, within, smaller.trans (size.trans (le_trans ?_ (mul_nearlyLinear_le hκ ..)))⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul_left c (by omega)

end Superquadratic
