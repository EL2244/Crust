import QuantumSponge.Worlds.Reading
import Shared.Quantum.Compressed.Cells

/-! # Amplitudes of "unpack, add, pack"

The operators of this folder are compared row by row: a function `F` of the output is summed against the amplitudes, `F ᵥ* A`. -/

noncomputable section
namespace QuantumSponge
open Matrix Finset Shared.Quantum
open scoped Kronecker
variable {Q K K' ρ : Type} [Fintype K] [Fintype K']

theorem vecMul_basisMap [DecidableEq K] (F : K → ℂ) (f : Q → K) (x : Q) : (F ᵥ* basisMap f) x = F (f x) := by
  simp [vecMul, dotProduct, basisMap_apply]

omit [Fintype K'] in
theorem vecMul_controlled [Fintype Q] [DecidableEq Q] (F : Q × K → ℂ) (U : Q → Matrix K K' ℂ) (x : Q × K') :
    (F ᵥ* controlled U) x = ∑ k, F (x.1, k) * U x.1 k x.2 := by
  rw [vecMul, dotProduct, Fintype.sum_prod_type, sum_comm]
  simp [controlled_apply]

/-- Starting from `k`, apply `U` to reach `j` and again to reach `k'`, and sum `F j k'` against the amplitudes. -/
def through (U : Op K) (F : K → K → ℂ) (k : K) : ℂ := ∑ j, (∑ k', F j k' * U k' j) * U j k

theorem vecMul_unpack_add_pack [Fintype Q] [DecidableEq Q] [DecidableEq K] (F : Q × K → ℂ) (U : Q → Op K) (add : Q → K → Q)
    (same : ∀ q j, U (add q j) = U q) (q : Q) (k : K) :
    (F ᵥ* (controlled U * basisMap (fun x : Q × K => (add x.1 x.2, x.2)) * controlled U)) (q, k) =
      through (U q) (fun j k' => F (add q j, k')) k := by
  simp only [← vecMul_vecMul, vecMul_controlled, vecMul_basisMap, same, through]

variable {U V : Op K} {F F' : K → K → ℂ} {k : K}

theorem through_congr (h : ∀ j k', U j k ≠ 0 → U k' j ≠ 0 → F j k' = F' j k') : through U F k = through U F' k := by
  refine sum_congr rfl fun j _ => mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun hj => ?_)
  exact sum_congr rfl fun k' _ => mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 (h j k' hj))

theorem KeepsKey.through {key : K → ρ} {U : ρ → Op K} (h : KeepsKey key U) (F : ρ → K → K → ℂ) (k : K) :
    through (switch key U) (fun j => F (key j) j) k = through (U (key k)) (F (key k)) k := by
  refine sum_congr rfl fun j _ => mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun hj => ?_)
  simp only [switch, of_apply, h j k hj]

@[simp] theorem through_one [DecidableEq K] : through 1 F k = F k k := by simp [through, Matrix.one_apply]

theorem through_mul (c : ℂ) : through U (fun j k' => c * F j k') k = c * through U F k := by
  simp only [through, mul_assoc, ← mul_sum]

/-- `U` acts as `U'` on the part of the memory that `e` varies. -/
theorem through_local {U' : Op K'} (e : K' → K) (h : ∀ (F : K → ℂ) c, ∑ k, F k * U k (e c) = ∑ c', F (e c') * U' c' c) (c : K') :
    through U F (e c) = through U' (fun j c' => F (e j) (e c')) c := by
  simp only [through, h]

theorem through_kronecker_one [DecidableEq K'] (F : K × K' → K × K' → ℂ) (x : K × K') :
    through (U ⊗ₖ 1) F x = through U (fun j k' => F (j, x.2) (k', x.2)) x.1 :=
  through_local (·, x.2) (fun _ _ => by simp [Fintype.sum_prod_type, Matrix.one_apply]) x.1

theorem through_one_kronecker [DecidableEq K'] (F : K' × K → K' × K → ℂ) (x : K' × K) :
    through (1 ⊗ₖ U) F x = through U (fun j k' => F (x.1, j) (x.1, k')) x.2 :=
  through_local (x.1, ·) (fun _ _ => by rw [Fintype.sum_prod_type, sum_comm]; simp [Matrix.one_apply]) x.2

theorem through_onCell [Fintype Q] [DecidableEq Q] [DecidableEq K] (p : Q) (F : (Q → K) → (Q → K) → ℂ) (g : Q → K) :
    through (onCell p U) F g = through U (fun j k' => F (Function.update g p j) (Function.update g p k')) (g p) := by
  have row (F : (Q → K) → ℂ) (c : K) : ∑ k, F k * onCell p U k (Function.update g p c) = ∑ c', F (Function.update g p c') * U c' c := by
    have := congrArg star (onCell_mulVec_update p Uᴴ (star F) g c)
    rw [← conjTranspose_onCell] at this
    simpa [mulVec, dotProduct, mul_comm] using this
  rw [← through_local (Function.update g p) row, Function.update_eq_self]

/-- A register that is only read, in the basis of `B`, acts as the constant `y` on the component `y` in that basis. -/
theorem through_basis [DecidableEq K'] {B : Op K'} (hB : B * B = 1) (y : K') (F : K' × K → K → ℂ) (x : K' × K) :
    through (B ⊗ₖ U) (fun j k' => B y k'.1 * F j k'.2) x = B y x.1 * through U (fun j => F (y, j)) x.2 := by
  have inner (j : K' × K) : ∑ k' : K' × K, B y k'.1 * F j k'.2 * (B ⊗ₖ U) k' j = (B * B) y j.1 * ∑ k', F j k' * U k' j.2 := by
    rw [Matrix.mul_apply, sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  simp only [through, inner, hB]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single y fun _ ne => by simp [one_apply_ne ne.symm], mul_sum]
  exact sum_congr rfl fun _ _ => by rw [one_apply_eq, one_mul]; exact mul_left_comm _ _ _

end QuantumSponge
