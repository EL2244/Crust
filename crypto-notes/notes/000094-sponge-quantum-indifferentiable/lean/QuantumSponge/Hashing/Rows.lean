import QuantumSponge.Hashing.Growing
import QuantumSponge.Hashing.Amplitudes

/-! # Amplitudes of the operations on records -/

noncomputable section
namespace QuantumSponge
open Matrix Finset Function Shared.Quantum
open scoped Kronecker
variable {Φ Z M Ω G Msg R K : Type} {b : ℕ}

theorem isReflection_hadamardBit : IsReflection hadamardBit := by
  have half : (((√2)⁻¹ : ℝ) : ℂ) * ((√2)⁻¹ : ℝ) = 2⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]; simp
  have bits : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
  constructor <;> ext x y
  · rcases bits x with rfl | rfl <;> rcases bits y with rfl | rfl <;> simp [hadamardBit]
  · rw [Matrix.mul_apply, show (univ : Finset Bit) = {0, 1} from rfl, sum_pair zero_ne_one]
    simp only [hadamardBit, of_apply, mul_mul_mul_comm (((√2)⁻¹ : ℝ) : ℂ) (ite _ _ _), half]
    rcases bits x with rfl | rfl <;> rcases bits y with rfl | rfl <;> norm_num [Matrix.one_apply]

theorem IsReflection.tensorPi {I : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] {U : Op K} (h : IsReflection U) :
    IsReflection (tensorPi fun _ : I => U) :=
  ⟨by rw [conjTranspose_tensorPi, h.hermitian], by rw [tensorPi_mul, h.mul_self, tensorPi_one]⟩

theorem isReflection_hadamardWord (b : ℕ) : IsReflection (hadamardWord b) := isReflection_hadamardBit.tensorPi

theorem norm_hadamardWord_sq (x y : Word b) : ‖hadamardWord b x y‖ ^ 2 = (Fintype.card (Word b) : ℝ)⁻¹ := by
  have bit (x y : Bit) : ‖hadamardBit x y‖ ^ 2 = 2⁻¹ := by
    rw [hadamardBit, of_apply]; split_ifs <;> simp
  rw [hadamardWord, tensorPi_apply, norm_prod, ← prod_pow]
  simp [bit]

variable [Fintype R] [DecidableEq R] [Add R] [Fintype K] [DecidableEq K]

theorem vecMul_readOp (U : Op K) (v : K → R) (F : R × K → ℂ) (r : R) (k : K) :
    (F ᵥ* readOp U v) (r, k) = through U (fun j k' => F (r + v j, k')) k := by
  rw [readOp, ← controlled_const]
  exact vecMul_unpack_add_pack F (fun _ => U) (fun r j => r + v j) (fun _ _ => rfl) r k

namespace Scheme
variable (C : Scheme Φ Z M Ω G Msg b) [Finite M] [Fintype Ω] [Fintype G]

/-- Apply `B` to `|r, μ⟩`, and sum `F` against the amplitudes of the outcomes that fit into `t` records. -/
def row (t : ℕ) (B : Op (R × Records M Ω G b)) (F : R → Records M Ω G b → ℂ) (r : R) (μ : Records M Ω G b) : ℂ :=
  ∑ r', ∑ μ' : C.Memory t, F r' μ' * B (r', μ') (r, μ)

variable {C} {t : ℕ} {F : R → Records M Ω G b → ℂ} {r : R} {μ : Records M Ω G b} {U : Op K} {v : K → R}

/-- An operator that reads the part of the records that `e` varies. -/
theorem row_local {B : Op (R × Records M Ω G b)} (e : K → Records M Ω G b) (inj : e.Injective) (k : K)
    (inside : ∀ r' k', B (r', e k') (r, μ) = readOp U v (r', k') (r, k)) (outside : ∀ r' μ', B (r', μ') (r, μ) ≠ 0 → ∃ k', e k' = μ')
    (fits : ∀ j k', U j k ≠ 0 → U k' j ≠ 0 → C.Fits t (e k')) : C.row t B F r μ = through U (fun j k' => F (r + v j) (e k')) k := by
  classical
  rw [← through_congr fun j k' hj hk' => ite_eq_left (e := 0) (fits j k' hj hk'),
    ← vecMul_readOp U v fun x => if C.Fits t (e x.2) then F x.1 (e x.2) else 0, vecMul, dotProduct, Fintype.sum_prod_type]
  refine sum_congr rfl fun r' _ => Eq.symm ?_
  have small {k'} (h : (if C.Fits t (e k') then F r' (e k') else 0) * readOp U v (r', k') (r, k) ≠ 0) : C.Fits t (e k') :=
    by_contra fun no => left_ne_zero_of_mul h (ite_eq_right no)
  refine sum_bij_ne_zero (fun k' _ h => ⟨e k', small h⟩) (fun _ _ _ => mem_univ _) (fun _ _ _ _ _ _ h => inj (congrArg Subtype.val h))
    (fun ⟨μ', hμ'⟩ _ h => ?_) fun k' _ h => by simp only [ite_eq_left (small h), inside]
  obtain ⟨k', rfl⟩ := outside r' μ' (right_ne_zero_of_mul h)
  exact ⟨k', mem_univ _, by simpa only [ite_eq_left hμ', inside] using h, rfl⟩

theorem row_atPath [DecidableEq M] [DecidableEq G] {p : List M} {U : Op (Word b × Option G)} {v : Word b × Option G → R}
    (fits : ∀ c, C.Fits t (update μ.1 p c, μ.2)) :
    C.row t (atPath p (readOp U v)) F r μ = through U (fun j c => F (r + v j) (update μ.1 p c, μ.2)) (μ.1 p) := by
  refine row_local (fun c => (update μ.1 p c, μ.2)) (fun _ _ e => by simpa using congrArg (·.1 p) e) (μ.1 p)
    (fun r' c => (ite_eq_left ⟨rfl, fun _ ne => update_of_ne ne _ _⟩).trans (by simp)) (fun r' μ' h => ?_) fun _ c _ _ => fits c
  obtain ⟨database, others⟩ : μ'.2 = μ.2 ∧ ∀ p', p' ≠ p → μ'.1 p' = μ.1 p' := by_contra fun no => h (ite_eq_right no)
  exact ⟨μ'.1 p, Prod.ext (eq_update_iff.2 ⟨rfl, others⟩).symm database.symm⟩

theorem row_atDatabase [DecidableEq Ω] {U : Op (Finset (Ω × Word b))} {v : Finset (Ω × Word b) → R}
    (fits : ∀ J I, U J μ.2 ≠ 0 → U I J ≠ 0 → C.Fits t (μ.1, I)) :
    C.row t (atDatabase (readOp U v)) F r μ = through U (fun J I => F (r + v J) (μ.1, I)) μ.2 :=
  row_local (μ.1, ·) (fun _ _ => congrArg Prod.snd) μ.2 (fun _ _ => ite_eq_left rfl)
    (fun _ μ' h => ⟨μ'.2, Prod.ext (by_contra fun no => h (ite_eq_right (Ne.symm no))) rfl⟩) fits

omit [DecidableEq R] in
theorem row_addConstant (fits : C.Fits t μ) (v : R) : C.row t (addConstant v) F r μ = F (r + v) μ := by
  rw [row, Fintype.sum_eq_single (r + v) fun _ ne => by simp [addConstant, ne], Fintype.sum_eq_single ⟨μ, fits⟩ fun μ' ne => ?_]
  · simp [addConstant]
  · simp [addConstant, show μ'.val ≠ μ from fun e => ne (Subtype.ext e)]

end Scheme

end QuantumSponge
