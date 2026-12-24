import SearchToDecision.Codes.Monomial
import Shared.LinearAlgebra.Blocks

/-!
# The operator `T`

A *step* adds a uniform matrix `d v` of rank at most one to the generator matrix, and so takes a code to a random neighbor.
The operator `T m` averages a function over `m` steps (Section 6.2).
-/

noncomputable section
namespace SearchToDecision
open Matrix
open Fintype (card)

variable {F ρ ι : Type} [Field F] [Fintype F] [Fintype ρ] [Fintype ι]

theorem mean_fromRows {ρ' : Type} [Fintype ρ'] (f : Matrix (ρ ⊕ ρ') ι F → ℝ) :
    𝔼 Y, f Y = 𝔼 A : Matrix ρ ι F, 𝔼 B : Matrix ρ' ι F, f (fromRows A B) := by
  rw [← mean_surjective (fun p : Matrix ρ ι F × Matrix ρ' ι F => fromRows p.1 p.2) (fun _ _ => (fromRows_add ..).symm)
    fun Y => ⟨(_, _), fromRows_toRows Y⟩, ex_unif_pair]

theorem mean_fromCols {ι' : Type} [Fintype ι'] (f : Matrix ρ (ι ⊕ ι') F → ℝ) :
    𝔼 Y, f Y = 𝔼 A : Matrix ρ ι F, 𝔼 B : Matrix ρ ι' F, f (fromCols A B) := by
  rw [← mean_surjective (fun p : Matrix ρ ι F × Matrix ρ ι' F => fromCols p.1 p.2) (fun _ _ => (fromCols_add ..).symm)
    fun Y => ⟨(_, _), fromCols_toCols Y⟩, ex_unif_pair]

/-- The mean of `f` after `m` steps from `Y`. -/
def T (m : ℕ) (f : Matrix ρ ι F → ℝ) (Y : Matrix ρ ι F) : ℝ :=
  𝔼 D : Matrix ρ (Fin m) F, 𝔼 B : Matrix (Fin m) ι F, f (Y + D * B)

variable (m m' : ℕ) (f g : Matrix ρ ι F → ℝ) (Y : Matrix ρ ι F)

/-- The steps may be indexed by any finite type. -/
theorem T_card (E : Type) [Fintype E] : T (card E) f Y = 𝔼 D : Matrix ρ E F, 𝔼 B : Matrix E ι F, f (Y + D * B) := by
  let e := Fintype.equivFin E
  rw [T, ← ex_unif_equiv (reindex (.refl ρ) e)]
  refine Law.ex_congr _ fun D => ?_
  rw [← ex_unif_equiv (reindex e (.refl ι))]
  simp

@[simp] theorem T_zero : T 0 f = f := funext fun Y => by
  have (D : Matrix ρ (Fin 0) F) (B : Matrix (Fin 0) ι F) : D * B = 0 := by ext; simp [Matrix.mul_apply]
  simp [T, this]

theorem T_one : T 1 f Y = 𝔼 d : ρ → F, 𝔼 v : ι → F, f (Y + vecMulVec d v) := by
  rw [← mean_surjective (fun (D : Matrix ρ (Fin 1) F) r => D r 0) (fun _ _ => rfl) fun d => ⟨of fun r _ => d r, rfl⟩]
  refine Law.ex_congr _ fun D => ?_
  rw [← mean_surjective (fun B : Matrix (Fin 1) ι F => B 0) (fun _ _ => rfl) fun v => ⟨of fun _ => v, rfl⟩]
  refine Law.ex_congr _ fun B => congrArg (fun R => f (Y + R)) ?_
  ext
  simp [Matrix.mul_apply, vecMulVec]

theorem T_add : T (m + m') f = T m (T m' f) := funext fun Y => by
  have split := T_card f Y (Fin m ⊕ Fin m')
  simp only [Fintype.card_sum, Fintype.card_fin] at split
  rw [split, mean_fromCols]
  refine Law.ex_congr _ fun D => ?_
  simp only [mean_fromRows, fromCols_mul_fromRows, T, add_assoc]
  exact Law.ex_comm ..

/-! ## `T` is an average -/

@[simp] theorem T_const (c : ℝ) : T m (fun _ => c) Y = c := by simp [T]

theorem T_add_fun : T m (fun Z => f Z + g Z) Y = T m f Y + T m g Y := by simp only [T, Law.ex_add]

theorem T_sub_fun : T m (fun Z => f Z - g Z) Y = T m f Y - T m g Y := by simp only [T, Law.ex_sub]

theorem T_const_mul (c : ℝ) : T m (fun Z => c * f Z) Y = c * T m f Y := by simp only [T, Law.ex_const_mul]

theorem T_div_const (c : ℝ) : T m (fun Z => f Z / c) Y = T m f Y / c := by simp only [T, Law.ex_div_const]

theorem T_ex {Ω : Type*} (μ : Law Ω) (f : Ω → Matrix ρ ι F → ℝ) :
    T m (fun Z => μ.ex fun ω => f ω Z) Y = μ.ex fun ω => T m (f ω) Y := by
  simp only [T, Law.ex_comm _ μ]

theorem T_mono {f g : Matrix ρ ι F → ℝ} (le : ∀ Z, f Z ≤ g Z) (Y : Matrix ρ ι F) : T m f Y ≤ T m g Y :=
  Law.ex_mono _ fun _ => Law.ex_mono _ fun _ => le _

theorem T_le_const {f : Matrix ρ ι F → ℝ} {c : ℝ} (le : ∀ Z, f Z ≤ c) (Y : Matrix ρ ι F) : T m f Y ≤ c :=
  (T_mono m le Y).trans_eq (T_const ..)

theorem const_le_T {f : Matrix ρ ι F → ℝ} {c : ℝ} (le : ∀ Z, c ≤ f Z) (Y : Matrix ρ ι F) : c ≤ T m f Y :=
  (T_const m Y c).ge.trans (T_mono m le Y)

theorem abs_T_le {f : Matrix ρ ι F → ℝ} {c : ℝ} (le : ∀ Z, |f Z| ≤ c) (Y : Matrix ρ ι F) : |T m f Y| ≤ c :=
  Law.abs_ex_le_const _ fun _ => Law.abs_ex_le_const _ fun _ => le _

theorem sq_T_le : T m f Y ^ 2 ≤ T m (fun Z => f Z ^ 2) Y :=
  (Law.ex_sq_le _ _).trans (Law.ex_mono _ fun _ => Law.ex_sq_le _ _)

/-- `T` is self-adjoint. -/
theorem mean_mul_T : 𝔼 Y, f Y * T m g Y = 𝔼 Y, T m f Y * g Y := by
  simp only [T, ← Law.ex_const_mul, ← Law.ex_mul_const]
  rw [Law.ex_comm, Law.ex_comm (unif (Matrix ρ ι F))]
  refine Law.ex_congr _ fun D => ?_
  rw [Law.ex_comm, Law.ex_comm (unif (Matrix ρ ι F)), ← mean_neg]
  refine Law.ex_congr _ fun B => ?_
  rw [← mean_add_right (D * B)]
  simp

theorem mean_T : 𝔼 Y, T m f Y = 𝔼 Y, f Y := by simpa using mean_mul_T m (fun _ => 1) f

/-! ## Symmetries -/

theorem T_translate (R : Matrix ρ ι F) : T m (fun Z => f (Z + R)) Y = T m f (Y + R) := by
  simp only [T, add_right_comm Y R]

theorem T_unit_mul [DecidableEq ρ] {S : Matrix ρ ρ F} (hS : IsUnit S) : T m (fun Z => f (S * Z)) Y = T m f (S * Y) := by
  rw [T, T, ← mean_unit_mul hS fun D => 𝔼 B : Matrix (Fin m) ι F, f (S * Y + D * B)]
  simp only [Matrix.mul_add, Matrix.mul_assoc]

theorem T_mul_unit [DecidableEq ι] {S : Matrix ι ι F} (hS : IsUnit S) : T m (fun Z => f (Z * S)) Y = T m f (Y * S) := by
  refine Law.ex_congr _ fun D => ?_
  rw [← mean_mul_unit hS fun B => f (Y * S + D * B)]
  simp only [Matrix.add_mul, Matrix.mul_assoc]

variable {f}

theorem RowInvariant.T [DecidableEq ρ] (hf : RowInvariant f) (m : ℕ) : RowInvariant (T m f) := fun S Y hS => by
  simp only [← T_unit_mul m f Y hS, hf S _ hS]

theorem Marked.T [DecidableEq ι] {B : Finset ι} (hf : Marked f B) (m : ℕ) : Marked (T m f) B := fun g hg Y => by
  simp only [← T_mul_unit m f Y g.isUnit_matrix, hf g hg]

theorem T_sym [DecidableEq ι] (A : Finset ι) : T m (sym A f) = sym A (T m f) := funext fun Y =>
  (T_ex ..).trans (Law.ex_congr _ fun g => T_mul_unit m f Y g.1.isUnit_matrix)

end SearchToDecision
