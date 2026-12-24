import QuantumMerkle.Quantum.Commutators
import QuantumMerkle.Quantum.Povm
import Shared.Probability.Fourier.Binary

/-! # Measuring some entries of a table (Section 5.5)

`Φ_S(B)` is the operator `B`, evaluated after the entries in `S` have been measured. Measuring an entry is the same as
giving each of its values a random sign, so it moves an operator by no more than a query to that entry does. -/

noncomputable section
namespace QuantumMerkle
open Matrix Shared.Quantum
open scoped Kronecker
variable {Ω I Y : Type} [DecidableEq I] [DecidableEq Y] (entry : Ω → I → Y) (S : Finset I)

/-- `Φ_S(B)` keeps the matrix elements of `B` between tables that have the same entries in `S`. -/
def dephase (B : Op Ω) : Op Ω := of fun F F' => if ∀ i ∈ S, entry F i = entry F' i then B F F' else 0

/-- To measure the entries is to copy them to a register that is then left alone. -/
theorem dephase_eq_submatrix (B : Op Ω) : dephase entry S B =
    (B ⊗ₖ (1 : Op (S → Y))).submatrix (fun F => (F, fun i => entry F i)) fun F => (F, fun i => entry F i) := by
  ext
  simp [dephase, Matrix.one_apply, funext_iff]

variable [Fintype Ω] [DecidableEq Ω] [Fintype Y] {B : Op Ω} {η : ℝ}

omit [DecidableEq Ω] in
theorem opNorm_dephase_le (B : Op Ω) : (dephase entry S B).opNorm ≤ B.opNorm := by
  rw [dephase_eq_submatrix]
  exact (opNorm_submatrix_le _ (fun _ _ => congrArg Prod.fst) fun _ _ => congrArg Prod.fst).trans
    (opNorm_kronecker_one_le B)

theorem isEffect_dephase (effect : IsEffect B) : IsEffect (dephase entry S B) := by
  rw [dephase_eq_submatrix]
  exact isEffect_submatrix (effect.kronecker isEffect_one) fun _ _ => congrArg Prod.fst

variable {entry}

omit [DecidableEq I] in
/-- **Inequality (5.8).** Measuring one entry moves an operator by no more than a query to it does. -/
theorem opNorm_sub_dephase_singleton_le {i : I} (moves : MovesAtMost (entry · i) B η) :
    (B - dephase entry {i} B).opNorm ≤ η := by
  let sign (ε : Y → ZMod 2) (y : Y) : ℂ := bitSign (ε y)
  have bounded (ε y) : ‖sign ε y‖ ≤ 1 := by simp [sign]
  have orthogonal (y y' : Y) :
      ((unif (Y → ZMod 2)).ex fun ε => bitSign (ε y) * bitSign (ε y')) = if y = y' then 1 else 0 := by
    have same : Pi.single y 1 = (Pi.single y' 1 : Y → ZMod 2) ↔ y = y' :=
      ⟨fun eq => by simpa [Pi.single_apply] using (congrFun eq y).symm, fun eq => eq ▸ rfl⟩
    have character := Cube.ex_bitSign_dotProduct (ι := Y) (Pi.single y 1 - Pi.single y' 1)
    simpa only [sub_dotProduct, single_dotProduct, one_mul, bitSign_sub, sub_eq_zero, same] using character
  have average : B - dephase entry {i} B = ∑ ε, (unif (Y → ZMod 2)).mass ε •
      (⁅B, diagonal fun F => sign ε (entry F i)⁆ * diagonal fun F => sign ε (entry F i)) := by
    ext F F'
    calc (B - dephase entry {i} B) F F'
        = B F F' * ((unif (Y → ZMod 2)).ex fun ε => 1 - bitSign (ε (entry F i)) * bitSign (ε (entry F' i)) : ℝ) := by
          rw [Law.ex_sub, Law.ex_const, orthogonal]
          by_cases same : entry F i = entry F' i <;> simp [dephase, same]
      _ = _ := by
          rw [Law.ex_eq_sum_mass, Complex.ofReal_sum, Finset.mul_sum, Matrix.sum_apply]
          refine Fintype.sum_congr _ _ fun ε => ?_
          rw [← bitSign_mul_self (ε (entry F' i)), Matrix.smul_apply, mul_diagonal, lie_diagonal_apply, Complex.real_smul]
          simp only [sign, Complex.ofReal_mul, Complex.ofReal_sub]
          ring
  rw [average]
  exact opNorm_sum_smul_le (fun _ _ => Law.mass_nonneg _ _) (Law.sum_mass _) fun ε _ =>
    (opNorm_mul_le_left _ (opNorm_diagonal_le zero_le_one fun _ => bounded ε _)).trans (moves (sign ε) (bounded ε))

theorem opNorm_sub_dephase_le (moves : ∀ i, MovesAtMost (entry · i) B η) :
    (B - dephase entry S B).opNorm ≤ η * S.card := by
  induction S using Finset.induction_on with
  | empty => simp [show dephase entry ∅ B = B by ext; simp [dephase]]
  | insert i S new ih =>
    have step : B - dephase entry (insert i S) B = B - dephase entry S B + dephase entry S (B - dephase entry {i} B) := by
      ext F F'
      by_cases same : entry F i = entry F' i <;> simp [dephase, same]
    rw [step, Finset.card_insert_of_notMem new, Nat.cast_succ, mul_add_one]
    exact (opNorm_add_le _ _).trans
      (add_le_add ih ((opNorm_dephase_le ..).trans (opNorm_sub_dephase_singleton_le (moves i))))

end QuantumMerkle
