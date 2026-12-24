import TwoWeak.Circuits.UnitaryAccess
import TwoWeak.Programs.Constructions
import TwoWeak.Tightness.Spoiling

/-!
# The bound for unitaries is tight

The distinguisher applies its oracle to |0⟩, with the control qubit on if there is one, and accepts if it gets |0⟩ back.
-/

noncomputable section
namespace TwoWeak
open Complexity Cryptography Matrix MeasureTheory Shared.Quantum

namespace Tightness

theorem codeOp_nots {Name : Type} (O : Name → QGate) {q : ℕ} : ∀ c ≤ q,
    codeOp (Sum.elim numberedGate O) q ((List.range c).map fun i => (.inl 0, [i])) *ᵥ zeros = ket fun i => decide (i.val < c)
  | 0, _ => one_mulVec _
  | c + 1, le => by
    have last : gateAt q (Sum.elim numberedGate O (.inl 0)) [c] = _ :=
      (gateAt_ofFn .not (wire₁ (⟨c, le⟩ : Fin q))).trans (onWires_not _)
    rw [List.range_succ, List.map_append, codeOp_append, ← mulVec_mulVec, codeOp_nots O c (by omega), List.map_singleton,
      codeOp_singleton, last, basisMap_mulVec_ket]
    refine congrArg ket (funext fun ⟨i, _⟩ => ?_)
    by_cases same : i = c
    · simp [same]
    · simp [same, show i < c + 1 ↔ i < c by omega]

theorem isEfficientTest_returnsZero {S : Set UnitaryOracle} (a : S) {n : ℕ → ℕ} (hn : PolyTime n) :
    IsEfficientTest (unitaries S n) .uniform fun _ U => ‖U.1 0 0‖ ^ 2 := by
  let start (c κ : ℕ) : Block (c + n κ) := fun i => i.val < c
  let P (c : ℕ) : QProgram S ℕ fun _ => Bool :=
    { qubits κ := c + n κ
      code κ := ((List.range c).map fun i => (.inl 0, [i])) ++ [(.inr a, List.ofFn fun i : Fin (c + n κ) => i.val)]
      output κ outcome := outcome = List.ofFn (start c κ) }
  have time (c : ℕ) : (P c).IsPolyTime := by constructor <;> dsimp only [P, start] <;> polytime
  refine ⟨P a.1.controls, time _, fun κ U => ?_⟩
  have query := gateAt_ofFn ⟨_, (unitaries S n κ).oracle U a⟩ (.refl (Fin (a.1.controls + n κ)))
  have input : halves (start a.1.controls κ) = (fun _ => true, 0) :=
    Prod.ext (funext fun i => decide_eq_true i.2) (funext fun i => decide_eq_false (Nat.not_lt.2 (Nat.le_add_right ..)))
  calc ‖U.1 0 0‖ ^ 2 = outcomeProb ((unitaries S n κ).oracle U a *ᵥ ket (start _ κ)) (· = start _ κ) := by
        rw [outcomeProb_single, mulVec_ket]
        cases form : a.1.form <;> simp [onQubits, input, controlled_apply, Form.of, form]
    _ = _ := by
        simp only [QProgram.prob, P, decide_eq_true_eq, List.ofFn_inj]
        rw [codeOp_append, ← mulVec_mulVec, codeOp_nots _ _ (Nat.le_add_right ..), codeOp_singleton]
        exact congrArg (fun V => outcomeProb (V *ᵥ _) _) (query.trans (onWires_refl _)).symm

/-- By symmetry, a uniform unitary takes |0⟩ to each outcome with the same probability. -/
theorem integral_returnsZero (n : ℕ) : ∫ U, ‖U.1 0 0‖ ^ 2 ∂haar (Unitary n) = 1 / 2 ^ n := by
  have same (x : Block n) : ∫ U, ‖U.1 x 0‖ ^ 2 ∂haar (Unitary n) = ∫ U, ‖U.1 0 0‖ ^ 2 ∂haar (Unitary n) := by
    have shift := isUnitary_iff_mem.1 (isIsometry_basisMap (Equiv.addLeft x).injective)
    rw [← integral_mul_left_eq_self _ (⟨_, shift⟩ : Unitary n)]
    simp [Matrix.mul_apply, basisMap_apply]
  have column (U : Unitary n) : ∑ x, ‖U.1 x 0‖ ^ 2 = 1 := by
    simpa only [IsState, mulVec_ket, normSq] using (isUnitary_iff_mem.2 U.2).isState_mulVec (isState_ket 0)
  have total := integral_finsetSum (μ := haar (Unitary n)) (f := fun x U => ‖U.1 x 0‖ ^ 2) .univ fun x _ =>
    integrable_of_continuous ((continuous_subtype_val.matrix_elem x 0).norm.pow 2)
  simp only [column, same _] at total
  exact eq_one_div_of_mul_eq_one_right (by simpa using total.symm)

end Tightness

open Tightness in
theorem product_of_unitaries_is_tight : ProductOfUnitariesIsTight := by
  rintro setting S n m ε params digits ⟨a, allowed⟩ ⟨U, strong⟩
  obtain ⟨B⟩ := nonempty_badBlocks params digits
  have hn := params.blockLength.polyTime
  have efficient := strong.efficient.or_one (Programs.isUniformAccess_unitary S hn) (Programs.simulatesProducts_unitary S hn)
    hn B.efficient
  refine ⟨B.spoil 1 U, ⟨efficient, B.spoil_secure 1 (fun κ => isLawful_unitaryAccess S (n κ)) strong⟩, _,
    (isEfficientTest_returnsZero ⟨a, allowed⟩ hn).of_uniform setting, B.pow_le_advantage params (fun κ => ?_) ?_⟩
  · exact B.share_pow_le 1 U κ (m κ) (f := fun U => ‖(List.ofFn U).prod.1 0 0‖ ^ 2) (fun _ => sq_nonneg _) (by simp)
  · exact ⟨_, params.blockLength.negligible, fun κ => (integral_returnsZero (n κ)).trans_le (zero_add _).ge⟩

end TwoWeak
