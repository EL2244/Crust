import QuantumOracleQueries.Background.AlgebraicGates.Encoding
import QuantumOracleQueries.Background.AlgebraicGates.Phases
import QuantumOracleQueries.Background.AlgebraicGates.Roots
import QuantumOracleQueries.Background.Approximating
import QuantumOracleQueries.Definitions.Circuits

/-!
# The standard gates approximate any gate with algebraic entries

The paper allows the attack any finite set of gates with algebraic entries, and takes for granted that quantum polynomial time
does not depend on that choice. The textbook proof uses the Solovay–Kitaev theorem. An inverse polynomial error is enough here,
and for that there is a short direct construction, in three steps.

1. A small multiple `sin θ` of the gate is nearly the block of a circuit, since its entries can be approximated.
2. A constant number of rounds of amplification, each of which triples `θ`, raises the factor to `sin (π / 2) = 1`.
3. A circuit whose block is nearly the gate nearly applies the gate.
-/

noncomputable section
namespace QuantumOracleQueries
open Matrix Complexity Shared.Quantum BlockEncoding
open scoped Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Coded ι] {A U : Op (ι → Bool)}

/-- Given `D` in unary, a classical machine writes in polynomial time a circuit whose block is within `O(1 / D)` of `A`. -/
def BlockEncodable (A : Op (ι → Bool)) : Prop :=
  ∃ V : ∀ D, Op (ι ⊕ ι ⊕ Fin (termBits D) → Bool),
    Compiles enc V Empty.elim ∧ ∀ y x, Approaches (fun D => block (V D) y x) (A y x)

namespace BlockEncodable

/-- **Step 1.** A matrix is nearly a block if its entries are small and algebraic. -/
theorem of_small (algebraic : ∀ y x, IsAlgebraic ℚ (A y x)) (small : ∀ y x, 2 ^ Fintype.card ι * ‖A y x‖ ≤ 1 / 2) :
    BlockEncodable A := by
  choose φ time near using fun y x => exists_phases (z := 2 ^ Fintype.card ι * A y x)
    (polyTimeNumber_of_isAlgebraic (((isAlgebraic_natCast 2).pow _).mul (algebraic y x))) (by simpa using small y x)
  refine ⟨_, compiles_encoder (φ := fun D y x => φ y x D) (.const ι) (.fin ptime_termBits) ?_, fun y x => ?_⟩
  · exact PTime.constCases (f := fun (entry : (ι → Bool) × (ι → Bool)) (p : Σ D, _ × (Fin (termBits D) → Bool)) =>
      φ entry.1 entry.2 p.1 p.2.2) (fun entry => by ptime [time entry.1 entry.2]) (by ptime)
  · simpa only [block_encoder, Fintype.card_fin, inv_mul_cancel_left₀ (pow_ne_zero _ (two_ne_zero (α := ℂ)))] using
      (Approaches.const (2 ^ Fintype.card ι)⁻¹).mul (near y x)

/-- One round of amplification. -/
theorem amplify : BlockEncodable A → BlockEncodable ((3 : ℂ) • A - (4 : ℂ) • (A * Aᴴ * A))
  | ⟨V, hV, near⟩ => ⟨_, compiles_amplified hV, fun y x => by
      simp only [block_amplified (hV.isUnitary _), Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        conjTranspose_apply]
      exact ((Approaches.const 3).mul (near y x)).sub ((Approaches.const 4).mul
        (.sum _ fun j => (Approaches.sum _ fun i => (near y i).mul (near j i).star).mul (near j x)))⟩

/-- **Step 2.** For a multiple `sin θ` of a unitary, each round triples `θ`. -/
theorem triple (hU : IsUnitary U) {θ : ℝ} (h : BlockEncodable ((Real.sin θ : ℂ) • U)) (rounds : ℕ) :
    BlockEncodable ((Real.sin (3 ^ rounds * θ) : ℂ) • U) := by
  induction rounds with
  | zero => rwa [pow_zero, one_mul]
  | succ rounds ih =>
    rw [pow_succ', mul_assoc, Real.sin_three_mul]
    generalize Real.sin (3 ^ rounds * θ) = s at ih
    refine (congrArg BlockEncodable ?_).mp ih.amplify
    simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hU.mul_conjTranspose, Matrix.one_mul, smul_smul,
      ← sub_smul, Complex.star_def, Complex.conj_ofReal]
    congr 1
    push_cast
    ring

/-- **Step 3.** If the block is within `O(1 / D²)` of a unitary, the circuit applies it up to an error `1 / D`. -/
theorem approximable (hU : IsUnitary U) (h : BlockEncodable U) : Approximable (enc : Unit → Tree) fun _ => U := by
  obtain ⟨V, hV, near⟩ := h
  choose C near using fun y x => approaches_iff.1 (near y x)
  obtain ⟨K, large⟩ := exists_nat_ge (∑ y, ∑ x, C y x)
  have circuit := hV.pull (e' := ext (enc : Unit → Tree) fun _ => ℕ) (fun p => 2 * K * (p.2 + 1) ^ 2)
    (show PTime _ _ by ptime)
  refine ⟨fun _ => hU, _, circuit.within_self (fun ⟨_, D⟩ => ?_) (.fintypeCard circuit.listed.of_sum_right) fun _ => le_rfl⟩
  refine implementsWithin_of_block (hV.isUnitary _) hU (by positivity) ?_
  calc _ ≤ ∑ y, ∑ x, C y x / ((2 * K * (D + 1) ^ 2 : ℕ) + 1) :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ => (norm_sub_rev _ _).trans_le (near y x _)
    _ ≤ K / ((2 * K * (D + 1) ^ 2 : ℕ) + 1) := by simp only [← Finset.sum_div]; gcongr
    _ ≤ (1 / (D + 1)) ^ 2 / 2 := by
      rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      linarith

end BlockEncodable

/-- **A unitary with algebraic entries can be approximated by the standard gates in polynomial time.** -/
theorem approximable_of_isAlgebraic (hU : IsUnitary U) (algebraic : ∀ y x, IsAlgebraic ℚ (U y x)) :
    Approximable (enc : Unit → Tree) fun _ => U := by
  obtain ⟨rounds, enough⟩ : ∃ rounds : ℕ, (4 * 2 ^ Fintype.card ι : ℝ) ≤ 3 ^ rounds :=
    ⟨Fintype.card ι + 2, le_of_eq_of_le (by ring) (pow_le_pow_left₀ zero_le_two (by norm_num) _)⟩
  have sine (N : ℕ) : IsAlgebraic ℚ (Real.sin (π / N) : ℂ) := by
    simpa [div_eq_inv_mul] using (Complex.isAlgebraic_sin_rat_mul_pi (N : ℚ)⁻¹).extendScalars (S := ℚ) Int.cast_injective
  have weak : BlockEncodable ((Real.sin (π / (2 * 3 ^ rounds : ℕ)) : ℂ) • U) := by
    refine .of_small (fun y x => (sine _).mul (algebraic y x)) fun y x => ?_
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ (2 : ℝ) ^ Fintype.card ι * (4 / (2 * (4 * 2 ^ Fintype.card ι)) * 1) := by
          gcongr
          · refine Real.abs_sin_le_abs.trans ((abs_of_pos (by positivity)).trans_le ?_)
            push_cast
            gcongr
            exact Real.pi_le_four
          · exact entry_norm_bound_of_unitary (isUnitary_iff_mem.1 hU) y x
      _ = 1 / 2 := by field_simp
  have rightAngle : 3 ^ rounds * (π / (2 * 3 ^ rounds : ℕ)) = π / 2 := by push_cast; field_simp
  have strong := weak.triple hU rounds
  rw [rightAngle, Real.sin_pi_div_two, Complex.ofReal_one, one_smul] at strong
  exact strong.approximable hU

/-- Gate number `j` of the set. A number out of range stands for NOT. -/
def AlgebraicGates.get (G : AlgebraicGates) (j : ℕ) : QGate := G.gates.getD j .not

/-- The same for a gate of a fixed finite set, whose number and qubits are computed in polynomial time. -/
theorem AlgebraicGates.approximable (G : AlgebraicGates) {α : Type} {e : α → Tree} {n j : α → ℕ} {l : α → List ℕ}
    (hn : PTime e n) (hj : PTime e j) (hl : PTime e l) : Approximable e fun a => gateAt (n a) (G.get (j a)) (l a) := by
  obtain ⟨gates, unitary, algebraic⟩ := G
  simp only [AlgebraicGates.get]
  induction gates generalizing j with
  | nil => exact (Compiles.gateAt hn (.const 0) hl).approximable
  | cons g gates ih =>
    rw [List.forall_mem_cons] at unitary algebraic
    refine (Approximable.ite (c := fun a => j a = 0) (by ptime) ((approximable_of_isAlgebraic unitary.1 algebraic.1).gateAt hn hl)
      (ih (j := fun a => j a - 1) (by ptime) unitary.2 algebraic.2)).congr fun a => ?_
    rcases j a with _ | j
    exacts [by rw [ite_eq_left rfl, List.getD_cons_zero], by rw [ite_eq_right j.add_one_ne_zero, List.getD_cons_succ, Nat.add_sub_cancel]]

end QuantumOracleQueries
