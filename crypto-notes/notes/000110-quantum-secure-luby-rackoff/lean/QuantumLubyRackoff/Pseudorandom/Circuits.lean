import QuantumLubyRackoff.Pseudorandom.Statements
import Shared.Quantum.Circuits.Queries
import Shared.Complexity.Bits.Basic

/-! # A circuit is a query algorithm

So the bounds of Theorems 1.2 and 1.3, which count only queries, hold for circuits too. -/

noncomputable section
namespace QuantumLubyRackoff.Reduction
open Matrix Function Shared.Quantum
open Complexity (Bits Idx bit Faithful LinearBits)
open scoped Kronecker
variable {gates : Set QGate} {X Y ι : Type} [Bits X] [Bits Y]

scoped instance : DecidableEq (Idx X) := Classical.decEq _

/-! ## The oracle gate -/

theorem toBools_injective [Faithful X] : Injective (toBools : X → _) := fun _ _ h =>
  Faithful.inj <| funext fun i => (by decide : ∀ a b : ZMod 2, decide (a = 1) = decide (b = 1) → a = b) _ _ (congrFun h i)

theorem toBools_surjective [AddCommGroup Y] [LinearBits Y] : Surjective (toBools : Y → _) := fun v => by
  obtain ⟨y, hy⟩ := LinearBits.surj (α := Y) fun i => if v i then 1 else 0
  refine ⟨y, funext fun i => ?_⟩
  rw [toBools, show bit i y = if v i then 1 else 0 from congrFun hy i]
  cases v i <;> decide

theorem toBools_bool (d : Bool) (i : Idx Bool) : toBools d i = d := by cases d <;> simp [toBools]

theorem toBools_bool_prod_surjective [AddCommGroup Y] [LinearBits Y] : Surjective (toBools : Bool × Y → _) := fun v => by
  obtain ⟨y, hy⟩ := toBools_surjective (Y := Y) fun i => v (.inr i)
  exact ⟨(v (.inl ()), y), funext fun | .inl i => toBools_bool _ i | .inr i => congrFun hy i⟩

theorem toBools_add [AddCommGroup Y] [LinearBits Y] (y y' : Y) (i : Idx Y) :
    toBools (y + y') i = xor (toBools y i) (toBools y' i) := by
  simp only [toBools, LinearBits.bit_add]
  exact (by decide : ∀ a b : ZMod 2, decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1))) _ _

theorem oracleGate_mulVec_ket [Faithful X] (O : X → Y) (x : X) (v : Idx Y → Bool) :
    oracleGate O *ᵥ ket (Sum.elim (toBools x) v) = ket (Sum.elim (toBools x) fun k => xor (v k) (toBools (O x) k)) := by
  refine (basisMap_mulVec_ket _ _).trans (congrArg ket ?_)
  simp only [Sum.elim_comp_inl, Sum.elim_inr, toBools_injective.extend_apply]

theorem oracleGate_mulVec_toBools [Faithful X] [AddCommGroup Y] [LinearBits Y] (O : X → Y) (x : X) (y : Y) :
    oracleGate O *ᵥ ket (Sum.elim (toBools x) (toBools y)) = ket (Sum.elim (toBools x) (toBools (y + O x))) := by
  simp only [oracleGate_mulVec_ket, ← toBools_add]

/-! ## Circuits with one oracle -/

variable (gates X Y ι) in
/-- A circuit on the qubits `ι`, with calls to an oracle from `X` to `Y`. -/
abbrev Circuit : Type := QOracleCircuit gates (fun _ : Unit => Idx X ⊕ Idx Y) ι

theorem queries_le_size (D : CircuitAttacker gates X Y) : D.circuit.queries ≤ D.size :=
  List.countP_le_length.trans (Nat.le_add_right _ _)

variable [Fintype ι] [DecidableEq ι]

/-- The operator that a circuit applies with the oracle `O`. -/
abbrev run (C : Circuit gates X Y ι) (O : X → Y) : Op (ι → Bool) := C.op fun _ => oracleGate O

/-- The probability that a circuit accepts with the oracle `O`. -/
def acceptance (D : CircuitAttacker gates X Y) (O : X → Y) : ℝ :=
  outcomeProb (run D.circuit O *ᵥ zeros) fun z => z (D.output ()) = true

theorem circuitAccepts_eq (D : CircuitAttacker gates X Y) (world : Law (X → Y)) :
    circuitAccepts D world = world.ex (acceptance D) := by
  have start : inputState Empty.elim (zeros (ι := Fin D.ancillas)) = zeros :=
    (inputState_zeros _).trans (congrArg ket (funext fun | .inr _ => rfl))
  simp only [circuitAccepts, OracleCircuitAlgorithm.prob, OracleCircuitAlgorithm.probWithAdvice, start]
  rfl

variable [Fintype X] [DecidableEq X] [Nonempty X] [Faithful X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [LinearBits Y]

/-- If every string spells a query, a circuit is a query algorithm with the same number of queries. -/
theorem exists_attacker (hG : IsGateSet gates) (onto : Surjective (toBools : X → _)) (D : CircuitAttacker gates X Y) :
    ∃ A : Attacker X Y, A.queries = D.circuit.queries ∧ circuitAdvantage D = advantage A := by
  let spell : X × Y ≃ (Idx X ⊕ Idx Y → Bool) := .trans
    (.prodCongr (.ofBijective _ ⟨toBools_injective, onto⟩) (.ofBijective _ ⟨toBools_injective, toBools_surjective⟩))
    (Equiv.sumArrowEquivProdArrow _ _ _).symm
  have gate (O : X → Y) : (standardOracle O).submatrix spell.symm spell.symm = oracleGate O := ext_ket fun z => by
    obtain ⟨p, rfl⟩ := spell.surjective z
    rw [show oracleGate O *ᵥ ket (spell p) = ket (spell (p.1, p.2 + O p.1)) from oracleGate_mulVec_toBools O p.1 p.2]
    ext z
    simp only [mulVec_ket, submatrix_apply, Equiv.symm_apply_apply, standardOracle, basisMap_apply, Equiv.symm_apply_eq,
      ket_apply]
  have call := ((QueryImplements.oracle standardOracle).submatrix spell.symm spell.symm).congr gate
  have circuit := D.circuit.queryImplements (O := fun O _ => oracleGate O) hG.isUnitary fun _ => call
  obtain ⟨A, queries, same⟩ := circuit.exists_algorithm isState_zeros fun z => z (D.output ())
  refine ⟨A, queries.trans (mul_one _), funext₂ fun real ideal => ?_⟩
  simp only [circuitAdvantage, circuitAccepts_eq, advantage, accepts, QueryAlgorithm.acceptance, same]
  rfl

end QuantumLubyRackoff.Reduction
