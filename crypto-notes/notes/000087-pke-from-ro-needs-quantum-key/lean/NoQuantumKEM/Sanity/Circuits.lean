import NoQuantumKEM.Definitions.BlackBox
import NoQuantumKEM.Sanity.BasisStates
import Shared.Probability.Basic
import Shared.Quantum.Algorithms.QueryChannels
import Shared.Quantum.Circuits.Queries

/-!
# Circuits are covered

Section 11 speaks of quantum circuits with oracle gates. Every such circuit is a `QueryChannel`, with one query for each
oracle gate. The channels `load` and `store` stand for any way of laying out the input and the ancillas on the wires,
and of measuring and discarding wires at the end. If the circuit also has gates for an adversary, it is a `Reduction`,
or a `RewindingReduction` if these gates are a unitary and its inverse.
-/

noncomputable section
namespace NoQuantumKEM.Sanity
open Matrix Shared.Quantum

variable {a b : ℕ}

/-- The gate |x, y⟩ ↦ |x, y ⊕ f x⟩ on `a + b` qubits. -/
def oracleGate (f : BitString a → BitString b) : Op (Fin a ⊕ Fin b → Bool) :=
  xorOracle fun x i => f (fun j => if x j then 1 else 0) i = 1

/-- An oracle that permutes the basis can be applied to a subset that it preserves. -/
theorem implements_subset {K Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] {f : K → Q → Q}
    {g : K → R → R} {e : R → Q} (injective : e.Injective) (h : ∀ k z, f k (e z) = e (g k z)) :
    QueryImplements (fun k => basisMap (f k)) (fun k => basisMap (g k)) 1 :=
  (QueryImplements.oracle _).of_ancillas (isIsometry_basisMap injective) (isIsometry_basisMap injective) fun k => by
    simp only [basisMap_mul_basisMap, Function.comp_def, h]

theorem implements_oracleGate : QueryImplements standardOracle (oracleGate (a := a) (b := b)) 1 := by
  let bit (x : Bool) : ZMod 2 := if x then 1 else 0
  have injective : ∀ x y, bit x = bit y → x = y := by decide
  have adds : ∀ x (y : ZMod 2), bit x + y = bit (xor x (y = 1)) := by decide
  refine implements_subset (e := fun z => (fun j => bit (z (.inl j)), fun i => bit (z (.inr i))))
    (fun z z' same => funext ?_) fun f z => Prod.ext rfl (funext fun i => adds _ _)
  rintro (j | i)
  exacts [injective _ _ (congrArg (·.1 j) same), injective _ _ (congrArg (·.2 i) same)]

theorem implements_functionGate {L : ℕ} (ℓ : Fin (L + 1)) :
    QueryImplements (oracleOf · (L := L)) (fun F => oracleGate (F ℓ)) 1 :=
  (implements_oracleGate.comp fun F : LengthPreserving => F ℓ).substitute
    (implements_subset (e := fun z => (⟨ℓ, z⟩ : QueryUpTo L)) (fun _ _ => by simp) fun _ _ => rfl)

variable {G : Set QGate} {Wire In Out : Type} [Fintype Wire] [DecidableEq Wire] [Fintype In] [DecidableEq In]
  [Nonempty In] [Fintype Out] {load : Op In → Op (Wire → Bool)} {store : Op (Wire → Bool) → Op Out}

/-- A circuit with gates for a random oracle from `a` bits to `b` bits. -/
theorem circuit_with_random_oracle (unitary : UnitaryGates G) (hload : IsChannel load) (hstore : IsChannel store)
    (C : QOracleCircuit G (fun _ : Unit => Fin a ⊕ Fin b) Wire) :
    ∃ A : QueryChannel (BitString a × BitString b) In Out, A.queries ≤ C.queries ∧ ∀ H ρ,
      let U := C.op fun _ => oracleGate H
      A.run (standardOracle H) ρ = store (U * load ρ * Uᴴ) :=
  have runs := (C.queryImplements unitary fun _ => implements_oracleGate).hasQueryChannel
  (((HasQueryChannel.const hload).trans runs).trans (.const hstore)).mono (by omega)

/-- A circuit with gates for a length-preserving function, on strings of any lengths up to `L`. -/
theorem circuit_with_function {L : ℕ} (unitary : UnitaryGates G) (hload : IsChannel load) (hstore : IsChannel store)
    (C : QOracleCircuit G (fun ℓ : Fin (L + 1) => Fin ℓ ⊕ Fin ℓ) Wire) :
    ∃ A : QueryChannel (QueryUpTo L) In Out, A.queries ≤ C.queries ∧ ∀ (F : LengthPreserving) ρ,
      let U := C.op fun ℓ => oracleGate (F ℓ)
      A.run (oracleOf F) ρ = store (U * load ρ * Uᴴ) := by
  have : Nonempty (QueryUpTo L) := ⟨⟨0, 0, 0⟩⟩
  have runs := (C.queryImplements unitary implements_functionGate).hasQueryChannel
  exact (((HasQueryChannel.const hload).trans runs).trans (.const hstore)).mono (by omega)

/-! ## Gates for the adversary -/

variable {Challenge : ℕ → Register} {L N : ℕ}

/-- A gate that calls the adversary with a fixed security parameter, at most `N`. The channel `send` takes a challenge
off the wires, and `receive` puts the answer on them. -/
structure AdversaryGate (Challenge : ℕ → Register) (N : ℕ) (Wire : Type) [Fintype Wire] [DecidableEq Wire] where
  parameter : Fin (N + 1)
  send : Op (Wire → Bool) → Op (Challenge parameter × (Wire → Bool))
  receive : Op (Bool × (Wire → Bool)) → Op (Wire → Bool)
  isChannel_send : IsChannel send
  isChannel_receive : IsChannel receive

/-- For example, a gate can measure the wires, compute a challenge from them, and write the answer on the wire `w`. -/
def AdversaryGate.classical (κ : Fin (N + 1)) (ask : (Wire → Bool) → Challenge κ) (w : Wire) :
    AdversaryGate Challenge N Wire where
  parameter := κ
  send := (compute (Q := Unit) fun z => (ask z, z)).run 1
  receive := (compute (Q := Unit) fun z => Function.update z.2 w z.1).run 1
  isChannel_send := QueryChannel.isChannel_run _ isUnitary_one
  isChannel_receive := QueryChannel.isChannel_run _ isUnitary_one

/-- A circuit with gates for the function on the lengths up to `L`. -/
abbrev FunctionCircuit (G : Set QGate) (L : ℕ) (Wire : Type) : Type :=
  QOracleCircuit G (fun ℓ : Fin (L + 1) => Fin ℓ ⊕ Fin ℓ) Wire

/-- What such a circuit does to a state, if the function is `F`. -/
def applyCircuit (C : FunctionCircuit G L Wire) (F : LengthPreserving) (ρ : Op (Wire → Bool)) : Op (Wire → Bool) :=
  let U := C.op fun ℓ => oracleGate (F ℓ)
  U * ρ * Uᴴ

/-- Run a list of such circuits, each of which is followed by a gate for the adversary `A`. -/
def applyPieces (pieces : List (FunctionCircuit G L Wire × AdversaryGate Challenge N Wire)) (F : LengthPreserving)
    (A : ∀ κ, Op (Challenge κ) → Op Bool) (ρ : Op (Wire → Bool)) : Op (Wire → Bool) :=
  pieces.foldl (fun ρ (C, gate) => gate.receive (onLeft (A gate.parameter) (gate.send (applyCircuit C F ρ)))) ρ

/-- Writing a parameter next to the challenge directs a call to the adversary for that parameter. -/
theorem exists_label (κ : Fin N) : ∃ label : Op (Challenge κ) → Op (Σ κ : Fin N, Challenge κ), IsChannel label ∧
    ∀ A : ∀ κ, Op (Challenge κ) → Op Bool, (∀ κ, IsChannel (A κ)) → ∀ ρ, callAdversary A (label ρ) = A κ ρ := by
  refine ⟨_, (isIsometry_basisMap (sigma_mk_injective (β := fun κ : Fin N => Challenge κ) (i := κ))).isChannel,
    fun A channel ρ => (Fintype.sum_eq_single κ fun κ' other => ?_).trans (congrArg (A κ) ?_)⟩
  · refine (congrArg (A κ') ?_).trans (channel κ').hasKraus.map_zero
    ext
    simp [blockDiag'_apply, Matrix.mul_apply, basisMap_apply, other]
  · ext
    simp [blockDiag'_apply, Matrix.mul_apply, basisMap_apply]

/-- Each piece is one round of a reduction. -/
theorem exists_rounds (unitary : UnitaryGates G) {load : Op (Bool × (Wire → Bool)) → Op (Wire → Bool)}
    (hload : IsChannel load) (hstore : IsChannel store)
    (pieces : List (FunctionCircuit G L Wire × AdversaryGate Challenge N Wire)) (last : FunctionCircuit G L Wire) :
    ∃ (rounds : List (QueryChannel (QueryUpTo L) (Bool × (Wire → Bool)) (ParameterUpTo N Challenge × (Wire → Bool))))
      (finish : QueryChannel (QueryUpTo L) (Bool × (Wire → Bool)) Out),
      (rounds.map (·.queries + 1)).sum ≤ (pieces.map (·.1.queries + 1)).sum ∧ finish.queries ≤ last.queries ∧
      ∀ F A, (∀ κ, IsChannel (A κ)) → ∀ ρ,
        finish.run (oracleOf F) (rounds.foldl (fun ρ round => onLeft (callAdversary A) (round.run (oracleOf F) ρ)) ρ) =
          store (applyCircuit last F (applyPieces pieces F A (load ρ))) := by
  induction pieces generalizing load with
  | nil =>
    obtain ⟨finish, queries, run⟩ := circuit_with_function unitary hload hstore last
    exact ⟨[], finish, le_rfl, queries, fun F _ _ => run F⟩
  | cons piece pieces ih =>
    obtain ⟨C, gate⟩ := piece
    obtain ⟨label, channel, directs⟩ := exists_label (Challenge := Challenge) gate.parameter
    obtain ⟨round, queries, run⟩ := circuit_with_function unitary hload (channel.onLeft.comp gate.isChannel_send) C
    obtain ⟨rounds, finish, total, atEnd, rest⟩ := ih gate.isChannel_receive
    refine ⟨round :: rounds, finish, Nat.add_le_add (Nat.succ_le_succ queries) total, atEnd, fun F A hA ρ => ?_⟩
    rw [List.foldl_cons, rest F A hA, run, applyPieces, applyPieces, List.foldl_cons]
    simp only [← funext (directs A hA)]
    rfl

/-- A circuit with gates for a function and for an adversary is a reduction with the same chance of inverting. Its wires
start in the basis state `start y`, where `y` is the string to be inverted. -/
theorem circuit_with_adversary {κ : ℕ} (unitary : UnitaryGates G) (start : BitString κ → Wire → Bool)
    {store : Op (Wire → Bool) → Op (BitString κ)} (hstore : IsChannel store)
    (pieces : List (FunctionCircuit G L Wire × AdversaryGate Challenge N Wire)) (last : FunctionCircuit G L Wire) :
    ∃ R : Reduction Challenge κ, R.cost ≤ (pieces.map (·.1.queries + 1)).sum + last.queries + N ∧
      ∀ F A, (∀ κ, IsChannel (A κ)) → R.inversionProb F A = (unif (BitString κ)).ex fun x =>
        let first := ket (start (F κ x))
        expectation (proj (F κ · = F κ x))
          (store (applyCircuit last F (applyPieces pieces F A (ketbra first first)))) := by
  obtain ⟨rounds, finish, total, atEnd, run⟩ := exists_rounds unitary isChannel_traceLeft hstore pieces last
  refine ⟨⟨L, N, ⟨Wire → Bool⟩, start, rounds, finish⟩, Nat.add_le_add_right (Nat.add_le_add total atEnd) N,
    fun F A hA => Law.ex_congr _ fun x => congrArg (expectation _) ((run F A hA _).trans ?_)⟩
  rw [← tensor_ket, ketbra_tensor, (isState_ket false).isDensity.traceLeft_kronecker]

/-! ## Gates for a unitary adversary and its inverse -/

variable {Space : ℕ → Register}

instance : DecidableEq (Σ κ : Fin N, Space κ) := inferInstance

/-- The oracle of a rewinding reduction, for a function and an adversary. -/
def rewindingOracle (L N : ℕ) (k : LengthPreserving × ∀ κ, Op (Space κ)) :=
  either (oracleOf k.1 (L := L)) (either (directSum k.2 (N := N)) (directSum k.2 (N := N))ᴴ)

theorem implements_function (Space : ℕ → Register) (L N : ℕ) :
    QueryImplements (rewindingOracle (Space := Space) L N) (fun k => oracleOf k.1 (L := L)) 1 := by
  have embed := isIsometry_basisMap (Sum.inl_injective (α := QueryUpTo L)
    (β := (Σ κ : Fin N, Space κ) ⊕ Σ κ : Fin N, Space κ))
  refine (QueryImplements.oracle _).of_ancillas embed embed fun k => ?_
  rw [mul_basisMap]
  ext (_ | _) _ <;> simp [rewindingOracle, either, Matrix.mul_apply, basisMap_apply]

/-- One query runs the adversary, and one runs it backwards. -/
theorem implements_adversary (Space : ℕ → Register) (L : ℕ) {κ : ℕ} (small : κ < N) :
    QueryImplements (rewindingOracle (Space := Space) L N) (·.2 κ) 1 ∧
    QueryImplements (rewindingOracle (Space := Space) L N) (fun k => (k.2 κ)ᴴ) 1 := by
  have part {U : (LengthPreserving × ∀ κ, Op (Space κ)) → Op (Space κ)} {e} (injective : Function.Injective e)
      (h : ∀ k, rewindingOracle L N k * basisMap e = basisMap e * U k) : QueryImplements (rewindingOracle L N) U 1 :=
    (QueryImplements.oracle _).of_ancillas (isIsometry_basisMap injective) (isIsometry_basisMap injective) h
  refine ⟨part (e := fun z => .inr (.inl ⟨⟨κ, small⟩, z⟩)) (fun _ _ => by simp) fun k => ?_,
    part (e := fun z => .inr (.inr ⟨⟨κ, small⟩, z⟩)) (fun _ _ => by simp) fun k => ?_⟩
  all_goals
    rw [mul_basisMap]
    ext (_ | ⟨⟨κ', _⟩, _⟩ | ⟨⟨κ', _⟩, _⟩) _
    · simp [rewindingOracle, either, Matrix.mul_apply, basisMap_apply]
    all_goals
      obtain rfl | other := eq_or_ne κ' κ
      · simp [rewindingOracle, either, directSum, blockDiagonal'_apply, Matrix.mul_apply, basisMap_apply]
      · simp [rewindingOracle, either, directSum, blockDiagonal'_apply, Matrix.mul_apply, basisMap_apply, other,
          other.symm]

/-- The qubits of a gate for the function, for the adversary, or for its inverse. The adversary for the parameter `κ`
acts on `width κ` qubits. -/
def GateWires (L N : ℕ) (width : ℕ → ℕ) : Fin (L + 1) ⊕ Fin (N + 1) ⊕ Fin (N + 1) → Type
  | .inl ℓ => Fin ℓ ⊕ Fin ℓ
  | .inr (.inl κ) | .inr (.inr κ) => Fin (width κ)

variable {width : ℕ → ℕ}

instance : ∀ g, Fintype (GateWires L N width g)
  | .inl ℓ => inferInstanceAs (Fintype (Fin ℓ ⊕ Fin ℓ))
  | .inr (.inl κ) | .inr (.inr κ) => inferInstanceAs (Fintype (Fin (width κ)))

instance : ∀ g, DecidableEq (GateWires L N width g)
  | .inl ℓ => inferInstanceAs (DecidableEq (Fin ℓ ⊕ Fin ℓ))
  | .inr (.inl κ) | .inr (.inr κ) => inferInstanceAs (DecidableEq (Fin (width κ)))

/-- What these gates do. The adversary's registers are laid out on its qubits by `layout`. -/
def rewindingGate (layout : ∀ κ, (Fin (width κ) → Bool) ≃ Space κ) (F : LengthPreserving) (U : ∀ κ, Op (Space κ)) :
    ∀ g, Op (GateWires L N width g → Bool)
  | .inl ℓ => oracleGate (F ℓ)
  | .inr (.inl κ) => (U κ).submatrix (layout κ) (layout κ)
  | .inr (.inr κ) => (U κ)ᴴ.submatrix (layout κ) (layout κ)

/-- A circuit with such gates is a rewinding reduction with the same chance of inverting. -/
theorem circuit_with_unitary_adversary {κ : ℕ} (unitary : UnitaryGates G)
    (layout : ∀ κ, (Fin (width κ) → Bool) ≃ Space κ) {load : Op (BitString κ) → Op (Wire → Bool)}
    {store : Op (Wire → Bool) → Op (BitString κ)} (hload : IsChannel load) (hstore : IsChannel store)
    (C : QOracleCircuit G (GateWires L N width) Wire) :
    ∃ R : RewindingReduction Space κ, R.cost ≤ C.queries + N ∧
      ∀ F U, R.inversionProb F U = (unif (BitString κ)).ex fun x =>
        let V := C.op (rewindingGate layout F U)
        expectation (proj (F κ · = F κ x)) (store (V * load (ketbra (ket (F κ x)) (ket (F κ x))) * Vᴴ)) := by
  have : Nonempty (QueryUpTo L) := ⟨⟨0, 0, 0⟩⟩
  have gate : ∀ g, QueryImplements (rewindingOracle L (N + 1)) (fun k => rewindingGate layout k.1 k.2 g) 1
    | .inl ℓ => ((implements_functionGate ℓ).comp Prod.fst).substitute (implements_function Space L (N + 1))
    | .inr (.inl κ) => (implements_adversary Space L κ.2).1.submatrix (layout κ) (layout κ)
    | .inr (.inr κ) => (implements_adversary Space L κ.2).2.submatrix (layout κ) (layout κ)
  obtain ⟨A, queries, run⟩ :=
    ((HasQueryChannel.const hload).trans (C.queryImplements unitary gate).hasQueryChannel).trans (.const hstore)
  exact ⟨⟨L, N, A⟩, Nat.add_le_add_right (queries.trans_eq (by simp)) N,
    fun F U => Law.ex_congr _ fun x => congrArg (expectation _) (run (F, U) _)⟩

end NoQuantumKEM.Sanity
