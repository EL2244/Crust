import QuantumIdealCipher.Worlds.Soundness

/-! # From the oracles and simulators of the theorems to circuits

The theorems speak of functions between sets of bit strings, and of simulators that alternate unitaries with queries.
An `Interface` presents such a function as an oracle on words. A circuit that computes its replies is then the standard
query (`Interface.actsOn`), and a circuit with queries to it is a simulator (`Interface.exists_simulator`). -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Compressed
open scoped Kronecker
set_option synthInstance.maxSize 2048

/-- The ideal object `law` is a uniformly random oracle of shape `σ`. -/
structure Interface (σ : Shape) (n : ℕ) {Z X Y : Type} [Add Y] (request : Z → σ.Request) (law : Law (X → Y)) where
  /-- A query with its response consists of control data in `Z` and of words. -/
  registers : X × Y ≃ Registers Z σ.Port n
  /-- The function that an oracle stands for. -/
  function : Oracle σ (Word n) → X → Y
  law_eq : ∀ φ, law.ex φ = (unif (Oracle σ (Word n))).ex fun O => φ (function O)
  /-- A query to the function is a query to the oracle. -/
  reply : ∀ O p,
    registers (p.1, p.2 + function O p.1) = ((registers p).1, O.reply (request (registers p).1) (registers p).2)

variable {σ : Shape} {n : ℕ} {Q Z P C W X Y : Type} [AddCommGroup Y] [Fintype W] [DecidableEq W]

/-- The query whose answer is `y`. -/
theorem Interface.reply_sub {request : Z → σ.Request} {law : Law (X → Y)} (I : Interface σ n request law) (O x y) :
    I.registers (x, y) = ((I.registers (x, y - I.function O x)).1,
      O.reply (request (I.registers (x, y - I.function O x)).1) (I.registers (x, y - I.function O x)).2) := by
  rw [← I.reply, sub_add_cancel]

theorem OracleCircuit.relay_computes (O : Oracle σ (Word n)) (request : σ.Request) (x : σ.Port → Word n)
    (m : OwnRegisters σ C W n) :
    (relay request).Computes O (withCaller x (blankRequest m)) (withCaller (O.reply request x) (blankRequest m)) := by
  refine Computes.congr (.append (T := [_]) (.linear ..) (.append (T := [_]) (.query _) (.linear ..))) ?_
  refine Prod.ext (by simp [Oracle.ask, withCaller, Function.Involutive.toPerm]) (funext ?_)
  rintro (_ | (_ | _) | _) <;> simp [Oracle.ask, withCaller, blankRequest, Oracle.reply, Function.Involutive.toPerm]

variable [Fintype Q] [DecidableEq Q] [Fintype Z] [DecidableEq Z] [Fintype P] [DecidableEq P] [Fintype C]
  [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-! ## Calls -/

theorem callWith_mulVec (O : Oracle σ (Word n)) (T : Z → OracleCircuit σ C (P ⊕ W)) (ψ) (a : Registers Z P n)
    (m : OwnRegisters σ C W n) :
    (callWith O T *ᵥ ψ) (a, m) = ((T a.1).op O *ᵥ fun u => ψ (callerEquiv.symm (a.1, u))) (withCaller a.2 m) :=
  (congrArg _ (callerEquiv.symm_apply_apply (a, m))).symm.trans (actsOn_callWith O T a.1 ψ _)

/-- Adding the register that only `relay` uses changes nothing. -/
theorem actsOn_callWith_besideRequest (O : Oracle σ (Word n)) (T : Z → OracleCircuit σ C (P ⊕ W)) :
    ActsOn (callWith O fun z => (T z).place (besideRequest σ C (P ⊕ W))) (Prod.map id blankRequest)
      (callWith O T) := by
  rintro ψ ⟨a, m⟩
  rw [Prod.map_apply, callWith_mulVec, callWith_mulVec]
  have placed := OracleCircuit.actsOn_place (besideRequest σ C (P ⊕ W)) O (default, Empty.elim) (T a.1)
  exact placed.congr (besideRequest_join · _) _ (withCaller a.2 m)

/-- A circuit that computes the replies of an oracle, and restores its memory, acts as the query to that oracle. -/
theorem Interface.actsOn {τ : Shape} {M : Type} [Fintype M] [DecidableEq M] {request : Z → τ.Request}
    {law : Law (X → Y)} (I : Interface τ n request law) {O : Oracle σ (Word n)} {F : Oracle τ (Word n)}
    {T : Z → OracleCircuit σ C (τ.Port ⊕ W)} {ι : M → OwnRegisters σ C W n}
    (h : ∀ z x m, (T z).Computes O (withCaller x (ι m)) (withCaller (F.reply (request z) x) (ι m))) :
    ActsOn (callWith O T) (Prod.map I.registers ι) (standardOracle (I.function F) ⊗ₖ 1) := by
  rintro ψ ⟨⟨x, y⟩, m⟩
  rw [kronecker_one_mulVec, standardOracle_mulVec, Prod.map_apply, I.reply_sub F x y, callWith_mulVec, (h ..).mulVec]
  exact congrArg ψ (callerEquiv.symm_apply_apply (I.registers (x, y - I.function F x), ι m))

/-! ## Simulators -/

/-- A family of circuits alternates unitaries with queries. -/
theorem CircuitFamily.exists_steps (n : ℕ) (T : CircuitFamily σ C W Z) :
    ∃ step : ℕ → Op (Z × OwnRegisters σ C W n), (∀ j, IsUnitary (step j)) ∧ ∀ O : Oracle σ (Word n),
      (controlled fun z => (T.given z).op O) =
        evolve (fun j => step (j + 1) * (1 : Op Z) ⊗ₖ basisMap O.ask) T.queries * step 0 := by
  induction T with
  | nil => exact ⟨fun _ => 1, fun _ => isUnitary_one, fun _ => controlled_one.trans (Matrix.mul_one _).symm⟩
  | cons S T ih =>
    obtain ⟨step, unitary, product⟩ := ih
    obtain _ | S := S
    · -- A query comes before all the unitaries.
      have count : queries (none :: T) = 1 + queries T := by simp [queries, add_comm]
      refine ⟨fun | 0 => 1 | j + 1 => step j, fun | 0 => isUnitary_one | j + 1 => unitary j, fun O => ?_⟩
      rw [count, evolve_add]
      simp only [Matrix.mul_one, evolve_succ, evolve_zero, add_comm 1]
      rw [← Matrix.mul_assoc, ← product, ← controlled_const, controlled_mul]
      rfl
    · -- A step becomes part of the first unitary.
      have count : queries (some S :: T) = queries T := by simp [queries]
      have first := IsIsometry.mul (unitary 0) (isIsometry_controlled fun z => (S z).isUnitary_op)
      refine ⟨fun | 0 => step 0 * controlled fun z => (S z).op n | j + 1 => step (j + 1),
        fun | 0 => first | j + 1 => unitary _, fun O => ?_⟩
      rw [count, ← Matrix.mul_assoc, ← product, controlled_mul]
      rfl

/-- The circuits `sim` with the oracle `O`, answering queries on the register `Q`. -/
@[reducible] def circuitOracle (e : Q ≃ Registers Z P n) (sim : Z → OracleCircuit σ C (P ⊕ W))
    (start : Ket (OwnRegisters σ C W n)) (O : Oracle σ (Word n)) : StatefulOracle Q where
  Memory := OwnRegisters σ C W n
  start := start
  call _ := (callWith O sim).submatrix (e.prodCongr (.refl _)) (e.prodCongr (.refl _))

theorem isValid_circuitOracle (e : Q ≃ Registers Z P n) (sim : Z → OracleCircuit σ C (P ⊕ W))
    {start : Ket (OwnRegisters σ C W n)} (state : IsState start) (O : Oracle σ (Word n)) :
    (circuitOracle e sim start O).IsValid :=
  ⟨state, fun _ => isUnitary_reindex (isUnitary_callWith O sim) _⟩

namespace Interface
variable {law : Law (X → Y)} (B : Interface σ n id law) (e : Q ≃ Registers Z P n) (T : CircuitFamily σ C (P ⊕ W) Z)

/-- The query register of the simulator is its port. -/
def port : (X × Y) × Registers C W n ≃ OwnRegisters σ C W n :=
  (B.registers.prodCongr (.refl _)).trans (Placement.mk (.refl _) (.refl _)).join

/-- The registers of a `Simulator`, as those of a circuit. -/
abbrev circuitRegisters : Q × (X × Y) × Registers C W n ≃ Z × OwnRegisters σ C (P ⊕ W) n :=
  (e.prodCongr B.port).trans callerEquiv

/-- A query of the circuit is a query of the `Simulator`. -/
theorem actsOn_ask (O : Oracle σ (Word n)) :
    ActsOn ((1 : Op Z) ⊗ₖ basisMap O.ask) (B.circuitRegisters e)
      ((1 : Op Q) ⊗ₖ (standardOracle (B.function O) ⊗ₖ (1 : Op (Registers C W n)))) := by
  rintro ψ ⟨a, ⟨x, y⟩, m⟩
  rw [one_kronecker_mulVec, one_kronecker_mulVec, kronecker_one_mulVec, standardOracle_mulVec]
  refine Eq.trans (congrArg _ ?_) (basisMap_mulVec_image O.ask_involutive.injective _
    (B.circuitRegisters e (a, (x, y - B.function O x), m)).2)
  exact congrArg (fun p : Registers σ.Request σ.Port n => withCaller (e a).2 ((p.1, m.1), Sum.elim p.2 m.2))
    (B.reply_sub O x y)

variable {start : Ket (OwnRegisters σ C W n)}

/-- The circuits are a simulator in the sense of the theorems. -/
theorem exists_simulator (state : IsState start) : ∃ S : Simulator Q (X × Y), S.queries = T.queries ∧
    ∀ (O) (D : QueryAlgorithm (Q ⊕ X × Y) Bool) (E),
      D.probAgainst ((S.withOracle (standardOracle (B.function O))).beside (standardOracle (B.function O))) E =
        D.probAgainst ((circuitOracle e T.given start O).beside (standardOracle (B.function O))) E := by
  obtain ⟨step, unitary, product⟩ := T.exists_steps n
  let g := B.circuitRegisters (C := C) (W := W) e
  let S : Simulator Q (X × Y) :=
    { Memory := Registers C W n
      start := start ∘ B.port
      start_isState := (normSq_comp_equiv _ _).trans state
      queries := T.queries
      step j := (step j).submatrix g g
      step_isUnitary j := isUnitary_reindex (unitary j) g }
  refine ⟨S, rfl, fun O D E => ?_⟩
  have query := isUnitary_standardOracle (B.function O)
  refine (probAgainst_renamed D (.refl _) ((S.isValid_withOracle query).beside query)
    ((isValid_circuitOracle e T.given state O).beside query) (B.port (C := C) (W := W)).injective (fun _ => rfl)
    (fun _ => ?_) E).symm
  -- The second interface is the same in both worlds.
  refine (ActsOn.eitherCall (e := id) (f := id) ?_ (ActsOn.kronecker (fun _ _ => rfl) B.port)).congr
    (by rintro ⟨_ | _, _⟩ <;> rfl)
  -- At the first, the two calls agree factor by factor.
  refine (ActsOn.submatrix (controlled fun z => (T.given z).op O) ((e.prodCongr (.refl _)).trans callerEquiv)).restrict
    (Equiv.injective _) ?_
  rw [product]
  exact (ActsOn.evolve (fun j => (ActsOn.submatrix (step (j + 1)) g).mul (B.actsOn_ask e O)) _).mul
    (.submatrix (step 0) g)

end Interface
end QuantumIdealCipher
