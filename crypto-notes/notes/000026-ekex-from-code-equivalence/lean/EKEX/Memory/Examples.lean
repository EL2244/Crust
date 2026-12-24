import EKEX.Definitions.Machines
import Shared.Quantum.Circuits.Gates

/-! # The machines can do what they should

One access looks up any table at an address taken from the input, however large the table is. What is written can be read back.
A quantum machine that makes no access behaves as the circuit with the same steps, and an access can be made idle. Classical
addressing destroys a superposition of addresses, and quantum addressing keeps it. -/

noncomputable section
namespace EKEX
open Complexity Function Matrix Shared.Quantum
variable {G : EKEX.GateSet} {n k : ℕ} {In : Type} [Bits In]

/-- The wires of one port, with some bits of the input as the address. -/
theorem exists_port (address : Fin k → Idx In) (table : Memory k) : ∃ (N : ℕ) (w : Port k ↪ Fin N) (input : Fin N → Option (Idx In)),
    ∀ x, (table.access ((fun i => (input i).elim false (wiresOf x)) ∘ w)).1 = table (wiresOf x ∘ address) :=
  ⟨_, (Fintype.equivFin (Port k)).toEmbedding, fun i => ((Fintype.equivFin (Port k)).symm i).elim (some ∘ address) fun _ => none,
    fun x => by simp [Memory.access, comp_def]⟩

theorem ClassicalMachine.looks_up (address : Fin k → Idx In) (table : Memory k) : ∃ M : ClassicalMachine k In n, M.steps.length = 1 ∧
    ∀ H x keys, M.strategy H x keys = if table (wiresOf x ∘ address) 0 then 1 else 0 := by
  obtain ⟨N, w, input, h⟩ := exists_port address table
  let data : Fin 64 ↪ Fin N := Embedding.inr.trans (Embedding.inr.trans w)
  exact ⟨⟨⟨N, input, [.access w data], data 0⟩, table⟩, rfl, fun H x keys =>
    congrArg (fun b : Bool => if b then (1 : ℝ) else 0) ((data.injective.extend_apply _ _ 0).trans (congrFun (h x) 0))⟩

theorem QuantumMachine.looks_up (address : Fin k → Idx In) (table : Memory k) : ∃ M : QuantumMachine G k In n, M.steps.length = 1 ∧
    ∀ addressing H x keys, M.strategy addressing H x keys = if table (wiresOf x ∘ address) 0 then 1 else 0 := by
  obtain ⟨N, w, input, h⟩ := exists_port address table
  have measured {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] (f : σ → σ) (see : σ → τ) (s : σ) (E : σ → Bool) :
      ∑ a, outcomeProb (basisMap f *ᵥ proj (see · = a) *ᵥ ket s) (E ·) = if E (f s) then 1 else 0 := by
    classical
    have one (a) : proj (see · = a) *ᵥ ket s = if see s = a then ket s else 0 := by
      ext y; by_cases e : y = s <;> by_cases e' : see s = a <;> simp [proj, ket_apply, e, e']
    rw [Fintype.sum_eq_single (see s) fun a ha => by rw [one, ite_eq_right ha.symm]; simp [outcomeProb], one, ite_eq_left rfl,
      basisMap_mulVec_ket, outcomeProb_ket]
  refine ⟨⟨⟨N, input, [.access w], w (.inr (.inr 0))⟩, table⟩, rfl, fun addressing H x keys => (measured _ _ _ _).trans ?_⟩
  exact congrArg (fun b : Bool => if b then (1 : ℝ) else 0)
    (((Embedding.inr.trans (Embedding.inr.trans w)).injective.extend_apply _ _ 0).trans (congrFun (h x) 0))

theorem QuantumMachine.of_circuit (E : QuantumEve G In n) (table : Memory k) (addressing : Addressing) :
    QuantumMachine.strategy ⟨⟨E.wires, E.input, E.steps.map .step, E.output⟩, table⟩ addressing = E.strategy := by
  have apart (U : Op (Fin E.wires → Bool)) (ψ) : onRegisters U (tensor ψ (ket table)) = tensor (U *ᵥ ψ) (ket table) := by
    ext s; simp only [onRegisters, tensor_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  have all (H) (steps : List (QuantumStep G n (Fin E.wires))) : ∀ keys ψ,
      QuantumOperation.run addressing H E.output (steps.map .step) keys (tensor ψ (ket table)) =
        QuantumStep.run H E.output steps keys ψ := by
    induction steps with
    | nil =>
      intro keys ψ
      simpa [QuantumOperation.run, QuantumStep.run] using outcomeProb_tensor ψ (ket table) (fun z => z E.output) fun _ => True
    | cons s steps ih =>
      intro keys ψ
      cases s <;> simp only [List.map_cons, QuantumOperation.run, QuantumStep.run, apart, ih, mulVec_mulVec]
  ext H x keys
  exact (congrArg _ (tensor_ket _ _)).symm.trans (all H E.steps keys (ket (E.start x)))

/-- An exchange through one port, and then a read through another. The read adds what was written if the addresses are equal, and the
old cell if they are not. -/
theorem reads_back (H : Hash) (keys : Keys n) (memory : Memory k) (z : Port k ⊕ Port k → Bool)
    (exchange : z (.inl (.inr (.inl ()))) = true) (read : z (.inr (.inr (.inl ()))) = false) (i : Fin 64) :
    let data : Fin 64 ↪ Port k := Embedding.inr.trans .inr
    ClassicalOperation.run H [.access .inl (data.trans .inl), .access .inr (data.trans .inr)] keys memory z (.inr (data i)) =
      (z (.inr (data i)) ^^ update memory (fun j => z (.inl (.inl j))) (fun j => z (.inl (data j))) (fun j => z (.inr (.inl j))) i) := by
  intro data
  have second (v : Cell) : extend (data.trans .inl) v z ∘ Sum.inr = z ∘ .inr :=
    overwrite_comp_of_disjoint (data.trans .inl) v z fun _ _ => Sum.inl_ne_inr
  simp only [ClassicalOperation.run, second]
  refine ((data.trans .inr).injective.extend_apply _ _ i).trans ?_
  simp only [Memory.access, Function.comp, exchange, read]; rfl

theorem accessAt_involutive {W : Type} (w : Port k ↪ W) : Involutive (accessAt w) := by
  rintro ⟨z, m⟩
  let data : Fin 64 ↪ W := Embedding.inr.trans (Embedding.inr.trans w)
  have named (z : W → Bool) (m) : accessAt w (z, m) = (overwrite data (m.access (z ∘ w)).1 z, (m.access (z ∘ w)).2) := rfl
  have port (v : Cell) : overwrite data v z ∘ w = Sum.elim (fun i => z (w (.inl i))) (Sum.elim (fun i => z (w (.inr (.inl i)))) v) := by
    ext (i | i | i)
    · exact overwrite_of_notMem data v z fun ⟨_, e⟩ => by cases w.injective e
    · exact overwrite_of_notMem data v z fun ⟨_, e⟩ => by cases w.injective e
    · exact overwrite_apply data v z i
  have twice : (m.access (z ∘ w)).2.access (overwrite data (m.access (z ∘ w)).1 z ∘ w) = (fun i => z (w (.inr (.inr i))), m) := by
    rw [port]
    cases e : z (w (.inr (.inl ()))) <;> simp [Memory.access, e]
  rw [named, named, twice, overwrite_overwrite]
  exact Prod.ext (overwrite_self data z) rfl

/-- A read into a data register in uniform superposition changes nothing. -/
theorem idle_access {W : Type} [Fintype W] [DecidableEq W] (w : Port k ↪ W) (ψ : Ket ((W → Bool) × Memory k))
    (read : ∀ s, s.1 (w (.inr (.inl ()))) = true → ψ s = 0)
    (uniform : ∀ z m (v : Cell), ψ (extend (fun i => w (.inr (.inr i))) v z, m) = ψ (z, m)) : basisMap (accessAt w) *ᵥ ψ = ψ := by
  refine (basisMap_mulVec_of_involutive (accessAt_involutive w) ψ).trans (funext fun s => ?_)
  change ψ (accessAt w s) = ψ s
  cases e : s.1 (w (.inr (.inl ())))
  · simp [accessAt, Memory.access, e, uniform]
  · rw [read s e, read (accessAt w s) ((extend_apply' _ _ _ (by simp)).trans e)]

/-- A Hadamard gate on a one-bit address, a read from an empty memory, and a second Hadamard gate. The address returns to 0 if it was
not measured, and is a fair coin if it was. -/
theorem addressing_matters (addressing : Addressing) (H : Hash) (keys : Keys n) :
    let hadamard : QuantumOperation G n 1 (Port 1) := .step (.gate ⟨.hadamard, G.hadamard, .inl⟩)
    QuantumOperation.run addressing H (.inl 0) [hadamard, .access (.refl _), hadamard] keys (ket (fun _ => false, fun _ _ => false)) =
      match addressing with | .quantum => 0 | .classical => 1 / 2 := by
  -- Only the address is ever in superposition.
  let lift (φ : Ket (Address 1)) : Ket ((Port 1 → Bool) × Memory 1) :=
    tensor (sideBySide φ (ket fun _ => false)) (ket fun _ _ => false)
  have start : ket (fun _ => false, fun _ _ => false) = lift (ket fun _ => false) := by
    simp only [lift, sideBySide_ket, tensor_ket]
    exact congrArg ket (Prod.ext (funext (by rintro (_ | _) <;> rfl)) rfl)
  have gate (U φ) : onRegisters (onWires .inl U) (lift φ) = lift (U *ᵥ φ) := by
    simp only [lift, ← onWires_inl_sideBySide]
    ext s; simp only [onRegisters, tensor_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  have access (a φ) : basisMap (accessAt (.refl _)) *ᵥ
      proj (fun s : (Port 1 → Bool) × Memory 1 => addressing.outcome (fun i => s.1 (Embedding.refl _ (.inl i))) = a) *ᵥ lift φ =
      lift fun x => if addressing.outcome x = a then φ x else 0 := by
    have fixed (φ s) (h : lift φ s ≠ 0) : accessAt (.refl _) s = s := by
      have empty : s.2 = fun _ _ => false := by_contra fun ne => right_ne_zero_of_mul h (ket_of_ne ne)
      have zero : ∀ i, s.1 (.inr i) = false :=
        congrFun (by_contra fun ne => right_ne_zero_of_mul (left_ne_zero_of_mul h) (ket_of_ne ne))
      have : s.2.access (s.1 ∘ Embedding.refl _) = (fun i => s.1 (.inr (.inr i)), s.2) := by simp [Memory.access, zero, empty]
      simp only [accessAt, this]
      exact Prod.ext (overwrite_self (Embedding.inr.trans .inr) s.1) rfl
    have measured : proj (fun s : (Port 1 → Bool) × Memory 1 => addressing.outcome (fun i => s.1 (Embedding.refl _ (.inl i))) = a) *ᵥ
        lift φ = lift fun x => if addressing.outcome x = a then φ x else 0 := by
      ext s; rw [proj_mulVec]; simp [lift, sideBySide, comp_def]
    rw [measured]
    generalize (fun x => if addressing.outcome x = a then φ x else 0) = χ
    have inv := accessAt_involutive (.refl (Port 1))
    refine (basisMap_mulVec_of_involutive inv _).trans (funext fun s => ?_)
    change lift χ (accessAt _ s) = _
    by_cases h : lift χ s = 0
    · by_cases h' : lift χ (accessAt (.refl _) s) = 0
      exacts [h'.trans h.symm, congrArg _ ((fixed χ _ h').symm.trans (inv s))]
    · rw [fixed χ s h]
  have finish (φ) : (outcomeProb (lift φ) fun s => s.1 (.inl 0)) = ∑ x : Address 1, if x 0 then ‖φ x‖ ^ 2 else 0 := by
    have : proj (fun s : (Port 1 → Bool) × Memory 1 => s.1 (.inl 0)) *ᵥ lift φ = lift (proj (· 0) *ᵥ φ) := by
      ext s; rw [proj_mulVec]; simp [lift, sideBySide, proj_mulVec]
    rw [outcomeProb_eq_normSq, this, normSq_tensor, normSq_sideBySide, normSq_ket, normSq_ket, mul_one, mul_one,
      ← outcomeProb_eq_normSq, outcomeProb_eq]
  have two {M : Type} [AddCommMonoid M] (f : Address 1 → M) : ∑ x, f x = f (fun _ => true) + f fun _ => false := by
    rw [show (Finset.univ : Finset (Address 1)) = {fun _ => true, fun _ => false} by decide, Finset.sum_pair (by decide)]
  have half : (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]; simp
  simp only [QuantumOperation.run, PlacedGate.op, start, gate, access, finish]
  generalize (((√2)⁻¹ : ℝ) : ℂ) = r at half
  cases addressing <;> simp [mulVec, dotProduct, two, oneQubit, ket_apply, Addressing.outcome, funext_iff, half]
  norm_num

end EKEX
