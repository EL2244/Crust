import OneWayToHiding.Memory.Gadgets
import Shared.LinearAlgebra.Spectral

/-! # Any other gate, on wires chosen by an address

The paper counts gates only for its own gate set. For any other gate we would like to fetch its qubits and a control, but the
controlled gate may have four qubits. So we apply the gate in any case, to a bench that rests in one of its eigenvectors. If
nothing has been fetched, the only effect is a known phase, which we take back. This makes twelve gates. -/

noncomputable section
namespace OneWayToHiding.Memory
open Matrix Shared.Quantum Function
variable {a b m : ℕ} {Q C K α ι κ : Type}

/-- The spectral theorem for a unitary, from that for its real and imaginary parts, which commute. -/
theorem exists_eigenbasis [Fintype ι] [DecidableEq ι] {U : Op ι} (hU : IsUnitary U) :
    ∃ (V : Op ι) (phase : ι → ℂ), IsUnitary V ∧ U * V = V * diagonal phase := by
  have := isStarNormal_of_mem_unitary (isUnitary_iff_mem.1 hU)
  obtain ⟨V, hV, d, parts⟩ := exists_simultaneous_diagonalization (A := ![(realPart U : Op ι), imaginaryPart U])
    (Fin.forall_fin_two.2 ⟨(realPart U).2, (imaginaryPart U).2⟩) (by simp [(Commute.realPart_imaginaryPart U).eq])
  have re : (realPart U : Op ι) * V = _ := (parts 0).mul_eq
  have im : (imaginaryPart U : Op ι) * V = _ := (parts 1).mul_eq
  refine ⟨V, fun i => d 0 i + Complex.I * d 1 i, isUnitary_iff_mem.2 hV, ?_⟩
  rw [← realPart_add_I_smul_imaginaryPart U, add_mul, Matrix.smul_mul, re, im, ← Matrix.mul_smul, ← mul_add, ← diagonal_smul,
    diagonal_add]
  rfl

/-- A unitary on at most three qubits. -/
structure SmallGate extends QGate where
  mem : toQGate ∈ gatesOn 3

namespace SmallGate
variable (g : SmallGate)

def inv : SmallGate := ⟨g.toQGate.inv, g.mem.1, IsIsometry.conjTranspose g.mem.2⟩

/-- Its eigenvectors, as the columns of a unitary. The bench uses the one in the column of the string of zeros. -/
def basis : Op (Bits g.arity) := (exists_eigenbasis g.mem.2).choose

def phase : Bits g.arity → ℂ := (exists_eigenbasis g.mem.2).choose_spec.choose

theorem isUnitary_basis : IsUnitary g.basis := (exists_eigenbasis g.mem.2).choose_spec.choose_spec.1

theorem mul_basis : g.matrix * g.basis = g.basis * diagonal g.phase := (exists_eigenbasis g.mem.2).choose_spec.choose_spec.2

theorem star_phase_mul (x : Bits g.arity) : star (g.phase x) * g.phase x = 1 := by
  have unitary := (IsIsometry.conjTranspose g.isUnitary_basis).mul (IsIsometry.mul g.mem.2 g.isUnitary_basis)
  rw [g.mul_basis, ← Matrix.mul_assoc, g.isUnitary_basis.conjTranspose_mul, Matrix.one_mul] at unitary
  simpa using congrFun (congrFun unitary.conjTranspose_mul x) x

/-- Its places on the bench. -/
def place (i : Fin g.arity) : Place a b m := .gate (![.target, .first, .second] (i.castLE g.mem.1))

theorem place_injective : Injective (g.place : _ → Place a b m) := fun i j h =>
  have roles : ∀ i j : Fin 3, ![Role.target, .first, .second] i = ![.target, .first, .second] j → i.1 = j.1 := by decide
  Fin.ext (roles _ _ (Place.gate.inj h))

def bench : Fin g.arity ↪ Q ⊕ Work a b m :=
  ⟨fun i => .inr (.bench (g.place i)), fun _ _ h => g.place_injective (Ancilla.bench.inj (Sum.inr.inj h))⟩

end SmallGate

variable [Fintype Q] [DecidableEq Q]

/-- Work on the bench does not change the address. -/
theorem Fetch.Selects.onBench {F : Fetch Q (Control m) (Place a b m) α ι} {A : α} {Ψ : Ket (Q ⊕ Work a b m → Bool)}
    (h : F.Selects A Ψ) (g : SmallGate) (M : Op (Bits g.arity)) : F.Selects A (onWires g.bench M *ᵥ Ψ) := fun x hx => by
  have same (v) : F.reads (overwrite g.bench v x) = F.reads x :=
    congrArg F.address.read (overwrite_comp_of_disjoint g.bench v x (u := fun t => .inr (.control t)) fun _ _ => nofun)
  rw [onWires_mulVec, show (fun v => Ψ (overwrite g.bench v x)) = 0 from funext fun v => h _ (by rwa [same]), mulVec_zero]
  rfl

variable (address : Address (Control m) α) (g : SmallGate) (wires : α → Option (Fin g.arity ↪ Q))

/-- Apply `g` to the qubits of hers that the address names, if it names any. -/
def placeGate : Program a b (Q ⊕ Work a b m) :=
  [.gate (onWires g.bench g.basis)] ++
  (fetchRegister address g.place g.place_injective wires).around [.gate (onWires g.bench g.matrix)] ++
  [.gate (onWires g.bench g.basisᴴ)] ++
  applyIf address (fun A => (wires A).isNone) .flag (star (g.phase fun _ => false) • 1)

/-- The address does not include the flag, on which we put the phase. -/
def Address.IgnoresFlag (a : ℕ) : Prop :=
  ∀ (r : Registers a m) v, address.read (r.set .flag v).control = address.read r.control

variable (O side : Oracle a b) (S : Set (Bits a)) (r : Registers a m) (ψ : Ket (Q → Bool))

theorem op_onBench {M : Op (Bits g.arity)} (hM : IsUnitary M) :
    Program.op O side S [.gate (onWires (g.bench : _ ↪ Q ⊕ Work a b m) M)] = onWires g.bench M := by
  rw [Program.op_cons, Program.op_nil, one_mul, (isGate_onWires (by simpa using g.mem.1) g.bench hM).op_gate]

/-- While the bench holds the eigenvector, the gate acts on her qubits or gives its phase. -/
theorem around_eigenvector (y : Bits b) :
    ((fetchRegister address g.place g.place_injective wires).around [.gate (onWires g.bench g.matrix)]).op O side S *ᵥ
      onWires g.bench g.basis *ᵥ withAncilla ψ (r.ancillas y) = onWires g.bench g.basis *ᵥ withAncilla
        ((wires (address.read r.control)).elim ((g.phase fun _ => false) • ψ) (onWires · g.matrix *ᵥ ψ)) (r.ancillas y) := by
  set F := fetchRegister (a := a) (b := b) address g.place g.place_injective wires
  have selects (φ : Ket (Q → Bool)) : F.Selects (address.read r.control) (withAncilla φ (r.ancillas y)) :=
    F.selects_withAncilla φ rfl
  refine F.around_mulVec _ ((selects _).onBench g _) ((selects _).onBench g _) ?_
  have fetched : g.bench.trans (F.swaps (address.read r.control)).toEmbedding =
      (wires (address.read r.control)).elim g.bench (·.trans Embedding.inl) := Embedding.ext fun i => by
    refine (F.swaps_bench _ i).trans ?_
    simp only [F, Fetch.entry, fetchRegister]
    cases wires (address.read r.control) <;> rfl
  rw [op_onBench g O side S g.mem.2, onWires_onWires, fetched, mulVec_mulVec]
  rcases wires (address.read r.control) with _ | w
  · rw [Option.elim_none, ← onWires_mul, g.mul_basis, onWires_mul, ← mulVec_mulVec, onWires_diagonal]
    refine congrArg _ (ext_elim fun z c => ?_)
    rw [mulVec_diagonal, withAncilla_elim, withAncilla_elim]
    split_ifs with rests
    · rw [rests]; rfl
    · exact mul_zero _
  · rw [Option.elim_some, onWires_comm _ _ g.bench _ fun _ _ => Sum.inl_ne_inr, ← mulVec_mulVec, ← onWires_onWires]
    exact congrArg _ (onWires_inl_sideBySide ..)

theorem placeGate_held (ignores : address.IgnoresFlag a) : (placeGate address g wires).op O side S *ᵥ held b r ψ =
    held b r ((wires (address.read r.control)).elim ψ (onWires · g.matrix *ᵥ ψ)) := by
  have unit := g.star_phase_mul fun _ => false
  have unitary : IsUnitary (star (g.phase fun _ => false) • (1 : Op Bool)) := by
    rw [IsUnitary, IsIsometry, conjTranspose_smul, conjTranspose_one, star_star, Matrix.mul_smul, mul_one,
      smul_smul, unit, one_smul]
  rw [placeGate, Program.op_append, ← mulVec_mulVec, mulVec_held (r' := r) fun y => by
    rw [Program.op_append, Program.op_append, op_onBench g O side S g.isUnitary_basis,
      op_onBench g O side S (IsIsometry.conjTranspose g.isUnitary_basis), ← mulVec_mulVec, ← mulVec_mulVec, around_eigenvector,
      mulVec_mulVec, ← onWires_mul, g.isUnitary_basis.conjTranspose_mul, onWires_one, one_mulVec],
    applyIf_held address O side S r _ unitary fun v => by rw [ignores]]
  rcases wires (address.read r.control) with _ | w
  · generalize (g.phase fun _ => false) = c, star (g.phase fun _ => false) = c' at unit
    rcases r with ⟨_, _, _ | _⟩ <;> simp [held_smul, smul_smul, unit]
  · rfl

end OneWayToHiding.Memory
