import EKEM.Machine.Blocks
import Shared.Quantum.Circuits.Reversible

/-! # Pieces of program that permute the basis states

The permutation may depend on the hash function and on the classical memory. -/

noncomputable section
namespace EKEM.Machine
open Matrix Shared.Quantum Function

variable {P Array Qubit ι κ : Type}

/-- Add the bits `y` to the qubits `e`. -/
def xorInto (e : ι ↪ Qubit) (y : ι → Bool) (z : Qubit → Bool) : Qubit → Bool := overwrite e (fun j => z (e j) ^^ y j) z

section
variable {e : ι ↪ Qubit} {y : ι → Bool} {z : Qubit → Bool} {q : Qubit}

@[simp] theorem xorInto_apply (j : ι) : xorInto e y z (e j) = (z (e j) ^^ y j) := overwrite_apply ..

theorem xorInto_of_notMem (h : q ∉ Set.range e) : xorInto e y z q = z q := overwrite_of_notMem _ _ _ h

@[simp] theorem xorInto_xorInto : xorInto e y (xorInto e y z) = z := funext fun q => by
  by_cases h : q ∈ Set.range e
  · obtain ⟨j, rfl⟩ := h
    simp
  · rw [xorInto_of_notMem h, xorInto_of_notMem h]

end

/-- What a query to `f` on the qubits `w` does to a basis state. -/
def answered (w : ι ⊕ κ ↪ Qubit) (f : (ι → Bool) → κ → Bool) (z : Qubit → Bool) : Qubit → Bool :=
  xorInto (.trans .inr w) (f fun i => z (w (.inl i))) z

theorem answered_inl (w : ι ⊕ κ ↪ Qubit) (f z i) : answered w f z (w (.inl i)) = z (w (.inl i)) :=
  xorInto_of_notMem fun ⟨_, eq⟩ => Sum.inr_ne_inl (w.injective eq)

theorem answered_inr (w : ι ⊕ κ ↪ Qubit) (f z j) :
    answered w f z (w (.inr j)) = (z (w (.inr j)) ^^ f (fun i => z (w (.inl i))) j) :=
  xorInto_apply (e := .trans .inr w) j

theorem involutive_answered (w : ι ⊕ κ ↪ Qubit) (f) : Involutive (answered w f) := fun z => by
  rw [answered, funext (answered_inl w f z), answered, xorInto_xorInto]

variable [Fintype Qubit] [DecidableEq Qubit] {s t : ℕ}

theorem onWires_xorOracle [Fintype ι] [Fintype κ] (w : ι ⊕ κ ↪ Qubit) (f) :
    onWires w (xorOracle f) = basisMap (answered w f) := by
  rw [xorOracle, onWires_basisMap]
  refine congrArg _ (funext fun z => ((eq_overwrite_iff ..).2 ⟨fun q hq => ?_, funext ?_⟩).symm)
  · exact xorInto_of_notMem fun ⟨_, eq⟩ => hq ⟨_, eq⟩
  · rintro (i | j)
    exacts [answered_inl w f z i, answered_inr w f z j]

theorem basisMap_mulVec {π : (Qubit → Bool) → Qubit → Bool} (h : Involutive π) (ψ : Ket (Qubit → Bool)) (z) :
    (basisMap π *ᵥ ψ) z = ψ (π z) := by
  rw [← basisMap_mulVec_image h.injective ψ (π z), h]

/-- A piece of `t` steps leaves the memory alone and applies `U` to the qubits. -/
def Applies (t : ℕ) (U : Hash → Memory Array → Op (Qubit → Bool)) : Prop :=
  Block t ∅ (fun _ _ M => M) fun H _ M ψ => U H M *ᵥ ψ

/-- Add the bit `b` to the qubit `q`. -/
def flipIf (q : Qubit) (b : Bool) (z : Qubit → Bool) : Qubit → Bool := update z q (z q ^^ b)

omit [Fintype Qubit] in
theorem involutive_flipIf (q : Qubit) (b : Bool) : Involutive (flipIf q b) := fun _ => by simp [flipIf]

omit [Fintype Qubit] in
theorem answered_single (w : ι ⊕ Fin 1 ↪ Qubit) (f z) :
    answered w f z = flipIf (w (.inr 0)) (f (fun i => z (w (.inl i))) 0) z := by
  funext q
  by_cases eq : q = w (.inr 0)
  · rw [eq, answered_inr, flipIf, update_self]
  · rw [flipIf, update_of_ne eq, answered, xorInto_of_notMem]
    rintro ⟨j, rfl⟩
    exact eq (congrArg (fun j : Fin 1 => w (.inr j)) (Subsingleton.elim j 0))

namespace Applies
variable {U V : Hash → Memory Array → Op (Qubit → Bool)}

theorem mul (hU : Applies s U) (hV : Applies t V) : Applies (s + t) fun H M => V H M * U H M := by
  simpa only [Applies, mulVec_mulVec] using hU.seq hV

theorem gate (g : PlacedGate toffoliHadamard Qubit) : Applies 1 fun _ (_ : Memory Array) => g.op :=
  Block.step (.gate g) trivial (fits_of_elementary rfl) fun _ _ _ => .refl

theorem circuit (C : QCircuit toffoliHadamard Qubit) : Applies C.length fun _ (_ : Memory Array) => C.op := by
  induction C with
  | nil => simpa only [Applies, QCircuit.op_nil, one_mulVec] using Block.skip
  | cons g C ih => exact ((gate g).mul ih).mono (by simp [Nat.add_comm]) le_rfl

/-- A NOT gate that is jumped over unless the cell holds 1. -/
theorem notIf (c : Cell Array) (q : Qubit) : Applies 2 fun _ M => basisMap (flipIf q (M c)) := by
  let g : PlacedGate toffoliHadamard Qubit := ⟨.not, .inl rfl, wire₁ q⟩
  refine ⟨fun _ _ _ => .refl, ((HasChart.step (.jump c none) (fits_of_elementary rfl) id).seq
    (bif · then none else some ()) (gate g).chart).mono le_rfl ?_⟩
  rintro H input V₀ V ⟨V₁, jump, passes, flips⟩
  refine ⟨fun M u rest => Nat.add_assoc 1 1 u ▸ jump.halts M (1 + u) fun _ => ?_,
    fun M ψ r rest => jump.deterministic trivial ?_⟩
  · simp only [Instr.jumps]
    cases M c
    exacts [Passes.refl M u rest, passes M u rest]
  · simp only [Instr.jumps]
    dsimp only at rest
    generalize M c = b at rest
    cases b
    · rwa [show flipIf q false = id from funext fun _ => by simp [flipIf], basisMap_id, one_mulVec] at rest
    · have : g.op = basisMap (flipIf q true) := (onWires_not _).trans (congrArg _ (funext fun _ => by simp [flipIf, g]))
      exact flips M ψ r (by rwa [← this] at rest)

end Applies

variable (H : P → Hash) (M : P → Memory Array)

/-- In every situation, `t` steps take the basis state `f` to `g`, and `t` steps take it back. -/
def Takes (t : ℕ) (f g : P → Qubit → Bool) : Prop :=
  ∃ U V, Applies t U ∧ Applies t V ∧
    ∀ p, U (H p) (M p) *ᵥ ket (f p) = ket (g p) ∧ V (H p) (M p) *ᵥ ket (g p) = ket (f p)

namespace Takes
variable {H M} {f g g' k : P → Qubit → Bool}

theorem symm : Takes H M t f g → Takes H M t g f
  | ⟨U, V, hU, hV, h⟩ => ⟨V, U, hV, hU, fun p => (h p).symm⟩

theorem trans : Takes H M s f g → Takes H M t g k → Takes H M (s + t) f k
  | ⟨_, _, hU, hV, h⟩, ⟨_, _, hU', hV', h'⟩ =>
    ⟨_, _, hU.mul hU', Nat.add_comm .. ▸ hV'.mul hV, fun p => by simp only [← mulVec_mulVec, h p, h' p, and_self]⟩

theorem cast (h : Takes H M s f g) (le : s ≤ t) (eq : ∀ p, g p = g' p) : Takes H M t f g' :=
  let ⟨U, V, hU, hV, h⟩ := h
  ⟨U, V, hU.mono le le_rfl, hV.mono le le_rfl, fun p => eq p ▸ h p⟩

theorem of_gates (h : ReversiblyTakes f g t) : Takes H M t f g := by
  have sub := reversibleGates_subset
  obtain ⟨D, hD, back⟩ := h.symm
  obtain ⟨C, hC, forth⟩ := h
  exact ⟨fun _ _ => (C.ofSubset sub).op, fun _ _ => (D.ofSubset sub).op, (Applies.circuit _).mono (by simpa) le_rfl,
    (Applies.circuit _).mono (by simpa) le_rfl, fun p => by simp only [QCircuit.op_ofSubset, forth, back, and_self]⟩

theorem of_involutive {π : Hash → Memory Array → (Qubit → Bool) → Qubit → Bool}
    (h : Applies t fun H M => basisMap (π H M)) (inv : ∀ H M, Involutive (π H M)) :
    Takes H M t f fun p => π (H p) (M p) (f p) :=
  ⟨_, _, h, h, fun p => by simp only [basisMap_mulVec_ket, inv _ _ _, and_self]⟩

theorem query {a b : ℕ} (w : Fin a ⊕ Fin b ↪ Qubit) (ha : a ≤ 2 * maxQuery) (hb : b ≤ 2 * maxQuery) :
    Takes H M (solverSteps (.query false a b)) f fun p => answered w (fun x j => H p (.ofFn x) j) (f p) := by
  refine of_involutive (π := fun H _ => answered w fun x j => H (.ofFn x) j) ?_ fun _ _ => involutive_answered w _
  simp only [← onWires_xorOracle]
  exact Block.step (.superposedHash a b w) trivial (by rintro _ _ _ ⟨⟩; exact ⟨ha, hb⟩) fun _ _ _ => .refl

end Takes

end EKEM.Machine
