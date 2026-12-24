import QuantumLubyRackoff.Pseudorandom.Substitution
import Shared.Cryptography.Pseudorandom.OracleCircuits
import Shared.Quantum.Circuits.Reversible

/-! # Any Boolean circuit can answer queries in superposition

This is Bennett's construction for circuits with an oracle. We compute each wire into spare qubits, add the outputs to the
response register, and compute the wires a second time to erase them. It is more general than the circuit of `Rounds.lean`,
but too wasteful for the 9 or 7 calls of Corollary 13.1. -/

noncomputable section
namespace QuantumLubyRackoff.Reduction
open Matrix Function Shared.Quantum
open Complexity (Bits Idx bit len F2 Faithful LinearBits HasCirc IsProj)
open Cryptography (OracleWires HasOracleCirc)
variable {gates : Set QGate} {X Y U P κ μ τ : Type} [Bits X] [Bits Y] [Bits U] [Fintype κ] [DecidableEq κ] [Fintype μ]
  [DecidableEq μ] [Fintype τ] [DecidableEq τ] {a b s : ℕ}

/-- An element of F₂ can be read back from the qubit that holds it. -/
theorem bit_eq_ite : ∀ b : F2, b = if decide (b = 1) = true then 1 else 0 := by decide

variable (gates) in
/-- In every situation `p`, one circuit with the oracle `O p` reads the string `v p` and adds `u p` to another register. It has
at most `size` gates and spare qubits. -/
def Adds (O : P → X → Y) (size : ℕ) (v : P → κ → Bool) (u : P → μ → Bool) : Prop :=
  ∃ (Spare : Type) (_ : Fintype Spare) (_ : DecidableEq Spare) (length : ℕ), length + Fintype.card Spare ≤ size ∧
    Takes gates (fun p : P × (μ → Bool) => O p.1) length length
      (fun p => Sum.elim (Sum.elim (v p.1) p.2) fun _ : Spare => false)
      fun p => Sum.elim (Sum.elim (v p.1) fun k => xor (p.2 k) (u p.1 k)) fun _ => false

namespace Adds
variable {O : P → X → Y} {v : P → κ → Bool}

/-- A circuit that asks nothing. -/
theorem circuit (hG : IsGateSet gates) {g : (κ → Bool) → Idx U → F2} (h : HasCirc g s) {u : P → U}
    (same : ∀ p j, bit j (u p) = g (v p) j) : Adds gates O (9 * s + len U) v fun p => toBools (u p) := by
  have boolean : HasCirc (fun z j => decide (g z j = 1)) s := by
    obtain ⟨n, le, wires, built, outputs⟩ := h
    refine ⟨n, le, wires, built, fun j => Set.mem_of_eq_of_mem (funext fun z => ?_) (outputs ⟨j.1, ()⟩)⟩
    exact (bit_eq_ite (g z j.1)).symm
  obtain ⟨C, short, -, correct⟩ := implementable_xorOracle hG.contains boolean
  refine ⟨Fin s, inferInstance, inferInstance, C.length, ?_, C.map .gate, by simp, by simp, fun p => ?_⟩
  · rw [Complexity.card_idx] at short
    rw [Fintype.card_fin]
    omega
  · rw [run, QOracleCircuit.op_map_gate, ← sideBySide_ket, ← zeros, correct.mulVec_eq, xorOracle, basisMap_mulVec_ket, zeros,
      sideBySide_ket]
    simp only [toBools, same]
    rfl

/-- One call. -/
theorem call [Faithful X] (x : P → X) :
    Adds gates O 1 (fun p => Sum.elim (v p) (toBools (x p))) fun p => toBools (O p (x p)) := by
  refine ⟨Empty, inferInstance, inferInstance, 1, by simp, .call (x ·.1) (fun i => .inl (.inl (.inr i))) (fun k => .inl (.inr k))
    (by rintro (_ | _) (_ | _) <;> simp) (fun _ _ => rfl) (fun _ _ => rfl) ?_⟩
  rintro p ((_ | k) | _) other
  exacts [rfl, (other k rfl).elim, rfl]

/-- Compute `u`, use it, and erase it. -/
theorem share {u : P → μ → Bool} {t : P → τ → Bool} (first : Adds gates O a v u)
    (second : Adds gates O b (fun p => Sum.elim (v p) (u p)) t) : Adds gates O (2 * a + Fintype.card μ + b) v t := by
  obtain ⟨S, _, _, l, fits, first⟩ := first
  obtain ⟨S', _, _, l', fits', second⟩ := second
  let state (y : P × (τ → Bool) → τ → Bool) (z : P → μ → Bool) (p : P × (τ → Bool)) : (κ ⊕ τ) ⊕ μ ⊕ S ⊕ S' → Bool :=
    Sum.elim (Sum.elim (v p.1) (y p)) (Sum.elim (z p.1) fun _ => false)
  have toggle (y z) : Takes gates (fun p => O p.1) l l (state y z) (state y fun p k => xor (z p k) (u p k)) := by
    refine (first.comp fun p : P × (τ → Bool) => (p.1, z p.1)).embed
      (Sum.elim (Sum.map .inl .inl) fun i => .inr (.inr (.inl i))) (by rintro ((_ | _) | _) ((_ | _) | _) <;> simp)
      (by rintro p ((_ | _) | _) <;> rfl) (by rintro p ((_ | _) | _) <;> rfl) ?_
    rintro p (_ | k | _) other
    exacts [rfl, (other (.inl (.inr k)) rfl).elim, rfl]
  have use : Takes gates (fun p => O p.1) l' l' (state (·.2) u) (state (fun p k => xor (p.2 k) (t p.1 k)) u) := by
    refine second.embed (Sum.elim (Sum.elim (Sum.map .inl .inl) fun k => .inl (.inr k)) fun i => .inr (.inr (.inr i)))
      (by rintro (((_ | _) | _) | _) (((_ | _) | _) | _) <;> simp) (by rintro p (((_ | _) | _) | _) <;> rfl)
      (by rintro p (((_ | _) | _) | _) <;> rfl) ?_
    rintro p ((_ | k) | _) other
    exacts [rfl, (other (.inl (.inr k)) rfl).elim, rfl]
  have compute := toggle (·.2) fun _ _ => false
  have erase := toggle (fun p k => xor (p.2 k) (t p.1 k)) u
  simp only [Bool.false_xor, Bool.xor_self] at compute erase
  refine ⟨μ ⊕ S ⊕ S', inferInstance, inferInstance, l + l' + l, by simp only [Fintype.card_sum]; omega,
    ((compute.trans use).trans erase).rename (.refl _) ?_ ?_⟩ <;> rintro p (_ | _ | _) <;> rfl

theorem mono {u : P → μ → Bool} : Adds gates O a v u → a ≤ b → Adds gates O b v u
  | ⟨S, _, _, l, fits, h⟩, le => ⟨S, _, _, l, fits.trans le, h⟩

end Adds

/-! ## From the last wire back to the first -/

variable {X' Y' : Type} [Bits X'] [Bits Y'] {W : Set ((X' → Y') → X → F2)} {v : (X' → Y') × X → κ → Bool}

/-- Each of the wires `W` is a constant or is held in one of the qubits of `v`. -/
def Holds (v : (X' → Y') × X → κ → Bool) (W : Set ((X' → Y') → X → F2)) : Prop :=
  ∀ w ∈ W, ∃ read : (κ → Bool) → F2, IsProj read ∧ ∀ p, w p.1 p.2 = read (v p)

omit [Bits X] [Bits X'] [Bits Y'] [DecidableEq κ] in
theorem Holds.insert (h : Holds v W) (u : (X' → Y') → X → U) (j : Idx U) :
    Holds (fun p => Sum.elim (v p) (toBools (u p.1 p.2))) (insert (fun O x => bit j (u O x)) W) := by
  rintro w (rfl | old)
  · exact ⟨_, (IsProj.apply (δ := fun _ : κ ⊕ Idx U => Bool) (.inr j)).bit (), fun p => bit_eq_ite (bit j (u p.1 p.2))⟩
  · obtain ⟨read, free, same⟩ := h w old
    exact ⟨fun z => read fun k => z (.inl k), free.comp (.pi fun k => IsProj.apply (δ := fun _ : κ ⊕ Idx U => Bool) (.inl k)), same⟩

theorem Holds.copy (h : Holds v W) (hG : IsGateSet gates) {u : (X' → Y') → X → U} (wires : ∀ j, (fun O x => bit j (u O x)) ∈ W) :
    Adds gates Prod.fst (len U) v fun p => toBools (u p.1 p.2) := by
  choose read free same using fun j => h _ (wires j)
  exact (Adds.circuit hG ((IsProj.pi (f := fun z j => read j z) free).hasCirc (s := 0)) fun p j => same j p).mono (by omega)

/-- What can be added with the help of all the wires can be added from the input alone. -/
theorem adds_of_wires [Faithful X'] (hG : IsGateSet gates) (built : OracleWires s W) {t : (X' → Y') × X → τ → Bool}
    (rest : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (v : _ → κ → Bool), Holds v W → Adds gates Prod.fst b v t) :
    Adds gates Prod.fst (s * (6 * len X' + len Y' + 21) + b) (fun p => toBools p.2) t := by
  induction built generalizing b with
  | start =>
    refine (rest _ _ ?_).mono (Nat.le_add_left _ _)
    rintro _ ⟨_, ⟨i, rfl⟩ | ⟨c, rfl⟩, rfl⟩
    · exact ⟨_, (IsProj.apply (δ := fun _ : Idx X => Bool) i).bit (), fun p => bit_eq_ite (bit i p.2)⟩
    · exact ⟨_, .const c, fun _ => rfl⟩
  | @gate s W x y op _ hx hy ih =>
    rw [add_one_mul, Nat.add_assoc]
    refine ih fun κ _ _ v holds => ?_
    obtain ⟨readX, freeX, sameX⟩ := holds x hx
    obtain ⟨readY, freeY, sameY⟩ := holds y hy
    have gate : HasCirc (fun z => Complexity.bits (op (readX z) (readY z))) 1 :=
      (Complexity.hasCirc_bits (f := fun z => op (readX z) (readY z))).2 (IsProj.op op freeX freeY)
    have wire : Adds gates Prod.fst (9 * 1 + len F2) v fun p => toBools (op (x p.1 p.2) (y p.1 p.2)) :=
      .circuit hG gate fun p _ => by rw [sameX, sameY]; rfl
    exact (wire.share (rest _ _ (holds.insert (U := F2) (fun O z => op (x O z) (y O z)) ()))).mono
      (by rw [Complexity.card_idx, show len F2 = 1 by simp]; omega)
  | @query s W x j _ wires ih =>
    rw [add_one_mul, Nat.add_assoc]
    refine ih fun κ _ _ v holds => ?_
    have question : Adds gates Prod.fst (len X') v fun p => toBools (x p.1 p.2) := holds.copy (u := x) hG wires
    have answer := question.share (Adds.call (gates := gates) (O := Prod.fst) (v := v) fun p : (X' → Y') × X => x p.1 p.2)
    exact (answer.share (rest _ _ (holds.insert (fun O z => O (x O z)) j))).mono (by simp only [Complexity.card_idx]; omega)

/-- A Boolean circuit that computes `T F` with the oracle `F` gives a quantum circuit that answers queries to `T F`. -/
theorem Answers.of_circuit [Faithful X'] [AddCommGroup Y] [LinearBits Y] (hG : IsGateSet gates) {T : (X' → Y') → X → Y}
    (h : HasOracleCirc T s) (size : s * (6 * len X' + len Y' + 21) + len Y ≤ b) : Answers gates T b b := by
  obtain ⟨s', le, W, built, outputs⟩ := h
  obtain ⟨Spare, _, _, length, fits, takes⟩ := (adds_of_wires hG built fun _ _ _ _ holds => holds.copy hG outputs).mono
    (le_trans (by gcongr) size)
  refine ⟨Spare, _, _, length, fits, .mono (q := length) ?_ (by omega) le_rfl⟩
  refine (takes.comp fun p : (X' → Y') × X × Y => ((p.1, p.2.1), toBools p.2.2)).rename (.refl _) (fun _ _ => rfl) ?_
  rintro p ((_ | k) | _)
  exacts [rfl, toBools_add _ _ k, rfl]

end QuantumLubyRackoff.Reduction
