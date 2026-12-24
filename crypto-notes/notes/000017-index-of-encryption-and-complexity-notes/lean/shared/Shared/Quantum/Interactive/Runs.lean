import Shared.Quantum.Definitions.PublicKey
import Shared.Quantum.Circuits.Basic
import Shared.Complexity.Bits.Projection
import Shared.Probability.Basic

/-! # Runs of a quantum circuit with a classical oracle

A run splits into finitely many branches, whose probabilities add up to that of the state from which it starts. So the numbers
that the chosen-ciphertext game defines are probabilities, and they are linear in whatever follows the run. -/

noncomputable section
namespace Shared.Quantum
open Matrix Complexity Cryptography

namespace Interactive
variable {G : Set QGate} {n q : ℕ} {X κ : Type} [Bits X]

theorem isState_of_allows {advice : Advice} {σ : Ket (Fin n → Bool)} (h : advice.Allows σ) : IsState σ := by
  cases advice
  · rw [show σ = zeros from h]
    exact isState_ket _
  · exact h

/-! ## Writing -/

/-- The string that has the bits of `x` in the positions `w`, and zeros elsewhere. -/
def placeBits (w : Idx X ↪ Fin n) (x : X) : Fin n → Bool := overwrite w (toBools x) fun _ => false

theorem placeBits_apply (w : Idx X ↪ Fin n) (x : X) (j : Idx X) : placeBits w x (w j) = toBools x j := overwrite_apply ..

theorem placeBits_of_notMem (w : Idx X ↪ Fin n) (x : X) {i : Fin n} (h : i ∉ Set.range w) : placeBits w x i = false :=
  overwrite_of_notMem _ _ _ h

theorem writeBits_eq (w : Idx X ↪ Fin n) (x : X) : writeBits w x = basisMap fun z i => xor (z i) (placeBits w x i) := by
  refine congrArg basisMap (funext₂ fun z i => ?_)
  by_cases h : i ∈ Set.range w
  · obtain ⟨j, rfl⟩ := h
    by_cases hj : bit j x = 1 <;> simp [placeBits_apply, toBools, hj]
  · rw [placeBits_of_notMem w x h, ite_eq_right fun ⟨j, e, _⟩ => h ⟨j, e⟩, Bool.xor_false]

theorem involutive_xor (v : Fin n → Bool) : Function.Involutive fun (z : Fin n → Bool) i => xor (z i) (v i) :=
  fun z => funext fun i => by simp

theorem writeBits_mulVec (w : Idx X ↪ Fin n) (x : X) (ψ : Ket (Fin n → Bool)) :
    writeBits w x *ᵥ ψ = fun z => ψ fun i => xor (z i) (placeBits w x i) := by
  rw [writeBits_eq]
  exact basisMap_mulVec_of_involutive (involutive_xor _) ψ

theorem normSq_writeBits (w : Idx X ↪ Fin n) (x : X) (ψ : Ket (Fin n → Bool)) : normSq (writeBits w x *ᵥ ψ) = normSq ψ := by
  rw [writeBits_eq]
  exact (isIsometry_basisMap (involutive_xor _).injective).normSq_mulVec ψ

theorem normSq_gate (hG : UnitaryGates G) (g : PlacedGate G (Fin n)) (ψ : Ket (Fin n → Bool)) :
    normSq (g.op *ᵥ ψ) = normSq ψ := (IsIsometry.onWires (hG _ g.mem) g.wires).normSq_mulVec ψ

/-! ## Measuring -/

/-- The bits of `z` in the positions `w`. -/
def readBits (w : κ → Fin n) (z : Fin n → Bool) : κ → F2 := fun j => if z (w j) then 1 else 0

theorem readBits_eq_iff {w : κ → Fin n} {z : Fin n → Bool} {x : κ → F2} :
    readBits w z = x ↔ ∀ j, z (w j) = decide (x j = 1) :=
  have same : ∀ (b : Bool) (c : F2), (if b then 1 else 0) = c ↔ b = decide (c = 1) := by decide
  funext_iff.trans (forall_congr' fun _ => same _ _)

variable [Fintype κ]

/-- The branch of `ψ` in which the qubits `w` read `x`. -/
def collapse (w : κ → Fin n) (x : κ → F2) (ψ : Ket (Fin n → Bool)) : Ket (Fin n → Bool) := proj (readBits w · = x) *ᵥ ψ

theorem collapse_apply (w : κ → Fin n) (x : κ → F2) (ψ : Ket (Fin n → Bool)) (z : Fin n → Bool) :
    collapse w x ψ z = if readBits w z = x then ψ z else 0 := proj_mulVec (readBits w · = x) ψ z

variable [DecidableEq κ]

theorem measureBits_eq (w : κ → Fin n) (ψ : Ket (Fin n → Bool)) (rest : (κ → F2) → Ket (Fin n → Bool) → ℝ) :
    measureBits w ψ rest = ∑ x, rest x (collapse w x ψ) := by
  simp only [measureBits, collapse, readBits_eq_iff]

theorem sum_normSq_collapse (w : κ → Fin n) (ψ : Ket (Fin n → Bool)) : ∑ x, normSq (collapse w x ψ) = normSq ψ := by
  simp only [collapse, ← outcomeProb_eq_normSq]
  exact sum_outcomeProb ψ (readBits w)

/-- A measurement whose outcome is certain does not disturb the state. -/
theorem measureBits_of_certain {w : κ → Fin n} {ψ : Ket (Fin n → Bool)} {x : κ → F2}
    {rest : (κ → F2) → Ket (Fin n → Bool) → ℝ} (certain : ∀ z, ψ z ≠ 0 → readBits w z = x) (zero : ∀ y, rest y 0 = 0) :
    measureBits w ψ rest = rest x ψ := by
  have branch (y : κ → F2) : collapse w y ψ = if x = y then ψ else 0 := funext fun z => by
    by_cases h : ψ z = 0
    · by_cases hy : x = y <;> simp [collapse_apply, h, hy]
    · by_cases hy : x = y <;> simp [collapse_apply, certain z h, hy]
  rw [measureBits_eq, Fintype.sum_eq_single x fun y hy => by rw [branch, ite_eq_right hy.symm, zero], branch, ite_eq_left rfl]

/-! ## Running -/

variable (O : Str q → X)

theorem runSteps_append (steps steps' : List (OracleStep G q X n)) (ψ : Ket (Fin n → Bool)) (rest : Ket (Fin n → Bool) → ℝ) :
    runSteps O (steps ++ steps') ψ rest = runSteps O steps ψ fun φ => runSteps O steps' φ rest := by
  induction steps generalizing ψ with
  | nil => rfl
  | cons step steps ih => cases step <;> simp only [List.cons_append, runSteps, ih]

/-- Without queries, the steps are an ordinary circuit. -/
theorem runSteps_gates (C : QCircuit G (Fin n)) (ψ : Ket (Fin n → Bool)) (rest : Ket (Fin n → Bool) → ℝ) :
    runSteps O (C.map .gate) ψ rest = rest (C.op *ᵥ ψ) := by
  induction C generalizing ψ with
  | nil => simp [runSteps]
  | cons g C ih => rw [List.map_cons, runSteps, ih, QCircuit.op_cons, mulVec_mulVec]

theorem runSteps_zero (steps : List (OracleStep G q X n)) {rest : Ket (Fin n → Bool) → ℝ} (zero : rest 0 = 0) :
    runSteps O steps 0 rest = 0 := by
  induction steps with
  | nil => exact zero
  | cons step steps ih => cases step <;> simp [runSteps, measureBits, ih]

/-- A run splits into branches, and their probabilities add up. -/
theorem exists_branches (hG : UnitaryGates G) (steps : List (OracleStep G q X n)) (ψ : Ket (Fin n → Bool)) :
    ∃ (I : Type) (_ : Fintype I) (φ : I → Ket (Fin n → Bool)),
      ∑ i, normSq (φ i) = normSq ψ ∧ ∀ rest, runSteps O steps ψ rest = ∑ i, rest (φ i) := by
  induction steps generalizing ψ with
  | nil => exact ⟨Unit, inferInstance, fun _ => ψ, by simp, fun rest => by simp [runSteps]⟩
  | cons step steps ih =>
    cases step with
    | gate g =>
      rw [← normSq_gate hG g ψ]
      exact ih (g.op *ᵥ ψ)
    | query question answer =>
      choose I finite φ total run using fun x => ih (writeBits answer (O x) *ᵥ collapse question x ψ)
      refine ⟨Σ x, I x, inferInstance, fun i => φ i.1 i.2, ?_, fun rest => ?_⟩
      · simp only [Fintype.sum_sigma, total, normSq_writeBits, sum_normSq_collapse]
      · simp only [Fintype.sum_sigma, runSteps, measureBits_eq, run]

/-- `rest φ` lies between 0 and the probability of the branch `φ`. -/
def WithinBranch (rest : Ket (Fin n → Bool) → ℝ) : Prop := ∀ φ, 0 ≤ rest φ ∧ rest φ ≤ normSq φ

theorem withinBranch_runSteps (hG : UnitaryGates G) (steps : List (OracleStep G q X n)) {rest : Ket (Fin n → Bool) → ℝ}
    (h : WithinBranch rest) : WithinBranch fun ψ => runSteps O steps ψ rest := fun ψ => by
  obtain ⟨I, _, φ, total, run⟩ := exists_branches O hG steps ψ
  simp only [run, ← total]
  exact ⟨Finset.sum_nonneg fun i _ => (h _).1, Finset.sum_le_sum fun i _ => (h _).2⟩

theorem withinBranch_measureBits (w : κ → Fin n) {rest : (κ → F2) → Ket (Fin n → Bool) → ℝ}
    (h : ∀ x, WithinBranch (rest x)) : WithinBranch fun ψ => measureBits w ψ rest := fun ψ => by
  simp only [measureBits_eq, ← sum_normSq_collapse w ψ]
  exact ⟨Finset.sum_nonneg fun x _ => (h x _).1, Finset.sum_le_sum fun x _ => (h x _).2⟩

/-- The decryption oracle of the second stage, for the challenge `y`. -/
def rejecting {c : ℕ} (y : Str c) (dec : Str c → Option F2) (y' : Str c) : Option F2 := if y' = y then none else dec y'

end Interactive

/-! ## The two stages of a chosen-ciphertext attack -/

namespace CCAAttacker
open Interactive
variable {G : Set QGate} {p c : ℕ} (A : CCAAttacker G p c)

/-- Runs the first stage, and goes on with the two messages and the state. -/
def firstStage (pk : Str p) (dec : Str c → Option F2) (rest : (F2 → F2) → Ket (Fin A.qubits → Bool) → ℝ) : ℝ :=
  runSteps dec A.choose (writeBits A.key pk *ᵥ A.start) fun ψ => measureBits A.messages ψ rest

/-- The probability that the branch `ψ` occurs and that the second stage then outputs 1 on the challenge `y`. -/
def secondStage (y : Str c) (dec : Str c → Option F2) (ψ : Ket (Fin A.qubits → Bool)) : ℝ :=
  runSteps dec A.guess (writeBits A.challenge y *ᵥ ψ) fun φ => outcomeProb φ fun z => z A.output = true

/-- The game in which the coins of the encryption are fixed too, so that the message `m` has the ciphertext `ct m`. -/
def playWith (b : F2) (pk : Str p) (ct : F2 → Str c) (dec : Str c → Option F2) : ℝ :=
  A.firstStage pk dec fun m => A.secondStage (ct (m b)) (rejecting (ct (m b)) dec)

variable (hG : UnitaryGates G)
include hG

theorem withinBranch_secondStage (y : Str c) (dec : Str c → Option F2) : WithinBranch (A.secondStage y dec) := fun ψ => by
  rw [← normSq_writeBits A.challenge y ψ]
  exact withinBranch_runSteps dec hG A.guess (fun φ => ⟨outcomeProb_nonneg φ _, outcomeProb_le_normSq φ _⟩) _

/-- Each branch of the first stage has its two messages and its state. -/
theorem exists_branches_firstStage (pk : Str p) (dec : Str c → Option F2) :
    ∃ (I : Type) (_ : Fintype I) (m : I → F2 → F2) (φ : I → Ket (Fin A.qubits → Bool)),
      ∑ i, normSq (φ i) = normSq A.start ∧ ∀ rest, A.firstStage pk dec rest = ∑ i, rest (m i) (φ i) := by
  obtain ⟨I, _, φ, total, run⟩ := exists_branches dec hG A.choose (writeBits A.key pk *ᵥ A.start)
  refine ⟨I × (F2 → F2), inferInstance, Prod.snd, fun i => collapse A.messages i.2 (φ i.1), ?_, fun rest => ?_⟩
  · simp only [Fintype.sum_prod_type, sum_normSq_collapse, total, normSq_writeBits]
  · simp only [Fintype.sum_prod_type, firstStage, run, measureBits_eq]

/-- The coins of the encryption may be drawn before the game starts. -/
theorem play_map {R : Type} (coins : Law R) (b : F2) (pk : Str p) (ct : R → F2 → Str c) (dec : Str c → Option F2) :
    A.play b pk (fun m => coins.map fun r => ct r m) dec = coins.ex fun r => A.playWith b pk (ct r) dec := by
  obtain ⟨I, _, m, φ, -, run⟩ := A.exists_branches_firstStage hG pk dec
  simp only [playWith, run, Law.ex_sum]
  exact run _

theorem play_mem_Icc (start : IsState A.start) (b : F2) (pk : Str p) (enc : F2 → Law (Str c)) (dec : Str c → Option F2) :
    A.play b pk enc dec ∈ Set.Icc 0 1 := by
  have second (m : F2 → F2) : WithinBranch fun ψ => (enc (m b)).ex fun y => A.secondStage y (rejecting y dec) ψ := fun ψ =>
    ⟨Law.ex_nonneg _ _ fun y => (A.withinBranch_secondStage hG y _ ψ).1,
      Law.ex_le_const _ fun y => (A.withinBranch_secondStage hG y _ ψ).2⟩
  have whole := withinBranch_runSteps dec hG A.choose (withinBranch_measureBits A.messages second)
    (writeBits A.key pk *ᵥ A.start)
  rw [normSq_writeBits, start.normSq_eq] at whole
  exact whole

theorem playWith_mem_Icc (start : IsState A.start) (b : F2) (pk : Str p) (ct : F2 → Str c) (dec : Str c → Option F2) :
    A.playWith b pk ct dec ∈ Set.Icc 0 1 := A.play_mem_Icc hG start b pk (fun m => .pure (ct m)) dec

/-- `accepts` is a probability. -/
theorem accepts_mem_Icc {SK : Type} (start : IsState A.start) (E : Encryption (Str p) SK F2 (Str c)) (b : F2) :
    A.accepts E b ∈ Set.Icc 0 1 :=
  ⟨Law.ex_nonneg _ _ fun _ => (A.play_mem_Icc hG start ..).1, Law.ex_le_const _ fun _ => (A.play_mem_Icc hG start ..).2⟩

end CCAAttacker

end Shared.Quantum
