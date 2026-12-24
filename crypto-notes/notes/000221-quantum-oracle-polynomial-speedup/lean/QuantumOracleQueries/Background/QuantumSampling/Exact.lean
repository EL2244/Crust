import QuantumOracleQueries.Background.Compiling
import QuantumOracleQueries.Background.QuantumSampling.Parallel
import Shared.Cryptography.Sampling

/-!
# Distributions that a quantum computer samples exactly

`QSample` is the shared library's `QSamplable`, in the form that the calculus of polynomial time uses. It includes classical
sampling, and it is closed under classical post-processing and under polynomially many independent runs.
-/

noncomputable section
namespace QuantumOracleQueries
open Matrix Function Complexity Cryptography Shared.Quantum

/-- Given `e a`, a quantum algorithm draws exactly from `μ a` in polynomial time. -/
def QSample {α : Type} (e : α → Tree) {Y : α → Type} [∀ a, Coded (Y a)] (μ : ∀ a, Law (Y a)) : Prop :=
  ∃ P : QProgram Empty α Y, PTime e P.qubits ∧ PTime e P.code ∧
    PTime (ext e fun _ => List Bool) (fun p => P.output p.1 p.2) ∧ ∀ a E, (μ a).pr E = P.prob Empty.elim a E

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {X Y ι : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)]
  [∀ a, Coded (ι a)] {μ μ' : ∀ a, Law (X a)} {ν : ∀ a, Law (Y a)}

theorem qSample_iff [Coded α] : QSample enc μ ↔ QSamplable μ :=
  exists_congr fun P => by rw [isPolyTime_iff, and_assoc, and_assoc]

protected theorem QSample.congr (h : QSample e μ) (eq : ∀ a, μ' a = μ a) : QSample e μ' := funext eq ▸ h

protected theorem QSample.pull (h : QSample e μ) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : QSample e' fun a => μ (φ a) :=
  let ⟨P, hqubits, hcode, houtput, correct⟩ := h
  ⟨⟨fun a => P.qubits (φ a), fun a => P.code (φ a), fun a => P.output (φ a)⟩, hqubits.pull φ hφ, hcode.pull φ hφ,
    houtput.pull _ (hφ.ext_map fun _ => List Bool), fun a => correct (φ a)⟩

/-- A classical computation may follow the measurement. -/
protected theorem QSample.map {f : ∀ a, X a → Y a} (h : QSample e μ) (hf : PTime (ext e X) fun p => f p.1 p.2) :
    QSample e fun a => (μ a).map (f a) :=
  let ⟨P, hqubits, hcode, houtput, correct⟩ := h
  ⟨⟨P.qubits, P.code, fun a l => f a (P.output a l)⟩, hqubits, hcode, hf.substAlong Sigma.fst ptree_ext houtput,
    fun a E => correct a fun x => E (f a x)⟩

/-- Fair coins come from Hadamard gates. -/
theorem QSample.of_classical (h : PSample e μ) : QSample e μ := by
  obtain ⟨coins, g, hcoins, hg, correct⟩ := h
  refine ⟨coinProgram _ coins fun a l => g a fun i => F2.ofBool (l.getD i.val false), hcoins, by unfold coinProgram; ptime,
    by unfold coinProgram; ptime, fun a E => ?_⟩
  let bits : (Fin (coins a) → Bool) ≃ Str (coins a) :=
    ⟨fun z i => F2.ofBool (z i), fun x i => F2.toBool (x i), fun z => by simp, fun x => by simp⟩
  rw [prob_coinProgram, correct, ← law_equiv bits, _root_.pr_law]
  exact Law.pr_congr _ fun z => by simp [bits]

/-- Run a circuit on a basis state and measure. -/
theorem Compiles.qSample [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] {U : ∀ a, Op (ι a → Bool)} {x : ∀ a, ι a → Bool}
    {μ : ∀ a, Law (ι a → Bool)} (hU : Compiles e U Empty.elim) (hx : PTime e x)
    (born : ∀ a E, (μ a).pr E = outcomeProb (U a *ᵥ ket (x a)) E) : QSample e μ := by
  have prepare := Compiles.addBits (O := Empty.elim) (g := fun a _ => x a) hU.listed hx.weaken fun _ _ => .inr fun _ _ _ => rfl
  obtain ⟨P, hqubits, hcode, houtput, correct⟩ := (hU.mul prepare).exists_program (output := fun _ z => z) .var
  refine ⟨P, hqubits, hcode, houtput, fun a E => ?_⟩
  rw [born, correct, ← mulVec_mulVec, zeros, basisMap_mulVec_ket]
  simp only [Bool.false_xor]

/-! ## Independent runs -/

theorem isState_codeOp (n : ℕ) (code : List ((ℕ ⊕ Empty) × List ℕ)) :
    IsState (codeOp (Sum.elim numberedGate Empty.elim) n code *ᵥ zeros) :=
  (isUnitary_codeOp isUnitary_standardGate code).isState_mulVec isState_zeros

/-- The outcome of running a circuit on `|0…0⟩` and measuring every qubit. -/
def circuitOutcome (n : ℕ) (code : List ((ℕ ⊕ Empty) × List ℕ)) : Law (List Bool) := (isState_codeOp n code).law.map List.ofFn

namespace QSample

/-- Every sample is a classical function of the outcome of one circuit. -/
theorem exists_circuit (h : QSample e μ) :
    ∃ (n : α → ℕ) (code : α → List ((ℕ ⊕ Empty) × List ℕ)) (output : ∀ a, List Bool → X a), PTime e n ∧ PTime e code ∧
      PTime (ext e fun _ => List Bool) (fun p => output p.1 p.2) ∧ ∀ a, μ a = (circuitOutcome (n a) (code a)).map (output a) :=
  let ⟨P, hqubits, hcode, houtput, correct⟩ := h
  ⟨P.qubits, P.code, P.output, hqubits, hcode, houtput, fun a => Law.ext_pr fun x =>
    (correct a _).trans ((isState_codeOp _ _).pr_law fun z => P.output a (List.ofFn z) = x).symm⟩

/-- Polynomially many circuits run side by side. -/
theorem circuitOutcomes [∀ a, Finite (ι a)] {n : (Σ a, ι a) → ℕ} {code : (Σ a, ι a) → List ((ℕ ⊕ Empty) × List ℕ)}
    (hι : Listed e ι) (hn : PTime (ext e ι) n) (hcode : PTime (ext e ι) code) :
    QSample e fun a => Law.pi fun i => circuitOutcome (n ⟨a, i⟩) (code ⟨a, i⟩) := by
  have : ∀ a, Fintype (ι a) := fun _ => .ofFinite _
  have : ∀ a, DecidableEq (ι a) := fun _ => Classical.decEq _
  have qubits : Listed e fun a => Σ i, Fin (n ⟨a, i⟩) := hι.sigma (δ := fun a i => Fin (n ⟨a, i⟩)) (.fin hn)
  let U (a) (i : ι a) := codeOp (Sum.elim numberedGate Empty.elim) (n ⟨a, i⟩) (code ⟨a, i⟩)
  let register (a) (i : ι a) := Embedding.sigmaMk (β := fun i => Fin (n ⟨a, i⟩)) i
  have each : Compiles (ext e ι) (fun p => onWires (register p.1 p.2) (U p.1 p.2)) Empty.elim :=
    (Compiles.codeOp hn hcode).onWires (w := fun p : Σ a, ι a => register p.1 p.2) (qubits.pull _ ptree_ext)
      (show PTime _ fun (p : Σ a, ι a) j => (⟨p.2, j⟩ : Σ i, Fin (n ⟨p.1, i⟩)) by ptime)
  have all := (Compiles.listProd (U := fun a i => onWires (register a i) (U a i)) qubits (PTime.allOf hι) each).qSample
    (x := fun _ _ => false) (.lam qubits (.const false)) fun a E =>
      (pr_pi_eq_outcomeProb (fun i => isState_codeOp (n ⟨a, i⟩) (code ⟨a, i⟩)) E).trans <| congrArg (outcomeProb · E) <|
        Eq.symm ((prod_onWires_mulVec_zeros (U a) nodup_allOf).trans (congrArg _ (funext fun i => ite_eq_left (mem_allOf i))))
  exact (all.map (f := fun a z i => List.ofFn fun j => z ⟨i, j⟩) (by ptime)).congr fun a => Law.pi_map _ _

/-- Polynomially many independent samples. -/
protected theorem pi [∀ a, Finite (ι a)] {μ : ∀ a, ι a → Law (X a)} (hι : Listed e ι)
    (h : QSample (ext e ι) fun p => μ p.1 p.2) : QSample e fun a => Law.pi (μ a) := by
  obtain ⟨n, code, output, hn, hcode, houtput, correct⟩ := h.exists_circuit
  exact ((circuitOutcomes hι hn hcode).map (f := fun a z i => output ⟨a, i⟩ (z i)) (by ptime)).congr fun a =>
    (congrArg Law.pi (funext fun i => correct ⟨a, i⟩)).trans (Law.pi_map _ _)

/-- Two independent samples. -/
protected theorem prod (h : QSample e μ) (h' : QSample e ν) : QSample e fun a => (μ a).prod (ν a) := by
  obtain ⟨n, code, output, hn, hcode, houtput, correct⟩ := h.exists_circuit
  obtain ⟨n', code', output', hn', hcode', houtput', correct'⟩ := h'.exists_circuit
  have both := circuitOutcomes (e := e) (ι := fun _ => Bool) (n := fun p => cond p.2 (n' p.1) (n p.1))
    (code := fun p => cond p.2 (code' p.1) (code p.1)) (.const Bool) (by ptime) (by ptime)
  have pair (ρ : Bool → Law (List Bool)) : (ρ false).prod (ρ true) = (Law.pi ρ).map fun z => (z false, z true) :=
    Law.eq_map_of_mass_equiv (Equiv.boolArrowEquivProd _) fun z => by
      rw [Law.mass_prod, Law.mass_pi, Fintype.prod_bool, mul_comm]
      rfl
  refine (both.map (f := fun a z => (output a (z false), output' a (z true))) (by ptime)).congr fun a => ?_
  rw [correct, correct', Law.map_prod_map]
  exact congrArg (Law.map · _) (pair fun b => circuitOutcome (cond b (n' a) (n a)) (cond b (code' a) (code a)))

end QSample
end QuantumOracleQueries
