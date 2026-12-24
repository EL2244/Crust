import Shared.Quantum.Queries.PolynomialMethod
import Shared.Quantum.Compressed.Purified
import Shared.Quantum.Circuits.Indist
import Shared.Quantum.Circuits.ChosenCiphertexts
import Shared.Quantum.Interactive.Classical
import Shared.Cryptography.Definitions.Pseudorandomness
import Shared.Cryptography.Pseudorandom.OracleCircuits
import Shared.Cryptography.Exponential

/-! # Quantum circuits as attackers

This file tests `HasQCircuit`, `HasQCirc`, `Advice`, `runSteps`, `PostQuantumCCA`, `QOneWayFamily`, `QHides` and
`QObfuscationExists`. It shows what the size counts and what advice gives, that queries to a classical oracle are measured,
that `PostQuantumCCA`, `QOneWayFamily` and `QHides` have schemes that meet them and schemes that fail them, and that one-wayness
and obfuscation imply their classical counterparts. -/

noncomputable section
namespace Shared.Quantum.Sanity.QuantumSecurityGames
open Matrix Finset Function Complexity Cryptography
open scoped Kronecker

/-! ## Circuits and advice -/

section Adversaries
variable {G : Set QGate} {advice : Advice} {In Out : Type} [Fintype In] [DecidableEq In] {s : ℕ}
  {f : (In → Bool) → Law (Out → Bool)}

/-- The outputs are distinct qubits, so their number exceeds that of the inputs by at most the size. -/
theorem card_le_of_hasQCircuit [Fintype Out] (h : HasQCircuit G advice f s) : Fintype.card Out ≤ Fintype.card In + s := by
  obtain ⟨A, -, size, -⟩ := h
  have := Fintype.card_le_of_embedding A.output
  rw [Fintype.card_sum, Fintype.card_fin] at this
  unfold CircuitAlgorithm.size at size
  omega

/-- At size zero, a circuit can only select some of its input bits, whatever the gates and the advice. -/
theorem hasQCircuit_zero_iff : HasQCircuit G advice f 0 ↔ ∃ w : Out ↪ In, ∀ x, f x = Law.pure (x ∘ w) := by
  classical
  refine ⟨?_, fun ⟨w, h⟩ => funext h ▸ (hasQCircuit_id (s := 0)).select w⟩
  rintro ⟨⟨a, C, out⟩, σ, size, allowed, h⟩
  obtain rfl : a = 0 := by unfold CircuitAlgorithm.size at size; dsimp only at size; omega
  obtain rfl : C = [] := List.length_eq_zero_iff.1 (by simpa [CircuitAlgorithm.size] using size)
  let e : In ⊕ Fin 0 ≃ In := Equiv.sumEmpty _ _
  refine ⟨out.trans e.toEmbedding, fun x => Law.ext_pr fun y => ?_⟩
  have read (z : In ⊕ Fin 0 → Bool) : z ∘ out = (z ∘ Sum.inl) ∘ out.trans e.toEmbedding :=
    funext fun o => congrArg z (e.symm_apply_apply (out o)).symm
  rw [h, Law.pr_pure, ← outcomeProb_ket x fun v => v ∘ out.trans e.toEmbedding = y,
    ← outcomeProb_sideBySide_left _ (Interactive.isState_of_allows allowed)]
  simp only [CircuitAlgorithm.probWithAdvice, QCircuit.op_nil, one_mulVec, read, inputState_eq]

private theorem pure_inj {α : Type} {a b : α} (h : Law.pure a = Law.pure b) : a = b := by
  simpa using congrArg Law.support h

/-- The XOR of two bits takes one gate: it has size 1 and not size 0. -/
theorem xor_takes_one_gate (cnot : QGate.cnot ∈ G) :
    let f (x : Bool → Bool) : Law (Unit → Bool) := .pure fun _ => xor (x true) (x false)
    HasQCircuit G advice f 1 ∧ ¬HasQCircuit G advice f 0 := by
  refine ⟨⟨⟨0, [⟨_, cnot, wire₂ (.inl false) (.inl true) (by simp)⟩], ⟨fun _ => .inl true, fun _ _ _ => rfl⟩⟩, zeros, le_rfl,
    Advice.allows_iff.2 Advice.permits_zeros, fun x E => ?_⟩, fun h => ?_⟩
  · classical
    simp only [CircuitAlgorithm.probWithAdvice, QCircuit.op_cons, QCircuit.op_nil, Matrix.one_mul, PlacedGate.op,
      inputState_zeros, Law.pr_pure]
    rw [onWires_basisMap, basisMap_mulVec_ket, outcomeProb_ket]
    refine if_congr (iff_of_eq (congrArg E (funext fun _ => Eq.symm ?_))) rfl rfl
    exact overwrite_apply (wire₂ (.inl false : Bool ⊕ Fin 0) (.inl true) (by simp)) _ _ 1
  · obtain ⟨w, h⟩ := hasQCircuit_zero_iff.1 h
    simpa using congrFun (pure_inj (h fun _ => true)) ()

/-- Quantum advice is any state, at the price of its qubits. -/
theorem quantum_advice_is_any_state {a : ℕ} {σ : Ket (Fin a → Bool)} (hσ : IsState σ) :
    HasQCircuit G .quantum (fun _ : In → Bool => hσ.law) a :=
  ⟨⟨a, [], .inr⟩, σ, by simp [CircuitAlgorithm.size], hσ, fun x E => by
    rw [hσ.pr_law, CircuitAlgorithm.probWithAdvice, QCircuit.op_nil, one_mulVec]
    exact (outcomeProb_sideBySide_right (isState_ket x) σ E).symm⟩

/-- Quantum advice of `a` qubits gives a sample of any distribution on `a` bits, without a gate. -/
theorem quantum_advice_samples {a : ℕ} (μ : Law (Fin a → Bool)) : HasQCircuit G .quantum (fun _ : In → Bool => μ) a := by
  classical
  refine ⟨⟨a, [], Embedding.inr⟩, lawKet μ, by simp [CircuitAlgorithm.size], isState_lawKet μ, fun x E => ?_⟩
  refine Eq.trans ?_ (congrArg (outcomeProb · _) (one_mulVec _).symm)
  refine Eq.trans ?_ (outcomeProb_sideBySide_right (isState_ket x) (lawKet μ) E).symm
  simp only [outcomeProb_eq, norm_lawKet_sq, Law.pr_eq, Law.ex_eq_sum_mass, mul_ite, mul_one, mul_zero]

/-- Classical advice is paid for in gates: without an input, a circuit of size 1 can only output a blank ancilla. -/
theorem classical_advice_is_blank {f : (Empty → Bool) → Law (Unit → Bool)} (h : HasQCircuit G .classical f 1) (x) :
    f x = Law.pure fun _ => false := by
  classical
  obtain ⟨⟨a, C, out⟩, σ, size, (rfl : σ = zeros), h⟩ := h
  obtain ⟨j, hj⟩ : ∃ j, out () = .inr j := by
    rcases out () with e | j
    exacts [e.elim, ⟨j, rfl⟩]
  obtain rfl : C = [] := List.length_eq_zero_iff.1 (by
    have := j.pos; unfold CircuitAlgorithm.size at size; dsimp only at size; omega)
  refine Law.ext_pr fun y => ?_
  simp only [h, CircuitAlgorithm.probWithAdvice, QCircuit.op_nil, one_mulVec, inputState_zeros, outcomeProb_ket, Law.pr_pure]
  exact if_congr (iff_of_eq (congrArg (· = y) (funext fun _ => by simp [hj]))) rfl rfl

/-- Classical advice brings no coins: without gates, every event has probability 0 or 1. -/
theorem classical_advice_has_no_coins (h : HasQCircuit ∅ .classical f s) (x : In → Bool) (E : (Out → Bool) → Prop) :
    (f x).pr E = 0 ∨ (f x).pr E = 1 := by
  classical
  obtain ⟨⟨a, C, out⟩, σ, -, rfl, h⟩ := h
  obtain rfl : C = [] := by rcases C with _ | ⟨g, _⟩; exacts [rfl, g.mem.elim]
  rw [h, CircuitAlgorithm.probWithAdvice, QCircuit.op_nil, one_mulVec, inputState_zeros, outcomeProb_ket]
  split_ifs <;> simp

/-- A mixed state as advice is a random choice of a pure one, and does not help to distinguish. -/
theorem mixed_advice_no_better {X Ω : Type} [Bits X] {μ ν : Law X} {ε : ℝ} (h : QIndist G advice s ε μ ν) (ω : Law Ω)
    {D : Ω → X → Law F2} (hD : ∀ a, HasQCirc G advice (D a) s) : advantage (fun x => ω.bind fun a => D a x) μ ν ≤ ε := by
  simp only [advantage, Law.pr_bind]
  rw [μ.ex_comm ω, ν.ex_comm ω]
  exact ω.abs_ex_sub_le_const fun a => h (D a) (hD a)

/-- Amplitudes cancel: Hadamard, Z and Hadamard make a NOT, though neither gate alone maps |0⟩ to |1⟩. -/
theorem interference : HasQCircuit {QGate.hadamard, QGate.phase Real.pi} .classical
    (fun x : Fin 1 → Bool => Law.pure fun _ : Fin 1 => !x 0) 3 := by
  classical
  have product : QGate.hadamard.matrix * (QGate.phase Real.pi).matrix * QGate.hadamard.matrix = QGate.not.matrix := by
    change (_ • oneQubit 1 1 1 (-1)) * oneQubit 1 0 0 _ * (_ • oneQubit 1 1 1 (-1)) = (basisMap _ : Op (Fin 1 → Bool))
    rw [Complex.exp_pi_mul_I, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, invSqrtTwo_mul_self, oneQubit_mul,
      oneQubit_mul, smul_oneQubit]
    ext y x
    cases hy : y 0 <;> cases hx : x 0 <;> simp [oneQubit, basisMap_apply, oneBit_eq_iff, hx, hy] <;> norm_num
  let H : PlacedGate {QGate.hadamard, QGate.phase Real.pi} (Fin 1 ⊕ Fin 0) := ⟨.hadamard, .inl rfl, Embedding.inl⟩
  refine ⟨⟨0, [H, ⟨.phase Real.pi, .inr rfl, Embedding.inl⟩, H], Embedding.inl⟩, zeros, le_rfl, rfl, fun x E => ?_⟩
  simp only [CircuitAlgorithm.probWithAdvice, QCircuit.op_cons, QCircuit.op_nil, Matrix.one_mul, PlacedGate.op, H, ← onWires_mul,
    product, inputState_zeros, Law.pr_pure]
  rw [onWires_basisMap, basisMap_mulVec_ket, outcomeProb_ket, overwrite_comp]
  exact if_congr (iff_of_eq (congrArg E (funext fun i => by rw [Subsingleton.elim i 0]; rfl))) rfl rfl

variable {X Y : Type} [Bits X] [Bits Y]

/-- `HasQCirc` sees only the bits of the output. It says nothing about outputs that are written in the same way. -/
theorem hasQCirc_sees_only_bits {f g : X → Law Y} (h : HasQCirc G advice f s)
    (same : ∀ x, (f x).map toBools = (g x).map toBools) : HasQCirc G advice g s :=
  h.imp fun _ hc => ⟨hc.1, fun x => (hc.2 x).trans (same x)⟩

/-- A circuit counts only if its output is always the code of an element. Two fair coins are not the code of an `Option F2`. -/
theorem coins_are_no_option (μ : Law (Option F2)) : μ.map toBools ≠ unif (Idx (Option F2) → Bool) := by
  intro same
  let junk : Idx (Option F2) → Bool := Sum.elim (fun _ => false) fun _ => true
  have never : (μ.map toBools).pr (· = junk) = 0 := μ.pr_eq_zero fun o e => by
    cases o
    · exact absurd (congrFun e (Sum.inr ())) (by decide)
    · exact absurd (congrFun e (Sum.inl ())) (by simp [toBools, junk, bit])
  rw [same] at never
  exact (pr_unif_pos (E := (· = junk)) ⟨junk, rfl⟩).ne' never

end Adversaries

/-! ## Chosen ciphertexts -/

section CCA
variable {G : Set QGate} {advice : Advice} {p c s S : ℕ} {SK : Type} {E : Encryption (Str p) SK F2 (Str c)} {ε : ℝ}

/-- The subtraction in `CCAAttacker.size` is never cut off at zero. -/
theorem key_and_challenge_fit (A : CCAAttacker G p c) : p + c ≤ A.qubits := by
  simpa [card_idx] using Fintype.card_le_of_injective _ (A.key.injective.sumElim A.challenge.injective A.disjoint)

/-- A refusal is written as 00, and the bits 0 and 1 as 10 and 11, so the attacker can tell the three answers apart. -/
theorem answers_differ : Injective (toBools : Option F2 → _) := by
  have bits (o : Option F2) : (toBools o (Sum.inl ()), toBools o (Sum.inr ())) = (o.isSome, decide (o = some 1)) := by
    revert o; decide
  intro o o' h
  have := (bits o).symm.trans (h ▸ bits o' : _ = (o'.isSome, decide (o' = some 1)))
  clear h
  revert o o'; decide

/-- A question to a classical oracle is measured: between two Hadamard gates, it turns the certain outcome 0 into a fair coin. -/
theorem question_is_measured :
    let H : OracleStep toffoliHadamard 1 Unit 1 := .gate ⟨.hadamard, hadamard_mem_toffoliHadamard, .refl _⟩
    let run steps := runSteps (fun _ => ()) steps zeros fun ψ => outcomeProb ψ (· 0 = true)
    run [H, H] = 0 ∧ run [H, .query id ⟨Empty.elim, fun e => e.elim⟩, H] = 1 / 2 := by
  have write (w : Idx Unit ↪ Fin 1) : writeBits w () = 1 :=
    (congrArg basisMap (funext₂ fun _ _ => ite_eq_right fun ⟨j, _⟩ => j.elim)).trans basisMap_id
  have answers (f : (Fin 1 → F2) → ℝ) : ∑ x, f x = f (fun _ => 0) + f fun _ => 1 :=
    ((Equiv.funUnique (Fin 1) F2).symm.sum_comp f).symm.trans (Fin.sum_univ_two _)
  have root : |√2|⁻¹ * |√2|⁻¹ = 2⁻¹ := by rw [← mul_inv, abs_mul_abs_self, Real.mul_self_sqrt zero_le_two]
  constructor <;>
  · simp only [runSteps, measureBits, answers, write, one_mulVec, PlacedGate.op, onWires_refl, outcomeProb_eq, sum_oneQubit,
      zeros, mulVec, dotProduct, proj, diagonal_apply, oneBit_eq_iff, ket_apply, Matrix.smul_apply, oneQubit, of_apply]
    simp [-Complex.ofReal_inv, root]
    try norm_num

/-- The qubits outside the question are left alone: a query that does not read the qubit keeps the outcome certain. -/
theorem other_qubits_stay_coherent :
    let H : OracleStep toffoliHadamard 0 Unit 1 := .gate ⟨.hadamard, hadamard_mem_toffoliHadamard, .refl _⟩
    (runSteps (fun _ => ()) [H, .query Fin.elim0 ⟨Empty.elim, fun e => e.elim⟩, H] zeros fun ψ => outcomeProb ψ (· 0 = true)) = 0 := by
  have write (w : Idx Unit ↪ Fin 1) : writeBits w () = 1 :=
    (congrArg basisMap (funext₂ fun _ _ => ite_eq_right fun ⟨j, _⟩ => j.elim)).trans basisMap_id
  simp only [runSteps, measureBits, Fintype.sum_unique, write, one_mulVec, PlacedGate.op, onWires_refl, outcomeProb_eq, sum_oneQubit,
    zeros, mulVec, dotProduct, proj, diagonal_apply, oneBit_eq_iff, ket_apply, Matrix.smul_apply, oneQubit, of_apply]
  simp [-Complex.ofReal_inv]

section
variable {n : ℕ}

/-- Queries are measured, so the probability of accepting has degree at most `q` in the oracle after `q` queries, where the
bound for queries in superposition is `2 q`. -/
theorem degreeIn_runSteps {q : ℕ} {X : Type} [Bits X] [Fintype X] (steps : List (OracleStep G q X n))
    (rest : Ket (Fin n → Bool) → ℝ) (ψ : Ket (Fin n → Bool)) :
    DegreeIn (fun O : Str q → X => O) (steps.countP fun | .gate _ => false | .query _ _ => true)
      fun O => runSteps O steps ψ rest := by
  classical
  induction steps generalizing ψ with
  | nil => exact .const _
  | cons step steps ih =>
    cases step with
    | gate g => exact (ih _).mono (by simp)
    | query question answer =>
      refine (DegreeIn.sum fun x _ => ?_).mono (d := 1 + steps.countP fun | .gate _ => false | .query _ _ => true)
        (by simp [add_comm])
      refine (DegreeIn.sum (s := univ) fun v _ => (DegreeIn.entry x fun y => if y = v then (1 : ℝ) else 0).mul
        (ih (writeBits answer v *ᵥ proj (fun z => ∀ j, z (question j) = decide (x j = 1)) *ᵥ ψ))).congr fun O => ?_
      simp

end

/-- A `QGate` need not be unitary, so statements ask for it: with a gate that doubles the state, a run has the value 4. -/
theorem gates_must_be_unitary :
    runSteps (G := {⟨0, (2 : ℂ) • 1⟩}) (q := 0) (n := 0) (fun _ => ()) [.gate ⟨_, rfl, .refl _⟩] zeros normSq = 4 := by
  simp only [runSteps, PlacedGate.op, onWires_refl, smul_mulVec, one_mulVec, normSq_smul, isState_zeros.normSq_eq]
  norm_num

/-- With unitary gates, no advantage is above 1. -/
theorem postQuantumCCA_one (hG : UnitaryGates G) : PostQuantumCCA G advice E S 1 := fun A _ allowed => by
  have range (b : F2) : 0 ≤ A.accepts E b ∧ A.accepts E b ≤ 1 :=
    have play k := A.play_mem_Icc hG (Interactive.isState_of_allows allowed) b (Prod.fst k) (E.enc k.1) (E.dec k.2)
    ⟨E.gen.const_le_ex fun k => (play k).1, E.gen.ex_le_const fun k => (play k).2⟩
  rw [abs_le]
  constructor <;> linarith [range 0, range 1]

/-- A scheme whose ciphertexts do not depend on the message is perfectly secure, and only correctness excludes it. -/
theorem constant_scheme {μ : Str p → Law (Str c)} (same : ∀ pk m, E.enc pk m = μ pk) :
    PostQuantumCCA G advice E S 0 ∧ (E.CorrectForMostKeys ε → 1 ≤ ε) := by
  refine ⟨fun A _ _ => by simp [CCAAttacker.accepts, CCAAttacker.play, same], fun correct => ?_⟩
  refine (E.gen.pr_eq_one fun k => ?_).ge.trans correct
  by_contra! never
  obtain ⟨y, hy⟩ := (μ k.1).support_nonempty
  have decrypts (m : F2) : E.dec k.2 y = some m := not_not.1 (Law.pr_eq_zero_iff.1 (never m) y (same k.1 m ▸ hy))
  exact zero_ne_one (Option.some.inj ((decrypts 0).symm.trans (decrypts 1)))

/-- Without a public key and without a gate, the attacker can only offer the same message twice. So the scheme that
sends the message in the clear is correct and secure at size 0, and is broken at size 2 (`not_postQuantumCCA_of_clear`). -/
theorem postQuantumCCA_zero (E : Encryption (Str 0) SK F2 (Str c)) : PostQuantumCCA G advice E 0 0 := fun A size _ => by
  unfold CCAAttacker.size at size
  have idle : A.choose = [] := List.length_eq_zero_iff.1 (by omega)
  have onto : Surjective A.challenge := ((Fintype.bijective_iff_injective_and_card _).2 ⟨A.challenge.injective, by
    have := key_and_challenge_fit A
    simp only [card_idx, len_fun, len_F2, Fintype.card_fin]; omega⟩).2
  have play (b pk dec) : A.play b pk (E.enc pk) dec = (E.enc pk 0).ex fun y =>
      A.secondStage y (Interactive.rejecting y dec) (writeBits A.key pk *ᵥ A.start) := by
    rw [CCAAttacker.play, idle, runSteps]
    refine Interactive.measureBits_of_certain (x := 0) (fun z hz => Interactive.readBits_eq_iff.2 fun j => ?_) fun m => ?_
    · obtain ⟨i, hi⟩ := onto (A.messages j)
      rw [Interactive.writeBits_mulVec] at hz
      have blank := (A.blank _ hz).2 i
      rw [Interactive.placeBits_of_notMem _ _ fun ⟨k, _⟩ => k.1.elim0, hi] at blank
      simpa using blank
    · refine (Law.ex_congr _ fun y => ?_).trans (Law.ex_const _ 0)
      rw [mulVec_zero]
      exact Interactive.runSteps_zero _ _ (by simp [outcomeProb])
  simp [CCAAttacker.accepts, play]

/-- An attacker can offer the messages 0 and 1, change the challenge `y` to `t y`, ask for its decryption and output the answer.
It is answered unless `t y` is the challenge. -/
theorem exists_forwarder (hG : toffoliHadamard ⊆ G) {t : Str c → Str c} (ht : HasCirc t s) :
    ∃ A : CCAAttacker G p c, A.size ≤ 12 * s + 32 ∧ A.start = zeros ∧
      ∀ b pk enc dec, A.play b pk enc dec = (enc b).pr fun y => t y ≠ y ∧ dec (t y) = some 1 := by
  obtain ⟨A, size, start, plays⟩ := exists_quantum_attacker (p := p) (S := s + 1) (σ := 0) hG
    (choose := fun _ _ => (fun b => b, Fin.elim0)) (guess := fun O x => bit (α := Option F2) (Sum.inr ()) (O (t x.2)))
    (IsProj.const _).hasCirc.hasOracleCirc
    (((HasOracleCirc.queryBit _).comp (ht.comp_proj IsProj.id.snd).hasOracleCirc).mono (by omega))
  refine ⟨A, by omega, start, fun b pk enc dec => (plays b pk enc dec).trans (Law.pr_congr _ fun y => ?_)⟩
  have read : ∀ o : Option F2, bit (α := Option F2) (Sum.inr ()) o = 1 ↔ o = some 1 := by decide
  by_cases h : t y = y <;> simp [Interactive.rejecting, read, h]

/-- Only the challenge is refused: the attacker who asks for `y₀` in the second stage gets its decryption, unless `y₀` is the
challenge. -/
theorem only_the_challenge_is_refused (hG : toffoliHadamard ⊆ G) (y₀ : Str c) : ∃ A : CCAAttacker G p c, ∀ b pk y dec,
    A.play b pk (fun _ => .pure y) dec = if y₀ ≠ y ∧ dec y₀ = some 1 then 1 else 0 := by
  obtain ⟨A, -, -, plays⟩ := exists_forwarder (p := p) (s := 0) hG (t := fun _ => y₀) (IsProj.const y₀).hasCirc
  exact ⟨A, fun b pk y dec => (plays ..).trans (Law.pr_pure _ _)⟩

/-- The decryption of the challenge is not available in the second stage: if the first stage is empty, the play does not depend
on it. -/
theorem play_ignores_challenge (A : CCAAttacker G p c) (late : A.choose = []) (b : F2) (pk : Str p) (y : Str c)
    {dec dec' : Str c → Option F2} (same : ∀ y', y' ≠ y → dec y' = dec' y') :
    A.play b pk (fun _ => .pure y) dec = A.play b pk (fun _ => .pure y) dec' := by
  have oracle : (fun y' => if y' = y then none else dec y') = fun y' => if y' = y then none else dec' y' :=
    funext fun y' => by by_cases e : y' = y <;> simp [e, same]
  simp only [CCAAttacker.play, late, runSteps, Law.ex_pure, oracle]

/-- A malleable scheme is broken: it is enough that a small circuit turns each ciphertext into another with the same message. -/
theorem not_postQuantumCCA_of_malleable (hG : toffoliHadamard ⊆ G) {t : Str c → Str c} (ht : HasCirc t s)
    (malleable : ∀ k ∈ E.gen.support, ∀ m, ∀ y ∈ (E.enc k.1 m).support, t y ≠ y ∧ E.dec k.2 (t y) = some m) (hε : ε < 1) :
    ¬PostQuantumCCA G advice E (12 * s + 32) ε := fun secure => by
  obtain ⟨A, size, start, plays⟩ := exists_forwarder (p := p) hG ht
  have bound := secure A size (start ▸ Advice.allows_iff.2 Advice.permits_zeros)
  have zero : A.accepts E 0 = 0 := (E.gen.ex_congr_support fun k hk => (plays ..).trans <|
    Law.pr_eq_zero_iff.2 fun y hy h => zero_ne_one (Option.some.inj ((malleable k hk 0 y hy).2.symm.trans h.2))).trans
      (E.gen.ex_const 0)
  have one : A.accepts E 1 = 1 := (E.gen.ex_congr_support fun k hk => (plays ..).trans <|
    Law.pr_eq_one_iff.2 (malleable k hk 1)).trans (E.gen.ex_const 1)
  rw [zero, one] at bound
  norm_num at bound
  linarith

end CCA

/-! ## One-way functions -/

section OneWay
variable {G : Set QGate} {advice : Advice} {K Y : Type} [Bits K] [Bits Y] {n s S : ℕ} {keys : Law K} {f : K → Str n → Y} {ε : ℝ}

/-- One-wayness against quantum circuits includes one-wayness against Boolean circuits. -/
theorem oneWayFamily_of_quantum (h : QOneWayFamily G advice keys f S ε) (hG : toffoliHadamard ⊆ G) (le : 9 * s + 2 * n ≤ S) :
    OneWayFamily keys f s ε := fun A hA => h (fun p => .pure (A p)) ((hA.hasQCirc hG).mono (by simpa using le))

/-- The identity is not one-way, at any size. -/
theorem not_qOneWayFamily_id (hε : ε < 1) : ¬QOneWayFamily G advice keys (fun _ (x : Str n) => x) S ε := fun h => by
  have := h (fun p => .pure p.2) hasQCirc_id.snd
  simp [Law.pr_eq] at this
  linarith

/-- From the size `2 n` on, guessing succeeds with probability at least `1 / 2 ^ n`. -/
theorem guessing_succeeds (h : QOneWayFamily G advice keys f S ε) (hG : toffoliHadamard ⊆ G) (le : 2 * n ≤ S) :
    1 / 2 ^ n ≤ ε := by
  refine le_trans (keys.const_le_ex fun k => ?_)
    (oneWayFamily_of_quantum (s := 0) h hG (by omega) (fun _ => 0) (IsProj.const _).hasCirc)
  refine le_trans (le_of_eq ?_) (Law.pr_mono (E := (· = 0)) _ fun x eq => congrArg (f k) eq.symm)
  simp [pr_unif_eq]

/-- The notion can be empty: if a preimage is longer than the input by more than `S` bits, then there is no
inverter, and every bound holds. -/
theorem qOneWayFamily_of_no_room (small : len K + len Y + S < n) : QOneWayFamily G advice keys f S ε := fun A hA => by
  classical
  obtain ⟨g, hg, -⟩ := hasQCirc_iff.1 hA
  have := card_le_of_hasQCircuit hg
  simp only [card_idx, len_prod, len_fun, len_F2, Fintype.card_fin] at this
  omega

/-- Without a gate, the negation of one bit is never inverted. -/
theorem negation_oneWay_at_zero : QOneWayFamily G advice (.pure ()) (fun _ (x : Str 1) => x + 1) 0 0 := fun A hA => by
  classical
  obtain ⟨g, hg, same⟩ := hasQCirc_iff.1 hA
  obtain ⟨w, hw⟩ := hasQCircuit_zero_iff.1 hg
  refine le_of_eq (((unif (Str 1)).ex_congr fun x => Law.pr_eq_zero_iff.2 fun a ha eq => ?_).trans (Law.ex_const _ 0))
  obtain rfl : a = x := add_right_cancel eq
  have copied : toBools a = toBools ((), a + 1) ∘ w := by
    have : toBools a ∈ ((A ((), a + 1)).map toBools).support := Law.mem_support_map.2 ⟨a, ha, rfl⟩
    simpa [← same, hw] using this
  have first := congrFun copied ⟨0, ()⟩
  rw [Function.comp_apply] at first
  rcases hj : w ⟨0, ()⟩ with e | ⟨i, _⟩
  · exact e.elim
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [hj] at first
    have differ : ∀ b : F2, decide (b = 1) ≠ decide (b + 1 = 1) := by decide
    exact differ (a 0) first

end OneWay

/-! ## Obfuscation -/

section Obfuscation
variable {G : Set QGate} {advice : Advice} {l t m s S : ℕ} {P : Type} [Bits P] {O : Obfuscator l t m P} {ε : ℝ}

/-- An obfuscator whose output depends only on the function hides perfectly. -/
theorem qHides_of_canonical (canonical : ∀ C C', C.run = C'.run → O.obf C = O.obf C') : QHides G advice O S 0 :=
  fun C C' same => canonical C C' same ▸ QIndist.refl _

/-- One bit that differs between the programs for two circuits with the same function breaks hiding, without a gate. -/
theorem not_qHides_of_leak {C C' : Gates (Fin l) (Fin m) t} (same : C.run = C'.run) (j : Idx P)
    (zero : ∀ y ∈ (O.obf C).support, bit j y = 0) (one : ∀ y ∈ (O.obf C').support, bit j y = 1) (hε : ε < 1) :
    ¬QHides G advice O S ε := fun h => by
  have bound := qIndist_iff.1 (h C C' same) (fun y => .pure (bit j y))
    (hasQCirc_id.select (bit j) (fun _ => j) (fun _ _ _ => rfl) fun _ _ => rfl)
  rw [((O.obf C).ex_congr_support fun y hy => by rw [zero y hy, Law.pr_pure, ite_eq_right zero_ne_one]).trans (Law.ex_const _ 0),
    ((O.obf C').ex_congr_support fun y hy => by rw [one y hy, Law.pr_pure, ite_eq_left rfl]).trans (Law.ex_const _ 1)] at bound
  norm_num at bound
  linarith

/-- There is something to hide in the shape that `QObfuscationExists` uses: two different circuits with the same function. -/
theorem exists_equivalent_circuits (n : ℕ) :
    ∃ C C' : Gates (Fin (n + 1)) (Fin (n + 1)) (n + 1), C ≠ C' ∧ C.run = C'.run :=
  ⟨⟨fun _ _ _ => 0, fun _ => .inl 0, fun _ => .inl 0, .inl⟩, ⟨fun _ _ _ => 1, fun _ => .inl 0, fun _ => .inl 0, .inl⟩,
    fun h => zero_ne_one (α := F2) (congrFun₃ (congrArg Gates.op h) 0 0 0), rfl⟩

/-- Hiding from quantum circuits includes hiding from Boolean circuits. -/
theorem hides_of_qHides (h : QHides G advice O S ε) (hG : toffoliHadamard ⊆ G) (le : 9 * s + 2 ≤ S) : O.Hides s ε :=
  fun C C' same => (h C C' same).indist hG le

/-- At the polynomial level, obfuscation against quantum circuits is obfuscation against Boolean circuits. -/
theorem obfuscationExists_of_quantum (h : QObfuscationExists G advice Polynomially) (hG : toffoliHadamard ⊆ G) :
    ObfuscationExists Polynomially := by
  obtain ⟨p, O, efficient, secure⟩ := h
  refine ⟨p, O, efficient, fun j => ?_⟩
  filter_upwards [secure (j + 1), Filter.eventually_ge_atTop 11] with n secure large
  have pos : 0 < n ^ j := Nat.pow_pos (by omega)
  have room : 11 * n ^ j ≤ n ^ (j + 1) := pow_succ' n j ▸ Nat.mul_le_mul_right _ large
  have loss : (1 / (n ^ (j + 1) : ℕ) : ℝ) ≤ 1 / (n ^ j : ℕ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.2 pos) (Nat.cast_le.2 (by omega))
  exact ⟨fun C => (secure.1 C).trans loss, fun C C' same D hD =>
    (hides_of_qHides (s := n ^ j) secure.2 hG (by omega) C C' same D hD).trans loss⟩

/-- The conclusions at the size `2 ^ n` include those at polynomial size. -/
theorem polynomially_of_exponential :
    (PostQuantumCCAEncryptionExists G advice (AtSize (2 ^ ·)) → PostQuantumCCAEncryptionExists G advice Polynomially) ∧
    (QObfuscationExists G advice (AtSize (2 ^ ·)) → QObfuscationExists G advice Polynomially) :=
  ⟨fun ⟨p, s, c, E, efficient, secure⟩ => ⟨p, s, c, E, efficient, Level.of_exponential secure fun _ _ _ _ _ h hS hε =>
      ⟨h.1.mono hε, fun A size allowed => (h.2 A (size.trans hS) allowed).trans hε⟩⟩,
    fun ⟨p, O, efficient, secure⟩ => ⟨p, O, efficient, Level.of_exponential secure fun _ _ _ _ _ h hS hε =>
      ⟨h.1.mono hε, fun C C' same => (h.2 C C' same).mono hS hε⟩⟩⟩

end Obfuscation

end Shared.Quantum.Sanity.QuantumSecurityGames
