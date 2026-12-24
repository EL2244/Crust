import WorstCaseEquivalence.Sanity
import Shared.Quantum.Circuits.ChosenCiphertexts
import Shared.Quantum.Circuits.Phases

/-!
# Tests of the quantum definitions

Quantum solvers can do what classical ones do, a tiny quantum circuit does not solve the problem, every quantum circuit that tells
two messages apart is an attacker, and a large enough attacker wins. The proofs of the theorems do not use this file.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Cryptography Equiv Matrix Shared.Quantum

variable {n : ℕ} {gates : Set QGate} {advice : Advice}

/-- Hardness against quantum circuits implies hardness against classical circuits that are smaller by a constant factor and by
the lengths of the input and the output. -/
theorem QuantumHard.hard {K : GivenField} {s t : ℝ} (h : QuantumHard gates advice K n t) (universal : toffoliHadamard ⊆ gates)
    (smaller : 13 * (2 : ℝ) ^ s + 4 * len (TwoCodes K n) + 2 * len (Option (Perm (Fin n))) ≤ 2 ^ t) : Hard K n s := by
  refine fun ⟨solver, circuit, solves⟩ => h ⟨solver, (circuit.hasQCirc universal).mono (Nat.le_floor ?_), solves⟩
  push_cast
  linarith [Nat.floor_le (Real.rpow_nonneg two_pos.le s)]

/-- Flipping qubits that no gate touches can be left until the end. -/
private theorem op_mulVec_flip {ι : Type} [Fintype ι] [DecidableEq ι] (mask : ι → Bool) (C : QCircuit gates ι)
    (untouched : ∀ g ∈ C, ∀ k, mask (g.wires k) = false) (ψ : Ket (ι → Bool)) :
    (C.op *ᵥ fun z => ψ fun i => xor (z i) (mask i)) = fun z => (C.op *ᵥ ψ) fun i => xor (z i) (mask i) := by
  induction C generalizing ψ with
  | nil => simp
  | cons g C ih =>
    have off := untouched g List.mem_cons_self
    have step : (g.op *ᵥ fun z => ψ fun i => xor (z i) (mask i)) = fun z => (g.op *ᵥ ψ) fun i => xor (z i) (mask i) := by
      funext y
      rw [PlacedGate.op, onWires_mulVec, onWires_mulVec]
      congr 1
      · congr 1
        funext v
        congr 1
        funext i
        by_cases h : i ∈ Set.range g.wires
        · obtain ⟨k, rfl⟩ := h
          simp [off]
        · rw [overwrite_of_notMem _ _ _ h, overwrite_of_notMem _ _ _ h]
      · funext k
        simp [off]
    rw [QCircuit.op_cons, ← mulVec_mulVec, ← mulVec_mulVec, step, ih fun g hg => untouched g (List.mem_cons_of_mem _ hg)]

/-- An output qubit does not depend on the input qubits that no gate touches. -/
private theorem prob_eq_of_untouched {In Out : Type} [Fintype In] [DecidableEq In] (A : CircuitAlgorithm gates In Out)
    (σ : Ket (Fin A.ancillas → Bool)) (o : Out) {x x' : In → Bool}
    (same : ∀ i, (A.output o = .inl i ∨ ∃ g ∈ A.circuit, ∃ k, g.wires k = .inl i) → x i = x' i) :
    (A.probWithAdvice σ x' fun y => y o = false) = A.probWithAdvice σ x fun y => y o = false := by
  classical
  let mask : In ⊕ Fin A.ancillas → Bool := Sum.elim (fun i => xor (x i) (x' i)) fun _ => false
  have off (w) (h : A.output o = w ∨ ∃ g ∈ A.circuit, ∃ k, g.wires k = w) : mask w = false := by
    obtain i | _ := w
    · simp [mask, same i h]
    · rfl
  have input : inputState x' σ = fun z => inputState x σ fun i => xor (z i) (mask i) := by
    funext z
    refine congrArg₂ (· * ·) (ket_apply_congr ?_) (congrArg σ (funext fun _ => by simp [mask]))
    simp only [funext_iff, Function.comp_apply, mask, Sum.elim_inl]
    exact forall_congr' fun i => by cases z (.inl i) <;> cases x i <;> cases x' i <;> simp
  have flip : Function.Involutive fun (z : In ⊕ Fin A.ancillas → Bool) i => xor (z i) (mask i) :=
    fun z => funext fun i => by simp
  simp only [CircuitAlgorithm.probWithAdvice, outcomeProb]
  rw [input, op_mulVec_flip mask _ fun g hg k => off _ (.inr ⟨g, hg, k, rfl⟩)]
  refine Fintype.sum_equiv flip.toPerm _ _ fun z => ?_
  simp [off _ (.inl rfl)]

/-- A circuit that is too small to touch every entry of a generator matrix does not solve the problem. So `QuantumHard` can be
true, if the gates act on at most `k` qubits. -/
theorem quantumHard_of_small (K : GivenField) {s : ℝ} {k : ℕ} (arity : ∀ g ∈ gates, g.arity ≤ k)
    (small : k * ⌊(2 : ℝ) ^ s⌋₊ + 1 < n ^ 2) : QuantumHard gates advice K n s := by
  classical
  letI := Fintype.ofFinite (Idx (TwoCodes K n))
  rintro ⟨solver, circuit, solves⟩
  obtain ⟨run, ⟨A, σ, size, -, prob⟩, eq⟩ := hasQCirc_iff.1 circuit
  let flag : Idx (Option (Perm (Fin n))) := Sum.inl ()
  let touched := A.output flag :: A.circuit.flatMap fun g => List.ofFn g.wires
  have few : touched.length ≤ k * ⌊(2 : ℝ) ^ s⌋₊ + 1 := by
    have : (A.circuit.flatMap fun g => List.ofFn g.wires).length ≤ A.circuit.length * k := by
      rw [List.length_flatMap]
      simpa using List.sum_le_length_nsmul (A.circuit.map fun g => (List.ofFn g.wires).length) k (by
        simp only [List.mem_map, List.length_ofFn]
        rintro _ ⟨g, -, rfl⟩
        exact arity _ g.mem)
    have : A.circuit.length * k ≤ k * ⌊(2 : ℝ) ^ s⌋₊ := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans size)
    simp only [touched, List.length_cons]
    omega
  obtain ⟨p, unread⟩ := exists_entry_notMem (read := touched.filterMap (Sum.elim entryOf fun _ => none))
    ((List.length_filterMap_le ..).trans_lt (few.trans_lt small))
  refine not_solves_of_blind (p := p) ?_ solves
  have none_eq (I) : (solver I).pr (· = none) = A.probWithAdvice σ (toBools I) fun y => y flag = false := by
    rw [← prob, eq, Law.pr_map]
    refine Law.pr_congr _ fun o => (eq_none_iff_bit o).trans ?_
    exact (by decide : ∀ b : F2, b = 0 ↔ decide (b = 1) = false) _
  rw [none_eq, none_eq]
  refine prob_eq_of_untouched A σ flag fun i hi => ?_
  refine congrArg (fun b : F2 => decide (b = 1)) (bit_singleEntry fun h => unread (List.mem_filterMap.2 ⟨.inl i, ?_, h⟩)).symm
  obtain h | ⟨g, hg, j, h⟩ := hi
  · exact h ▸ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨g, hg, List.mem_ofFn.2 ⟨j, h⟩⟩)

/-- A quantum circuit that reads the key and the ciphertext, with its advice, gives the guess of a quantum attacker, whose size is
larger by the length of the input. Its two messages are all zeros and all ones. -/
theorem QuantumAttacker.exists_of_guess (universal : toffoliHadamard ⊆ gates) {D : PublicKey n × Ciphertext n → Law F2} {S : ℕ}
    (circuit : HasQCirc gates advice D S) : ∃ A : QuantumAttacker gates n, advice.Allows A.start ∧
      A.size ≤ S + len (PublicKey n × Ciphertext n) + 3 ∧ ∀ E, A.success E =
      E.gen.ex fun keys => (unif F2).ex fun b => (E.enc keys.1 fun _ => b).ex fun c => (D (keys.1, c)).pr (· = b) := by
  letI := Fintype.ofFinite (Idx (PublicKey n × Ciphertext n))
  letI := Classical.decEq (Idx (PublicKey n × Ciphertext n))
  obtain ⟨g, hg, computes⟩ := hasQCirc_iff.1 circuit
  -- The qubits are the key, the ciphertext, one for each message, and the ancillas of the circuit.
  obtain ⟨⟨a, C, out⟩, σ, short : C.length + a ≤ S, allowed, prob⟩ := hg.restrict (ι := _ ⊕ F2) .inl
  let Qubit := ((Idx (PublicKey n) ⊕ Idx (Ciphertext n)) ⊕ F2) ⊕ Fin a
  obtain ⟨N, count, ⟨name⟩⟩ : ∃ N, N = len (PublicKey n × Ciphertext n) + 2 + a ∧ Nonempty (Qubit ≃ Fin N) :=
    ⟨_, by rw [len_prod]; simp only [Qubit, Nat.card_sum]; simp [len], ⟨Finite.equivFin Qubit⟩⟩
  -- Until the circuit runs, the ancillas keep their state and the other qubits hold bits.
  let state x y v : Ket (Fin N → Bool) := fun z => inputState (Sum.elim (Sum.elim x y) v) σ (z ∘ name)
  have flip {f : (Fin N → Bool) → Fin N → Bool} (x' y' v') (x y v)
      (hf : ∀ z q, f z (name q) = xor (z (name q)) (Sum.elim (Sum.elim (Sum.elim x' y') v') (fun _ => false) q)) :
      basisMap f *ᵥ state x y v = state (fun i => xor (x i) (x' i)) (fun i => xor (y i) (y' i)) fun i => xor (v i) (v' i) := by
    rw [basisMap_mulVec_of_involutive fun z => funext (name.surjective.forall.2 fun q => by simp [hf])]
    funext z
    refine congrArg₂ (· * ·) (ket_apply_congr ?_) (congrArg σ (funext fun _ => by simp [hf]))
    have move : ∀ a b c : Bool, xor a b = c ↔ a = xor c b := by decide
    simp only [funext_iff, Function.comp_apply, hf, Sum.elim_inl, move]
    refine forall_congr' ?_
    rintro ((_ | _) | _) <;> rfl
  let A : QuantumAttacker gates n :=
    { qubits := N
      start := state (fun _ => false) (fun _ => false) fun _ => false
      key := ⟨fun i => name (.inl (.inl (.inl i))), fun _ _ h => by simpa [Qubit] using h⟩
      choose := [⟨.not, universal (.inl rfl), wire₁ (name (.inl (.inr 1)))⟩]
      messages p := name (.inl (.inr p.1))
      challenge := ⟨fun i => name (.inl (.inl (.inr i))), fun _ _ h => by simpa [Qubit] using h⟩
      guess := C.relabel name.toEmbedding
      output := name (out ()) }
  have toggle (p : Prop) [Decidable p] (b : Bool) : (if p then !b else b) = xor b (decide p) := by by_cases p <;> simp [*]
  have afterKey (pk) : writeBits A.key pk *ᵥ A.start = state (toBools pk) (fun _ => false) fun _ => false := by
    refine (flip (toBools pk) (fun _ => false) (fun _ => false) _ _ _ fun z => ?_).trans (by simp)
    have wire (i) : A.key i = name (.inl (.inl (.inl i))) := rfl
    rintro (((_ | _) | _) | _) <;> simp only [wire] <;> simp [Qubit, toBools, toggle]
  have afterChoose (x y) : A.choose.op *ᵥ state x y (fun _ => false) = state x y (· = 1) := by
    rw [QCircuit.op, QCircuit.op, Matrix.one_mul, PlacedGate.op, onWires_not]
    refine (flip (fun _ => false) (fun _ => false) (· = 1) _ _ _ fun z => ?_).trans (by simp)
    rintro (((_ | _) | b) | _) <;> simp [Qubit, Function.update_apply]
    by_cases h : b = 1 <;> simp [h]
  have afterChallenge (x c v) : writeBits A.challenge c *ᵥ state x (fun _ => false) v = state x (toBools c) v := by
    refine (flip (fun _ => false) (toBools c) (fun _ => false) _ _ _ fun z => ?_).trans (by simp)
    have wire (i) : A.challenge i = name (.inl (.inl (.inr i))) := rfl
    rintro (((_ | _) | _) | _) <;> simp only [wire] <;> simp [Qubit, toBools, toggle]
  have measured (x y) {rest : (F2 × Fin n → F2) → Ket (Fin N → Bool) → ℝ} (zero : ∀ μ, rest μ 0 = 0) :
      measureBits A.messages (state x y (· = 1)) rest = rest (·.1) (state x y (· = 1)) := by
    classical
    have held (z) (h : state x y (· = 1) z ≠ 0) (p) : z (A.messages p) = decide (p.1 = 1) :=
      congrFun (not_not.1 fun e => left_ne_zero_of_mul h (ket_of_ne e)) (.inr p.1)
    have inj : ∀ u v : F2, decide (u = 1) = decide (v = 1) → u = v := by decide
    refine (Fintype.sum_eq_single _ fun μ ne => ?_).trans (congrArg _ (funext fun z => ?_))
    · refine (congrArg (rest μ) (funext fun z => ?_)).trans (zero μ)
      rw [proj_mulVec]
      exact ite_eq_right_iff.2 fun h => not_not.1 fun h' => ne (funext fun p => inj _ _ ((h p).symm.trans (held z h' p)))
    · rw [proj_mulVec]
      exact ite_eq_left_iff.2 fun h => (not_not.1 fun h' => h (held z h')).symm
  have permitted := Advice.permits_zeros.sideBySide (ι := (Idx (PublicKey n) ⊕ Idx (Ciphertext n)) ⊕ F2) (Advice.allows_iff.1 allowed)
  have start : A.start = fun z => sideBySide zeros σ (z ∘ name) :=
    funext fun z => congrArg (fun x => ket x _ * _) (by ext ((_ | _) | _) <;> rfl)
  refine ⟨A, Advice.allows_iff.2 ⟨?_, fun h => ?_⟩, ?_, fun E => Law.ex_congr _ fun (pk, _) => Law.ex_congr _ fun b => ?_⟩
  · exact start ▸ (normSq_comp_equiv _ (renameBits name)).trans permitted.1
  · rw [start, permitted.2 h]
    exact funext (zeros_comp_equiv name)
  · simp only [QuantumAttacker.size, A, QCircuit.length_relabel, List.length_singleton]
    omega
  rw [afterKey, afterChoose, measured _ _ (by simp [outcomeProb])]
  refine Law.ex_congr _ fun c => ?_
  have same : ∀ u v : F2, decide (u = 1) = decide (v = 1) ↔ u = v := by decide
  have input : Sum.elim (toBools pk) (toBools c) = toBools (pk, c) := by ext (_ | _) <;> rfl
  have afterGuess : A.guess.op *ᵥ state (toBools pk) (toBools c) (· = 1) =
      (C.op *ᵥ inputState (Sum.elim (toBools (pk, c)) (· = 1)) σ) ∘ renameBits name := by
    rw [← input]
    exact (congrArg (· *ᵥ _) (C.op_relabel name.toEmbedding)).trans (onWires_equiv_mulVec name C.op _)
  rw [afterChallenge, afterGuess]
  refine (outcomeProb_comp_equiv _ (fun z => z (out ()) = decide (b = 1)) (renameBits name)).trans ?_
  refine (prob _ fun y => y () = decide (b = 1)).symm.trans ?_
  exact (congrArg (Law.pr · _) (computes (pk, c))).trans ((Law.pr_map ..).trans (Law.pr_congr _ fun _ => same _ _))

/-- Security against quantum circuits implies that of the shared library: smaller circuits, with the same gates and advice, cannot
tell the message of zeros from that of ones. -/
theorem QuantumSecure.indist {S : ℕ} {t : ℝ} (secure : QuantumSecure gates advice n t) (universal : toffoliHadamard ⊆ gates)
    (smaller : (S + len (PublicKey n × Ciphertext n) + 3 : ℕ) ≤ (2 : ℝ) ^ t) :
    QIndist gates advice S (2 * 2 ^ (-t)) ((scheme n).view fun _ _ => 0) ((scheme n).view fun _ _ => 1) := by
  intro D circuit
  obtain ⟨A, allowed, size, success⟩ := QuantumAttacker.exists_of_guess universal circuit
  have := abs_lt.1 (secure A ((Nat.cast_le.2 size).trans smaller) allowed)
  have eq : A.success (scheme n) = (1 - (((scheme n).view fun _ _ => 0).bind D).pr (· = 1) +
      (((scheme n).view fun _ _ => 1).bind D).pr (· = 1)) / 2 := by
    have zero (μ : Law F2) : μ.pr (· = 0) = 1 - μ.pr (· = 1) :=
      (μ.pr_congr (by decide : ∀ b : F2, b = 0 ↔ ¬b = 1)).trans (μ.pr_not _)
    simp only [success, ex_unif_F2, zero, Law.ex_div_const, Law.ex_add, Law.ex_sub, Law.ex_const]
    rfl
  exact abs_le.2 ⟨by linarith [this.2], by linarith [this.1]⟩

/-- A large enough quantum circuit breaks the scheme. -/
theorem exists_not_quantumSecure (universal : toffoliHadamard ⊆ gates) (pos : 0 < n) : ∃ s, ¬QuantumSecure gates advice n s := by
  obtain ⟨D, decrypts⟩ := exists_decryptor pos
  obtain ⟨A, allowed, -, success⟩ := QuantumAttacker.exists_of_guess (advice := advice) universal
    ((hasRandomCirc_pure (.table D)).hasQCirc universal)
  have wins : A.success (scheme n) = 1 := (success _).trans <|
    (Law.ex_congr_support _ fun keys real => Law.ex_congr _ fun b => Law.pr_eq_one_iff.2 (decrypts keys real b)).trans (by simp)
  refine ⟨(A.size + 1 : ℕ), fun secure => ?_⟩
  have small : (A.size : ℝ) ≤ 2 ^ (A.size + 1) := by exact_mod_cast A.size.le_succ.trans Nat.lt_two_pow_self.le
  have := secure A (by rwa [Real.rpow_natCast]) allowed
  rw [QuantumAttacker.advantage, wins, Real.rpow_neg two_pos.le, Real.rpow_natCast] at this
  exact this.not_ge ((inv_anti₀ two_pos (le_self_pow₀ one_le_two A.size.succ_ne_zero)).trans (by norm_num))

end WorstCaseEquivalence
