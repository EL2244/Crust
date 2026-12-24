import EquivalenceEncryption.Statements
import EquivalenceEncryption.Computers
import EquivalenceEncryption.Security.SamplingErrors

/-! # Checks on the definition of an attacker

Security is a claim about all efficient attackers, so it would say little if the definition left some out. -/

noncomputable section
namespace EquivalenceEncryption
open Matrix Complexity Cryptography Shared Shared.Quantum Circuits Filter

/-! ## Every quantum attacker has a strategy -/

/-- A vector is its length times a state, and a state has a distribution of outcomes. -/
theorem exists_outcome_law {ι : Type} [Fintype ι] [Nonempty ι] (ψ : Ket ι) :
    ∃ ν : Law ι, ∀ E, outcomeProb ψ E = normSq ψ * ν.pr E := by
  by_cases zero : normSq ψ = 0
  · exact ⟨unif ι, fun E => by rw [zero, zero_mul, normSq_eq_zero.1 zero]; simp [outcomeProb]⟩
  refine ⟨.ofMass (fun i => ‖ψ i‖ ^ 2 / normSq ψ) (fun i => div_nonneg (sq_nonneg _) (normSq_nonneg ψ))
    ((Finset.sum_div ..).symm.trans (div_self zero)), fun E => ?_⟩
  rw [Law.pr, Law.ex_ofMass, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp [mul_div_cancel₀ _ zero]

theorem normSq_codeOp {n : ℕ} (code : GateList) (ψ : Ket (Fin n → Bool)) :
    normSq (codeOp numberedGate n code *ᵥ ψ) = normSq ψ :=
  (isUnitary_codeOp (fun k => invertibleGates_standardGates.unitary _ (numberedGate_mem k)) code).normSq_mulVec ψ

/-- Draw the outcome of the first measurement. The collapsed state then gives a distribution of the guess for each challenge. -/
theorem every_quantum_attacker_counts : EveryQuantumAttackerCounts := fun α C P => by
  have total (a : α) : ∑ u, normSq (P.collapsed a u) = 1 := by
    simp only [QuantumAttacker.collapsed, ← outcomeProb_eq_normSq]
    rw [sum_outcomeProb, normSq_codeOp, isState_zeros.normSq_eq]
  choose last eq using fun a u (c : C a) =>
    exists_outcome_law (codeOp numberedGate _ (P.second a (.ofFn u, c)) *ᵥ P.collapsed a u)
  refine ⟨fun a => (Law.ofMass _ (fun _ => normSq_nonneg _) (total a)).map fun u =>
    (P.messages a (.ofFn u), fun c => (last a u c).map fun z => P.guess a ((.ofFn u, c), .ofFn z)), fun a c E => ?_⟩
  simp only [QuantumAttacker.prob_eq_sum, QuantumAttacker.branch, eq, normSq_codeOp]
  rfl

/-! ## Attackers can do what algorithms can -/

/-- The two messages of one bit. -/
def Messages.oneBit : Messages := ⟨([false], [true]), rfl⟩

/-- An attacker can run any efficient test on the challenges that can really occur, since these are short. -/
theorem Computer.Samples.plays_on_support {c : Computer} {α : Type} [Coded α] {C : α → Type} [∀ a, Coded (C a)]
    {test : ∀ a, C a → Law F2} (h : c.Samples fun x : Σ a, C a => test x.1 x.2) (m : Messages) {challenges : ∀ a, Law (C a)}
    (fast : Samplable challenges) : ∃ guess : ∀ a, C a → Law Bool, (c.Plays fun a => .pure (m, guess a)) ∧
      ∀ a, ∀ x ∈ (challenges a).support, guess a x = (test a x).map fun y => decide (y = 1) := by
  obtain ⟨N, hN, short⟩ := exists_bound_on_support (size := fun _ x => codeLength x) fast (by efficient)
  obtain ⟨other, computed, possible⟩ := (samplable_iff.1 fast).exists_ptime
  have bounded : Bounded enc fun a => {x : C a // codeLength x ≤ N a} :=
    ⟨N, hN.pbound, fun _ x => (codeLength_eq x.val).ge.trans x.property⟩
  have restricted := h.comp (fun x : Σ a, {x : C a // codeLength x ≤ N a} => ⟨x.1, x.2.val⟩) (by polytime)
  have cut : PTime (ext enc C) fun x => if codeLength x.2 ≤ N x.1 then x.2 else other x.1 := by ptime
  refine ⟨_, plays_on_part (f := fun a (x : {x : C a // codeLength x ≤ N a}) => test a x.val) restricted bounded m
    (part := fun a x => ⟨if codeLength x ≤ N a then x else other a, by split_ifs with le; exacts [le, short a _ (possible a)]⟩)
    (guess := fun _ y => decide (y.1 = 1)) (efficient_iff.2 cut) (by efficient), fun a x mem => ?_⟩
  simp only [ite_eq_left (short a x mem)]

/-- The attacker chooses the messages 0 and 1, and runs the distinguisher on the challenge. -/
theorem secure_schemes_hide_a_bit : SecureSchemesHideABit := by
  rintro p E 𝓜 fast secure D ⟨advice, machine, allowed, runs, eq⟩
  obtain ⟨guess, plays, agrees⟩ := Computer.Samples.plays_on_support (c := 𝓜.computer)
    (test := fun (a : Σ k, List Bool × Instance (p k) (4 * k)) c => machine ⟨a.1, a.2.1, a.2.2, c⟩)
    (runs.comp _ (by polytime)) .oneBit
    (challenges := fun a => (unif Bool).bind fun b => (E a.1).enc a.2.2 [b]) (by efficient [fast.enc.call₂, pSample_fairBool])
  have same (k : ℕ) (pk : Instance (p k) (4 * k)) (b : Bool) :
      (((E k).enc pk [b]).bind (guess ⟨k, advice k, pk⟩)).pr (· = true) =
        ((E k).enc pk [b]).ex fun c => (D k (pk, c)).pr (· = 1) := by
    rw [Law.pr_bind]
    refine Law.ex_congr_support _ fun c hc => ?_
    simp [agrees ⟨k, advice k, pk⟩ c (Law.mem_support_bind.2 ⟨b, mem_support_unif b, hc⟩), eq]
  have advantages (k : ℕ) : advantage (D k) ((E k).view fun _ => [false]) ((E k).view fun _ => [true]) =
      cpaAdvantage (E k).gen (E k).enc fun pk => .pure (.oneBit, guess ⟨k, advice k, pk⟩) := by
    simp only [cpaAdvantage_eq, edge_wins, Law.ex_pure, Messages.oneBit, same, Law.ex_sub]
    exact abs_sub_comm _ _
  simpa only [advantages] using secure _ ⟨advice, _, allowed, plays, fun _ _ => rfl⟩

/-- The attacker chooses the messages 0 and 1 and reads the challenge. Its advantage is 1. -/
theorem plaintext_is_insecure : PlaintextIsInsecure := fun 𝓜 secure => by
  have noAdvice : 𝓜.Allows fun _ => [] := by simp [Model.Allows, PolyBounded.const]
  have idle : 𝓜.computer.Samples fun _ : Σ _ : ℕ, List Bool × Unit => Law.pure () := .of_samplable (by efficient)
  have reads := idle.plays (C := fun _ => List Bool) .oneBit (guess := fun _ x => decide (x.2 = [true])) (by efficient)
  have negligible := secure _ ⟨_, _, noAdvice, reads, fun _ _ => rfl⟩
  obtain ⟨k, small, large⟩ := ((negligible.abs_le_inv_pow 1).and (eventually_gt_atTop 1)).exists
  have one : (1 : ℝ) ≤ (k : ℝ)⁻¹ := by simpa [cpaAdvantage_eq, edge_wins, Messages.oneBit, Law.pr_pure] using small
  exact one.not_gt (inv_lt_one_of_one_lt₀ (by exact_mod_cast large))

/-- The attacker can only guess, and the message 1 is always decrypted to 0. -/
theorem erasing_is_secure_but_incorrect : ErasingIsSecureButIncorrect := by
  refine ⟨fun 𝓜 A _ => ?_, fun correct => ?_⟩
  · have zero (k : ℕ) (pk : Unit) : edge (wins (A k pk) fun m => Law.pure m.length) = 0 :=
      edge_wins_eq_zero fun _ _ length => congrArg Law.pure length
    simp only [cpaAdvantage_eq, Law.ex_pure, zero, abs_zero]
    exact Asymptotics.superpolynomialDecay_zero atTop fun k : ℕ => (k : ℝ)
  · obtain ⟨k, rarely, pos⟩ := ((correct 0).and (eventually_gt_atTop 0)).exists
    have one : (1 : ℝ) ≤ 1 / 2 ^ (4 * k) := by simpa [Encryption.error, Law.pr_pure] using rarely (fun _ => [true]) fun _ => le_rfl
    exact one.not_gt ((div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega)))

/-! ## The first phase of an attack -/

theorem superpositions_are_kept : SuperpositionsAreKept := by
  rintro α C ⟨kept, measured, first, messages, second, guess⟩ a c E (none : measured a = 0)
  have same : QuantumAttacker.prob ⟨kept, measured, first, messages, second, guess⟩ a c E =
      QuantumAttacker.prob ⟨kept, fun _ => measured a, first, messages, second, guess⟩ a c E := rfl
  have unmeasured (u : Fin 0 → Bool) (ψ : Ket (Fin (kept a + 0) → Bool)) : proj (fun z => z ∘ Fin.natAdd (kept a) = u) *ᵥ ψ = ψ :=
    funext fun z => (proj_mulVec ..).trans (ite_eq_left (Subsingleton.elim _ _))
  rw [same, none]
  dsimp only [QuantumAttacker.prob]
  rw [Fintype.sum_unique, unmeasured, codeOp_append, mulVec_mulVec]
  rfl

/-- An attacker that keeps no qubits measures them all, and its second circuit is empty. -/
theorem QuantumAttacker.prob_of_kept_eq_zero {q : ℕ} (code : GateList) (E : List Bool → Prop) :
    (∑ u : Fin q → Bool, outcomeProb (proj (fun z => z ∘ Fin.natAdd 0 = u) *ᵥ codeOp numberedGate (0 + q) code *ᵥ zeros)
      fun _ => E (.ofFn u)) = outcomeProb (codeOp numberedGate q code *ᵥ zeros) fun z => E (.ofFn z) := by
  have same {n : ℕ} (h : q = n) : (outcomeProb (codeOp numberedGate q code *ᵥ zeros) fun z => E (.ofFn z)) =
      outcomeProb (codeOp numberedGate n code *ᵥ zeros) fun z => E (.ofFn z) := by rw [h]
  rw [same (Nat.zero_add q).symm]
  generalize codeOp numberedGate (0 + q) code *ᵥ zeros = ψ
  have all (z : Fin (0 + q) → Bool) : List.ofFn z = List.ofFn (z ∘ Fin.natAdd 0) := List.ext_getElem (by simp) (by simp)
  classical
  simp only [all]
  rw [outcomeProb_comp ψ (fun z => z ∘ Fin.natAdd 0) fun u => E (.ofFn u)]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : E (.ofFn u) <;> simp [h, outcomeProb_eq_normSq ψ]

theorem Computer.Samples.plays_after {c : Computer} {α : Type} [Coded α] {C : α → Type} [∀ a, Coded (C a)]
    {choose : α → Law (Messages × List Bool)} (h : c.Samples choose) {guess : ∀ a, List Bool × C a → Bool}
    (fast : Efficient guess) : c.Plays fun a => (choose a).map fun (m, state) => (m, fun x => .pure (guess a (state, x))) := by
  cases c
  · exact ⟨choose, fun a x => .pure (guess a x), h, by efficient [fast.call], fun _ => rfl⟩
  obtain ⟨q, hq, U, read, hU, reads, eq⟩ := qSamplable_iff.1 h
  obtain ⟨code, hcode, operator⟩ := hU.exists_code
  refine ⟨⟨fun _ => 0, q, code, fun a u => (read a fun i => u.getD i.val false).1, fun _ _ => [],
    fun a x => guess a ((read a fun i => x.1.1.getD i.val false).2, x.1.2)⟩,
    ⟨(PTime.const 0).polyTime, hq.polyTime, hcode.polyTime, ?_, (PTime.const []).polyTime, ?_⟩, fun a x E => ?_⟩
  · exact efficient_iff.2 (by dsimp only; ptime)
  · exact efficient_iff.2 (by dsimp only; ptime [fast.call])
  refine (eq a fun y => E (y.1, guess a (y.2, x))).trans ?_
  dsimp only [QuantumAttacker.prob]
  simp only [codeOp, one_mulVec]
  rw [← operator, QuantumAttacker.prob_of_kept_eq_zero (code a) fun u =>
    E ((read a fun i => u.getD i.val false).1, guess a ((read a fun i => u.getD i.val false).2, x))]
  exact outcomeProb_congr _ fun z _ => by simp

theorem attackers_choose_their_messages : AttackersChooseTheirMessages := by
  rintro 𝓜 PK C _ _ choose guess ⟨advice, machine, allowed, runs, eq⟩ fast
  exact ⟨advice, _, allowed, runs.plays_after (guess := fun a => guess a.1) (by efficient [fast.call]),
    fun k pk => congrArg (Law.map · _) (eq k pk)⟩

/-! ## The algorithms of a model -/

theorem Model.HasAlgorithm.quantum_advised {𝓜 : Model} {X Y : ℕ → Type} [∀ k, Coded (X k)] [∀ k, Coded (Y k)]
    {A : ∀ k, X k → Law (Y k)} (h : 𝓜.HasAlgorithm A) : Model.HasAlgorithm ⟨.quantum, true⟩ A := by
  obtain ⟨advice, machine, allowed, runs, eq⟩ := h
  refine ⟨advice, machine, (ite_eq_left rfl).mpr allowed.polyBounded, ?_, eq⟩
  obtain ⟨_ | _, _⟩ := 𝓜
  exacts [.of_samplable runs, runs]

/-- The output is computed from polynomially many qubits, by a machine whose input is short because the advice is. -/
theorem not_hasAlgorithm_two_pow : ¬Model.HasAlgorithm ⟨.quantum, true⟩ fun (k : ℕ) (_ : Unit) => Law.pure (2 ^ k : ℕ) := by
  rintro ⟨advice, machine, allowed, runs, eq⟩
  obtain ⟨qubits, few, U, read, -, fast, law⟩ := qSamplable_iff.1 runs
  obtain ⟨N, hN, le⟩ := exists_common_bound (e := enc) (r := fun x : Σ a, Fin (qubits a) → Bool => read x.1 x.2) fast (by ptime)
  obtain ⟨c, polynomial⟩ := hN.pbound
  have short := allowed.polyBounded
  have bounded : PolyBounded fun k => 2 ^ k := by
    refine PolyBounded.mono (g := fun k => (2 * k + 4 * (advice k).length + 6) ^ c) (by fun_prop) fun k => ?_
    obtain ⟨z, written⟩ : ∃ z, read ⟨k, advice k, ()⟩ z = 2 ^ k := by
      by_contra! never
      simpa [← eq, Law.pr_pure, outcomeProb, never] using law ⟨k, advice k, ()⟩ (· = 2 ^ k)
    refine ((written.ge.trans (le ⟨_, z⟩)).trans (polynomial _)).trans (Nat.pow_le_pow_left ?_ c)
    have advice_le := size_enc_list_le (l := advice k) (k := 3) fun b _ => by cases b <;> decide
    change (enc k).size + ((enc (advice k)).size + 1 + 1) + 1 + 1 ≤ _
    rw [size_enc_nat]
    omega
  obtain ⟨d, hd⟩ := polyBounded_iff_eventually.1 bounded
  obtain ⟨k, above, below⟩ := (hd.and (eventually_poly_le_two_pow d)).exists
  have : (2 ^ k : ℝ) ≤ k ^ d := by exact_mod_cast above
  linarith [show (0 : ℝ) ≤ k ^ d by positivity]

theorem models_have_their_algorithms : ModelsHaveTheirAlgorithms := fun 𝓜 => by
  refine ⟨fun X Y _ _ A => ⟨fun fast => ?_, fun h => h.quantum_advised⟩, fun h => not_hasAlgorithm_two_pow h.quantum_advised⟩
  exact ⟨fun _ => [], fun a => A a.1 a.2.2, by simp [Model.Allows, PolyBounded.const], .of_samplable (by efficient [fast.call]),
    fun _ _ => rfl⟩

end EquivalenceEncryption
