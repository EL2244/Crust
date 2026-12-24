import Shared.Complexity.Machines.Universal
import Shared.Cryptography.ZeroKnowledge.Completeness

/-! # Statistical Difference, interactive proofs and zero knowledge

This file tests `CircuitPair.distance`, `CircuitPair.entropyGap`, `statisticalDifference`, `statisticalDifferenceWith`,
`entropyDifference`, `Verifier`, `IsInteractiveProof`, `IsHonestVerifierZeroKnowledge`, `InSZK` and `Polarizable`. It computes
small instances, shows that the verifier's coins are private, and shows that soundness, zero knowledge and membership in
SZK can each fail. That SZK contains promise-BPP, is closed under complement and has both problems as complete problems is
in `Cryptography/ZeroKnowledge/Completeness`. -/

noncomputable section
namespace Cryptography.Sanity.PrimitiveZeroKnowledge
open Complexity Filter

/-! ## Statistical Difference and Entropy Difference -/

/-- Two circuits without gates, on one input bit. Each outputs this bit or a constant. -/
abbrev wirePair (a b : Fin 1 ⊕ F2 ⊕ Fin 0) : CircuitPair :=
  ⟨1, 1, fun i => ⟨0, nofun, nofun, nofun, fun _ => if i = 0 then a else b⟩⟩

/-- The distance is half the sum of the differences of the probabilities. -/
theorem distance_eq_half_sum (C : CircuitPair) :
    C.distance = (∑ y, |(C.output 0).mass y - (C.output 1).mass y|) / 2 := statDist_eq_half_sum _ _

private theorem output_constant (a b : Fin 1 ⊕ F2 ⊕ Fin 0) (i c : F2) (h : (if i = 0 then a else b) = .inr (.inl c)) :
    (wirePair a b).output i = .pure fun _ => c :=
  (law_congr fun x => funext fun k => by simp [wirePair, Netlist.run, Gates.run, h]).trans (law_const _)

private theorem output_input (b : Fin 1 ⊕ F2 ⊕ Fin 0) : (wirePair (.inl 0) b).output 0 = unif (Str 1) :=
  (law_congr fun x => funext fun k => by simp [wirePair, Netlist.run, Gates.run, Subsingleton.elim k 0]).trans law_id

/-- Different constants are at distance 1, equal ones at distance 0, and a fair bit is at distance 1/2 from a constant. -/
theorem distance_examples : (wirePair (.inr (.inl 0)) (.inr (.inl 1))).distance = 1 ∧
    (wirePair (.inr (.inl 0)) (.inr (.inl 0))).distance = 0 ∧ (wirePair (.inl 0) (.inr (.inl 0))).distance = 1 / 2 := by
  have sum (φ : Str 1 → ℝ) : ∑ y, φ y = φ (fun _ => 0) + φ fun _ => 1 := by
    rw [show (Finset.univ : Finset (Str 1)) = {fun _ => 0, fun _ => 1} by decide, Finset.sum_pair (by decide)]
  have ne : ((fun _ => 0 : Str 1) = fun _ => 1) = False := eq_false (by decide)
  have ne' : ((fun _ => 1 : Str 1) = fun _ => 0) = False := eq_false (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [distance_eq_half_sum, output_constant _ _ 0 0 rfl, output_constant _ _ 1 1 rfl, sum]
    simp [Law.mass_pure, ne, ne']
  · rw [CircuitPair.distance, output_constant _ _ 0 0 rfl, output_constant _ _ 1 0 rfl, statDist_self]
  · rw [distance_eq_half_sum, output_input, output_constant _ _ 1 0 rfl, sum]
    simp [Law.mass_pure, mass_unif, ne]
    norm_num

/-- For thresholds between 0 and 1, Statistical Difference has a yes-instance and a no-instance. -/
theorem statisticalDifference_nonempty {far near : ℝ} (gap : near < far) (h0 : 0 ≤ near) (h1 : far ≤ 1) :
    (statisticalDifference far near gap).yes.Nonempty ∧ (statisticalDifference far near gap).no.Nonempty :=
  ⟨⟨_, h1.trans distance_examples.1.ge⟩, ⟨_, distance_examples.2.1.le.trans h0⟩⟩

/-- At the thresholds 2/3 and 1/3 there are a yes-instance, a no-instance and an instance outside the promise. -/
theorem statisticalDifference_examples :
    let A := statisticalDifference (2 / 3) (1 / 3)
    A.yes.Nonempty ∧ A.no.Nonempty ∧ ∃ C, C ∉ A.yes ∧ C ∉ A.no :=
  let ⟨one, zero, half⟩ := distance_examples
  ⟨⟨_, le_of_le_of_eq (by norm_num) one.symm⟩, ⟨_, zero.trans_le (by norm_num)⟩, _,
    not_le.2 (half.trans_lt (by norm_num)), not_le.2 (lt_of_lt_of_eq (by norm_num) half.symm)⟩

/-- A fair bit has exactly one bit more entropy than a constant, and this is a yes-instance of Entropy Difference. -/
theorem entropyDifference_example : (wirePair (.inl 0) (.inr (.inl 0))).entropyGap = 1 ∧
    wirePair (.inl 0) (.inr (.inl 0)) ∈ entropyDifference.yes := by
  have gap : (wirePair (.inl 0) (.inr (.inl 0))).entropyGap = 1 := by
    rw [CircuitPair.entropyGap, output_input, output_constant _ _ 1 0 rfl, Law.entropy_pure, Law.entropy_unif (Str 1)]
    simp
  exact ⟨gap, gap.ge⟩

/-- Thresholds that depend on the instance in an arbitrary way can empty the problem, so they are part of a claim. -/
theorem statisticalDifferenceWith_empty :
    let A := statisticalDifferenceWith (fun C => C.distance + 1) (fun C => C.distance - 1) fun _ => by linarith
    A.yes = ∅ ∧ A.no = ∅ :=
  ⟨Set.eq_empty_of_forall_notMem fun C (h : C.distance + 1 ≤ C.distance) => by linarith,
    Set.eq_empty_of_forall_notMem fun C (h : C.distance ≤ C.distance - 1) => by linarith⟩

/-! ## Interactive proofs and zero knowledge -/

/-- Without rounds, the verifier accepts according to its coins alone. -/
theorem acceptance_no_rounds (V : Verifier) (h : V.rounds = 0) (P : V.Prover) :
    V.acceptance P = (unif (Str V.coins)).pr fun r => V.accepts (r, []) := by
  rw [Verifier.acceptance, Verifier.view, h]
  rfl

/-- The coins are private: after a constant question no prover names `t` secret coins with probability above `2⁻ᵗ`, and after a
question that shows them some prover always does. -/
theorem coins_are_private {t : ℕ} :
    (∀ P, (guessingGame fun (_ : Str t) (_ : Str 0) => (0 : Str t)).acceptance P ≤ 1 / 2 ^ t) ∧
    ∃ P, (guessingGame fun (s : Str t) (_ : Str 0) => s).acceptance P = 1 :=
  ⟨fun P => by simpa using guessingGame.sound (ν := .pure 0) (ε := 0) (fun _ => .of_eq (law_const _) le_rfl) P,
    ⟨fun _ q => .pure q, by simp [guessingGame.acceptance_eq, Law.pr_pure]⟩⟩

/-- A prover has no memory but the conversation. A cheating prover gains nothing from private coins, which only mix such
provers. -/
theorem sound_against_mixtures {α : Type} [Coded α] {A : PromiseProblem α} {V : α → Verifier} {P : ∀ x, (V x).Prover}
    (h : IsInteractiveProof A V P) {x : α} (no : x ∈ A.no) (cheat : Law (V x).Prover) :
    ((cheat.bind (V x).view).pr fun v => (V x).accepts v) ≤ 1 / 3 := Law.ex_le_const cheat (h.sound x no)

/-- Some language is not in SZK. -/
theorem exists_not_inSZK : ∃ L : Set (List Bool), ¬(PromiseProblem.ofSet L).InSZK := by
  let A := statisticalDifference (2 / 3) (1 / 3)
  refine ⟨{w | ¬∃ C ∈ A.yes, ∃ t, (TuringMachine.ofString w).Outputs (encode w) (encode C) t}, fun h => ?_⟩
  obtain ⟨f, ⟨M, c, computes⟩, yes, no⟩ := h.reducesTo_statisticalDifference
  obtain ⟨d, hd⟩ := M.exists_description
  have run := computes d
  rw [← hd [], List.append_nil] at run
  by_cases mem : ∃ C ∈ A.yes, ∃ t, (TuringMachine.ofString d).Outputs (encode d) (encode C) t
  · obtain ⟨C, far, t, out⟩ := id mem
    exact A.disjoint _ (encode_injective (out.unique run) ▸ far) (no d (not_not.2 mem))
  · exact mem ⟨f d, yes d mem, _, run⟩

/-- Some language cannot be polarized. -/
theorem exists_not_polarizable : ∃ L : Set (List Bool), ¬(PromiseProblem.ofSet L).Polarizable :=
  exists_not_inSZK.imp fun _ h h' => h h'.inSZK

/-- The verifier that has no coins, asks nothing, hears one bit and accepts. -/
def listener : Verifier := ⟨0, 1, 0, 1, fun _ => 0, fun _ => true⟩

/-- The listener accepts whatever the prover does. -/
theorem acceptance_listener (P : listener.Prover) : listener.acceptance P = 1 := Law.pr_eq_one _ fun _ => rfl

/-- The listener is not sound for a problem that has a no-instance. -/
theorem listener_not_sound {α : Type} [Coded α] {A : PromiseProblem α} (h : A.no.Nonempty) (P : α → listener.Prover) :
    ¬IsInteractiveProof A (fun _ => listener) P := fun proof => by
  obtain ⟨x, hx⟩ := h
  have := proof.sound x hx (P x)
  rw [acceptance_listener] at this
  norm_num at this

/-- Zero knowledge is a restriction: a prover may convince the verifier of a trivial claim, and tell it something that it
could not have found out. -/
theorem exists_proof_not_zeroKnowledge : ∃ P : List Bool → listener.Prover,
    IsInteractiveProof (.ofSet Set.univ) (fun _ => listener) P ∧
      ¬IsHonestVerifierZeroKnowledge (.ofSet Set.univ) (fun _ => listener) P := by
  classical
  obtain ⟨L, hard⟩ := exists_not_inSZK
  refine ⟨fun x _ _ => .pure fun _ => if x ∈ L then 1 else 0, ⟨⟨(PTime.const 0).polyTime, (PTime.const 1).polyTime,
    (PTime.const 0).polyTime, (PTime.const 1).polyTime, (PTime.const (0 : Str 0)).polyTime, (PTime.const true).polyTime⟩,
    fun x _ => (acceptance_listener _).ge.trans' (by norm_num), fun x hx => (hx trivial).elim⟩, ?_⟩
  rintro ⟨simulator, ε, samplable, negligible, close⟩
  let said (v : listener.View) : Prop := v.2.map Prod.snd = [fun _ => 1]
  have real (x) : (listener.view fun _ _ => .pure fun _ => if x ∈ L then 1 else 0).pr said = if x ∈ L then 1 else 0 := by
    split_ifs with mem
    · exact (unif _).pr_eq_one fun _ => rfl
    · exact (unif _).pr_eq_zero fun _ e => zero_ne_one (congrFun (List.cons.inj e).1 ⟨0, one_pos⟩)
  obtain ⟨n₀, small⟩ := eventually_atTop.1 ((negligible 0).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)))
  have near (x : List Bool) (long : n₀ ≤ codeLength x) : |(simulator x).pr said - if x ∈ L then 1 else 0| ≤ 1 / 3 :=
    real x ▸ (close_statDist _ _ said).trans ((close x trivial).trans (by simpa using (small _ long).le))
  refine hard (entropyDifference_complete.2 ((PEntropy.pr (E := fun _ => said) (samplable_iff.1 samplable)
    (by dsimp only [said, listener]; ptime)).reducesTo_of_long (low := 1 / 3) (high := 2 / 3) (by norm_num) n₀
      (fun x (mem : x ∈ L) long => ?_) fun x (mem : x ∉ L) long => ?_))
  · have := near x long
    rw [ite_eq_left mem] at this
    linarith [(abs_le.1 this).1]
  · have := near x long
    rw [ite_eq_right mem] at this
    linarith [(abs_le.1 this).2]

end Cryptography.Sanity.PrimitiveZeroKnowledge
