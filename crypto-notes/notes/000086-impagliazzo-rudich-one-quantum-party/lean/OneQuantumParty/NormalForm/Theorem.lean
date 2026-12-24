import OneQuantumParty.NormalForm.Construction
import OneQuantumParty.Attack.Theorem

/-!
# Every protocol with a classical party is broken

If the party with classical queries is Bob, we put the protocol in normal form and apply Theorem 1.1. If it is Alice, we
first exchange the two names. This is where it matters that Theorem 1.1 finds the key of either party.
-/

noncomputable section
namespace OneQuantumParty
open NormalForm
variable {X Y X' Y' M K : Type}

theorem Broken.swap [Finite X] [Finite Y] [Nonempty Y] {prob : (X → Y) → Event M K → ℝ} {T δ : ℝ}
    (h : Broken (fun H E => prob H fun t a b => E t b a) T δ) : Broken prob T δ := by
  intro party
  obtain ⟨eve, few, wins⟩ := h party.other
  have agree : (agreement fun H E => prob H fun t a b => E t b a) = agreement prob := by simp only [agreement, eq_comm]
  refine ⟨eve, few, ?_⟩
  rw [← agree]
  cases party <;> exact wins

variable [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y'] [AddCommGroup Y'] [Fintype M] [Fintype K]

/-- **Remark 7.2.** -/
theorem QuantumProtocol.exists_normalForm (P : QuantumProtocol X' Y' M K) (classical : P.bob.queriesClassically) :
    ∃ P' : Protocol X' Y' M K, P'.steps.AtMost P.queries ∧ P'.prob = P.prob := by
  classical
  -- There are points, messages and keys, since Bob has a state and his computations have results.
  let σ : State _ := ⟨P.bob.start, P.bob.start_isDensity⟩
  obtain ⟨⟨x, -⟩, -⟩ := σ.2.nonempty
  obtain ⟨m, -⟩ := (measure (isInstrument_run Shared.Quantum.isChannel_id (P.bob.message [])) σ).nonempty
  obtain ⟨k, -⟩ := (measure (isInstrument_run Shared.Quantum.isChannel_id (P.bob.key [])) σ).nonempty
  have : Nonempty X' := ⟨x⟩
  have : Inhabited M := ⟨m⟩
  have : Inhabited K := ⟨k⟩
  refine ⟨{ AliceWork := Option (M ⊕ K) × Memory X' Y' P.alice.Work
            BobMemory := Notes X' Y' P.bob.Work (M ⊕ K)
            aliceStart := store none P.alice.start
            aliceStart_isDensity := (isChannel_store none).isDensity P.alice.start_isDensity
            bobStart := (.inl x, σ)
            steps := steps P P.messages [] }, atMost_steps P _ _, ?_⟩
  funext H E
  exact prob_steps P classical H E P.messages [] P.alice.start (.inl x, σ)

/-- An attack on protocols with a classical Bob breaks two quantum machines of which one queries classically. -/
theorem QuantumProtocol.broken_of_normalForm (P : QuantumProtocol X' Y' M K) (o : Access X Y X' Y') {n : ℕ} {T δ : ℝ}
    (few : P.queries ≤ n) (classical : P.HasClassicalParty)
    (attack : ∀ P' : Protocol X' Y' M K, P'.steps.AtMost n → Broken (fun H => P'.prob (o.oracle H)) T δ) :
    Broken (fun H => P.prob (o.oracle H)) T δ := by
  rcases classical with alice | bob
  · obtain ⟨P', few', same⟩ := P.swap.exists_normalForm alice
    refine Broken.swap ?_
    simpa only [← P.prob_swap, ← same] using attack P' (atMost_mono few' (P.queries_swap ▸ few))
  · obtain ⟨P', few', same⟩ := P.exists_normalForm bob
    exact same ▸ attack P' (atMost_mono few' few)

/-- **Theorem 1.1** for two quantum machines, and for any oracle that is derived from the random table. -/
theorem QuantumProtocol.broken_of_queries_le (P : QuantumProtocol X' Y' M K) (o : Access X Y X' Y') {n : ℕ} {δ : ℝ}
    (hY : 2 ≤ Fintype.card Y) (hn : 1 ≤ n) (few : P.queries ≤ n) (classical : P.HasClassicalParty) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) : Broken (fun H => P.prob (o.oracle H)) (attackConstant * queryBound n (Fintype.card Y) δ) δ :=
  P.broken_of_normalForm o few classical fun P' few' => P'.broken o hY hn few' hδ hδ1

/-- The same without the condition on timing. -/
theorem QuantumProtocol.broken (P : QuantumProtocol X' Y' M K) (o : Access X Y X' Y') {n : ℕ} {δ : ℝ}
    (hY : 2 ≤ Fintype.card Y) (hn : 1 ≤ n) (few : P.AtMost n) (classical : P.HasClassicalParty) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) : Broken (fun H => P.prob (o.oracle H))
      (attackConstant * queryBound ((P.messages + 2) * n) (Fintype.card Y) δ) δ :=
  P.broken_of_queries_le o hY (Nat.mul_pos (Nat.succ_pos _) hn) (P.queries_le few) classical hδ hδ1

end OneQuantumParty
