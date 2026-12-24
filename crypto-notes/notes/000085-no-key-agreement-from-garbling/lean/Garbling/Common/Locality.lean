import Garbling.Common.Conversation

/-!
# A cheap algorithm reads only the short part of the table

So it faces only finitely many oracles, and it can toss all its coins at the start.
-/

noncomputable section
namespace Garbling
open Cryptography Classical

variable {Q R α : Type} {cost : Q → ℕ} {L : ℕ} {F : Format} {H H' : Table}

/-- An answer of the oracle depends only on entries that are no longer than the query. -/
theorem oracle_local (h : ∀ q : Query, q.length ≤ L → H' q = H q) {q : Query} (short : q.length ≤ L) :
    oracle F H' q = oracle F H q := by
  induction L generalizing q with
  | zero => exact absurd (q.four_le_length.trans short) (by decide)
  | succ L ih =>
    rcases q with v | z | e
    · simpa using h _ short
    · simpa using h _ short
    have valid : first (e.ValidFor H') = first (e.ValidFor H) := first_congr fun z => by
      unfold GarbledPair.ValidFor
      exact ⟨fun m => h _ (m.length_eq ▸ short) ▸ m, fun m => (h _ (m.length_eq ▸ short)).symm ▸ m⟩
    rw [oracle_eval, oracle_eval, valid]
    cases hz : first (e.ValidFor H) with
    | none => exact h _ short
    | some z =>
      refine congrArg Answer.word (QueryAlg.run_congr fun q hq => ih (fun q hq => h q (by omega)) ?_)
      have m : e.ValidFor H z := of_first_eq_some hz
      have : 4 * z.shape.u ≤ L + 1 := m.length_eq.symm.trans_le short
      have := Format.length_le_of_asked hq
      omega

theorem eveOracle_local (h : ∀ q : Query, q.length ≤ L → H' q = H q) {q : EveQuery} (short : q.length ≤ L) :
    eveOracle F H' q = eveOracle F H q := by
  rcases q with q | ⟨e, e'⟩
  · exact oracle_local h short
  have short : (Query.eval e).length ≤ L := (Nat.le_add_right _ _).trans short
  refine congrArg (Option.elim · _ _) (first_congr fun z => ?_)
  unfold GarbledPair.ValidFor
  exact ⟨fun m => h _ (m.2.1.length_eq ▸ short) ▸ m, fun m => (h _ (m.2.1.length_eq ▸ short)).symm ▸ m⟩

/-- One sample from each of many laws can be drawn in advance, if only finitely many of the samples matter. -/
theorem exists_joint {ι : Type} (μ : ι → Law α) (s : Finset ι) : ∃ ν : Law (ι → α),
    (∀ f ∈ ν.support, ∀ i, f i ∈ (μ i).support) ∧ ∀ i ∈ s, ∀ φ : α → ℝ, (ν.ex fun f => φ (f i)) = (μ i).ex φ := by
  choose other mem using fun i => (μ i).support_nonempty
  refine ⟨(Law.pi fun i : s => μ i).map fun f i => if h : i ∈ s then f ⟨i, h⟩ else other i,
    fun f hf i => ?_, fun i hi φ => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := Law.mem_support_map.1 hf
    dsimp only
    split_ifs with hi
    exacts [Law.mem_support_pi.1 hg ⟨i, hi⟩, mem i]
  · simp only [Law.ex_map, dite_eq_left hi]
    exact Law.ex_pi_apply (fun i : s => μ i) ⟨i, hi⟩ φ

/-- If there are only finitely many oracles to face, all the coins can be tossed at the start. -/
theorem RandAlg.CostsAtMost.exists_law [Inhabited α] {A : RandAlg Q R α} (h : A.CostsAtMost cost L)
    (𝒪 : Finset (Q → R)) :
    ∃ μ : Law (QueryAlg Q R α), (∀ alg ∈ μ.support, alg.CostsAtMost cost L) ∧ ∀ O ∈ 𝒪, μ.map (·.run O) = A.run O := by
  induction A generalizing L with
  | ret a => exact ⟨.pure (.ret a), by simp, by simp⟩
  | ask q k ih =>
    choose μ cheap same using fun r => ih r (h.2 r)
    obtain ⟨ν, mem, ex⟩ := exists_joint μ (𝒪.image (· q))
    refine ⟨ν.map (.ask q), fun alg halg => ?_, fun O hO => ?_⟩
    · obtain ⟨f, hf, rfl⟩ := Law.mem_support_map.1 halg
      exact ⟨h.1, fun r => cheap r _ (mem f hf r)⟩
    · rw [RandAlg.run, ← same _ O hO]
      exact Law.ext' fun φ => ex _ (Finset.mem_image_of_mem _ hO) fun alg => φ (alg.run O)
  | @sample ι ν k ih =>
    have each (i : ι) : ∃ μ : Law (QueryAlg Q R α), i ∈ ν.support →
        (∀ alg ∈ μ.support, alg.CostsAtMost cost L) ∧ ∀ O ∈ 𝒪, μ.map (·.run O) = (k i).run O := by
      by_cases hi : i ∈ ν.support
      exacts [(ih i (h i hi)).imp fun _ h _ => h, ⟨.pure (.ret default), fun h => absurd h hi⟩]
    choose μ hμ using each
    refine ⟨ν.bind μ, fun alg mem => ?_,
      fun O hO => ν.bind_congr_support (f := fun i => (μ i).map _) fun i hi => (hμ i hi).2 O hO⟩
    obtain ⟨i, hi, mem⟩ := Law.mem_support_bind.1 mem
    exact (hμ i hi).1 alg mem

end Garbling
