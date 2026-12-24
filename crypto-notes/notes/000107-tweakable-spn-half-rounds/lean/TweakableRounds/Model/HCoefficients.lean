import TweakableRounds.Definitions
import Shared.Cryptography.Ideal.Permutations
import Shared.Cryptography.Ideal.Transcripts

/-! # From transcripts to adaptive distinguishers -/

noncomputable section
namespace TweakableRounds
open Cryptography QueryAlg Finset Equiv

variable {X Tw M K : Type} {r users : ℕ}

/-- A list of queries, with the answers that `E₀` and `S₀` give, amounts to a transcript. It has at most one triple for each
cipher query, and at most one entry for each query to an S-box. -/
theorem exists_transcript (E₀ : Tweakable (Fin users × Tw) M) (S₀ : Fin r → Perm X) (queries : List (Query users Tw M r X)) :
    ∃ entries triples,
      (∀ i, #(entries i) ≤ (queries.map (Sum.elim (fun _ => 0) fun lookup => if lookup.1 = i then 1 else 0)).sum) ∧
      #triples ≤ (queries.map (Sum.elim (fun _ => 1) fun _ => 0)).sum ∧
      ∀ E S, (∀ z ∈ queries, Sum.map (access E) (access S) z = Sum.map (access E₀) (access S₀) z) ↔
        Contains S entries ∧ Connects E triples := by
  classical
  induction queries with
  | nil => exact ⟨fun _ => ∅, ∅, by simp [Contains, Connects]⟩
  | cons z queries ih =>
    obtain ⟨entries, triples, few_entries, few_triples, agree⟩ := ih
    rcases z with ⟨t, z⟩ | ⟨i, z⟩
    · refine ⟨entries, insert (t, pairOf (z, bothWays (E₀ t) z)) triples, by simpa using few_entries,
        (card_insert_le _ _).trans (by simp; omega), fun E S => ?_⟩
      simp only [List.forall_mem_cons, agree, Connects, forall_mem_insert, ← bothWays_eq_iff, Sum.map_inl, Sum.inl.injEq]
      exact and_left_comm
    · refine ⟨fun k => if i = k then insert (pairOf (z, bothWays (S₀ i) z)) (entries k) else entries k, triples, fun k => ?_,
        by simpa using few_triples, fun E S => ?_⟩
      · have := few_entries k
        have := card_insert_le (pairOf (z, bothWays (S₀ i) z)) (entries k)
        simp only [List.map_cons, List.sum_cons, Sum.elim_inr]
        split_ifs <;> omega
      · rw [List.forall_mem_cons, agree, ← and_assoc]
        refine and_congr_left fun _ => ?_
        have answer := bothWays_eq_iff (π := S i) (e := (z, bothWays (S₀ i) z))
        simp only [Sum.map_inr, Sum.inr.injEq, access, Contains, answer]
        refine ⟨fun h k => ?_, fun h => ⟨h i _ (by simp), fun k e he => h k e (by split_ifs <;> simp [he])⟩⟩
        split_ifs with e
        exacts [(forall_mem_insert ..).2 ⟨e ▸ h.1, h.2 k⟩, h.2 k]

variable [Finite X] [Finite Tw] [Finite M] {keys : Law K} {C : K → (Fin r → Perm X) → Tweakable Tw M} {q p : ℕ} {bound : ℝ}

/-- **The H-coefficient technique.** Point-wise proximity, with the user as a part of the tweak, bounds the advantage. -/
theorem secure_of_pointwiseClose (nonneg : 0 ≤ bound)
    (close : ∀ users, PointwiseClose (keys.iid (Fin users)) (fun key S (t : Fin users × Tw) => C (key t.1) S t.2) q p bound) :
    Secure keys C q p bound := by
  intro users D budget
  refine (D.h_coefficient _ _ (fun _ => False) nonneg ?_).trans_eq (by simp)
  rintro O possible _ rfl -
  obtain ⟨E₀, -, possible⟩ := Law.mem_support_bind.1 possible
  obtain ⟨S₀, -, rfl⟩ := Law.mem_support_map.1 possible
  obtain ⟨entries, triples, few_entries, few_triples, agree⟩ :=
    exists_transcript E₀ S₀ (D.asked (Sum.map (access E₀) (access S₀)))
  have ratio := close users entries triples (fun i => (few_entries i).trans ((budget.2 i).sum_le _))
    (few_triples.trans (budget.1.sum_le _))
  simp only [← agree, ← agrees_trace_iff] at ratio
  exact le_trans (mul_le_mul_of_nonneg_right (by simp) (Law.pr_nonneg _ _)) ratio

end TweakableRounds
