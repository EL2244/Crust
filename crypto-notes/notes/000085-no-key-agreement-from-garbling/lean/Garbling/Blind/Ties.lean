import Garbling.Blind.Truth

/-!
# Ties are rare

An evaluation that is valid for two unpublished circuits is a *tie*. Publishing one of them could change which circuit
it runs, and with it the continuation. In the paper, Corollary A.18 is reduced to the real table, where (Collision)
excludes this. We prove that corollary in the ideal execution itself, and so need to know that two compatible views,
filled out with a fresh table, almost never have a tie.
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical

variable {σ : Setting} {B B' : Board σ} {v v' : Party → View σ} {H H' : Table}

namespace Board

/-- For compatible views it does not matter whose list has priority. -/
theorem Compatible.lists_overlay (h : B.Compatible v) {p q r} (plain : B.Plain q)
    (listed : (v p).list.lookup q = some r) : (lists v).overlay H q = r :=
  let ⟨p', other⟩ :=
    of_lookup_lists (Entries.lookup_eq_overlay (mem_lists.2 ⟨p, Finmap.mem_of_lookup_eq_some listed⟩) H)
  h.agree p' p q _ r plain other listed

/-- To compare two continuations, we may assume that the views of the smaller one are compatible. -/
theorem future_subset (h : B'.Compatible v' → B.Compatible v ∧
    (B'.world ((lists v').overlay H')).touched σ.F (B'.rest v') ⊆
      (B.world ((lists v).overlay H)).touched σ.F (B.rest v)) :
    B'.future v' H' ⊆ B.future v H := by
  by_cases compatible : B'.Compatible v'
  · rw [future, future, ite_eq_left compatible, ite_eq_left (h compatible).1]; exact (h compatible).2
  · rw [future, ite_eq_right compatible]; exact Finset.empty_subset _

/-- A tie needs a collision in the fresh table, or a fresh garbling that equals one of the `2 n` listed ones. -/
theorem Compatible.pr_tie_le (h : B.Compatible v) (proper : B.Proper) (allowed : ∀ p, B.Allows (v p)) :
    (σ.table.pr fun H => ¬B.Untied ((lists v).overlay H)) ≤
      σ.table.pr (¬CollisionFree σ.x ·) + 2 * σ.n * (1 / (σ.x : ℝ) ^ 18) := by
  let clash (q : Query) (H : Table) := ∃ z r, q = .garble z ∧ (lists v).lookup q = some r ∧
    z.shape.Large σ.x ∧ r ≠ .error ∧ ∃ z' : LabeledCircuit, z'.shape = z.shape ∧ H (.garble z') = r
  have rare : (σ.table.pr fun H => ∃ q ∈ (lists v).keys, clash q H) ≤ 2 * σ.n * (1 / (σ.x : ℝ) ^ 18) := by
    refine (Law.pr_exists_mem_le_card_mul _ _ (p := 1 / (σ.x : ℝ) ^ 18) fun q mem => ?_).trans ?_
    · obtain ⟨r, hr⟩ := Finmap.mem_iff.1 (Finmap.mem_keys.1 mem)
      cases q with
      | garble z =>
        refine le_trans (Law.pr_mono _ fun H ⟨_, _, eq, hr', rest⟩ => ?_) (pr_preimage_le σ.x_pos z.shape r)
        cases eq; cases hr.symm.trans hr'; exact rest
      | _ => simp [clash]
    · rw [lists, Finmap.keys_union]
      gcongr
      exact_mod_cast (Finset.card_union_le _ _).trans
        ((Nat.add_le_add (allowed .alice).card_le (allowed .bob).card_le).trans (two_mul _).ge)
  -- Without these events there is no tie between a listed and a fresh circuit, two listed ones or two fresh ones.
  refine (Law.pr_le_add _ fun H tie => ?_).trans (add_le_add le_rfl rare)
  by_contra fine
  obtain ⟨free, apart⟩ := not_or.1 fine
  have mixed (e : GarbledPair) z z' (secret : .garble z ∉ B.pub) (mem : .garble z ∈ (lists v))
      (out : .garble z' ∉ (lists v)) (m : e.Matches z ((lists v).overlay H (.garble z)))
      (m' : e.Matches z' ((lists v).overlay H (.garble z'))) : False := by
    rw [Entries.overlay_of_notMem out] at m'
    exact apart ⟨.garble z, mem, z, _, rfl, Entries.lookup_eq_overlay mem H, proper.large secret,
      by simp [m.answer_eq, Answer.word], z', m'.shape_eq.symm.trans m.shape_eq, m'.answer_eq.trans m.answer_eq.symm⟩
  refine tie fun e z z' secret secret' valid valid' => ?_
  by_cases mem : .garble z ∈ (lists v) <;> by_cases mem' : .garble z' ∈ (lists v)
  · obtain ⟨p, hp⟩ := of_lookup_lists (Entries.lookup_eq_overlay mem H)
    obtain ⟨p', hp'⟩ := of_lookup_lists (Entries.lookup_eq_overlay mem' H)
    exact h.unique p p' z z' _ _ e hp hp' valid valid'
  · exact (mixed e z z' secret mem mem' valid valid').elim
  · exact (mixed e z' z secret' mem' mem valid' valid).elim
  · refine (not_not.1 free).unique (proper.large_of_valid secret valid) ?_ ?_
    · rwa [GarbledPair.ValidFor, Entries.overlay_of_notMem mem] at valid
    · rwa [GarbledPair.ValidFor, Entries.overlay_of_notMem mem'] at valid'

end Board

end Garbling.Blind
