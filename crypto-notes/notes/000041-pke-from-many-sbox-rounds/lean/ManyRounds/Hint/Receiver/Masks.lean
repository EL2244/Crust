import ManyRounds.Hint.Receiver.Decryption

/-! # Recomputing the masks of a positive question

The companions of a masking plaintext reveal its outputs in round j + 1, except in the target. If the answer is yes, a
reference reveals that one too. If the plaintext is also covered, the receiver can finish its encryption. -/

noncomputable section
namespace ManyRounds.Receiver
open Pke Finset Function Classical Lists Observer Observer.Decides

variable {D u R : ℕ} {C : Design D u} {L : Lists C R} (large : Large R D u) (P : ∀ j : Fin R, L.Placement j) (j : Fin R)
include large

theorem decides_last_rounds (z y : State D C.K) :
    (party P (view P R R)).Decides (110 + 50 * R) fun ω => Leads L ω.key (R - (j + 1)) (j + 1) z y :=
  (decides_leads P large (by omega) z y).mono

theorem decides_outputs (m : L.Mask j) (z : State D C.K) : (party P (view P R R)).Decides (150 + 50 * R) fun ω =>
    m.1.Positive ω.key ∧ outputs ω.key (j + 1) ((P j).mask ω.key (ω.pools j) m) = z := by
  have reveals := decides_reveals P (decides_last_rounds large P j)
  have companions := all fun β : {β // β ≠ m.1.test.target} => reveals (.companion m β.1) β.1 (z β.1)
  have reference := any fun a : L.references m.1.test.list =>
    ((hasAnswers_view large P j.2).same_line (asks_spare large m.1.test 0 (references_asked a.2)) m.1.asks).and
      (reveals (.reference ((P j).position m) a.1 a.2) m.1.test.target (z m.1.test.target))
  refine (companions.and reference).of_iff fun ω good => ?_
  have served := good.served j
  constructor
  · rintro ⟨others, a, same, target⟩
    refine ⟨⟨a.1, a.2, same⟩, funext fun β => ?_⟩
    by_cases h : β = m.1.test.target
    · rw [h]
      exact (reveals_iff good (reference_entry served large m a.2 same)).1 target
    · exact (reveals_iff good (companion_entry served large m h)).1 (others ⟨β, h⟩)
  · rintro ⟨⟨a, listed, same⟩, rfl⟩
    exact ⟨fun β => (reveals_iff good (companion_entry served large m β.2)).2 rfl, ⟨a, listed⟩, same,
      (reveals_iff good (reference_entry served large m listed same)).2 rfl⟩

/-- Some mask of each group is covered, and its difference from the first is on record. -/
theorem decides_first_mask (e : L.Question j) (k : Fin (seedLength R D u)) (g : Fin (3 * seedLength R D u)) :
    (party P (view P R R)).Decides (180 + 50 * R) fun ω => e.Positive ω.key ∧ maskBit P ω j (e, k, g, 0) = 1 := by
  refine (any fun i => any fun z => any fun y =>
    ((decides_outputs large P j (e, k, g, i) z).and (decides_last_rounds large P j z y)).and
      ((decides_onRecord P R R j (.hash (e, k, g, i) y)).iff
        (decides_onRecord P R R j (.difference (e, k, g, i)))).not).of_iff fun ω good => ?_
  have first (i : Fin (repeats R D u j)) :
      ¬(maskBit P ω j (e, k, g, i) = 1 ↔ OnRecord P R R ω j (.difference (e, k, g, i))) ↔
        maskBit P ω j (e, k, g, 0) = 1 := by
    rw [OnRecord, and_iff_right j.2, not_iff_eq_one, Pke.add_add_cancel_left]
  constructor
  · rintro ⟨i, z, y, ⟨⟨positive, output⟩, leads⟩, bit⟩
    obtain rfl := (leads.outputs_iff (by omega)).1 output
    exact ⟨positive, (first i).1 bit⟩
  · rintro ⟨positive, bit⟩
    obtain ⟨i, covered⟩ := (good.served j).group e k g
    exact ⟨i, _, _, ⟨⟨positive, rfl⟩, leads_of_covered covered (Nat.lt_succ_self _) (by omega)⟩, (first i).2 bit⟩

/-- The receiver computes the answers, and the seeds of those that are yes. -/
theorem receiver_reads :
    (party P (view P R R)).Writes (200 + 50 * R) fun ω => ((dialogue P).answer j ω, (dialogue P).yesSeeds j ω 0) := by
  refine ((Writes.table fun e => ((hasAnswers_view large P j.2).answer e).writes).pair
    (Writes.table fun e => Writes.table fun k => parity (decides_first_mask large P j e k))).of_eq
    fun ω _ => Prod.ext rfl (funext fun e => funext fun k => ?_)
  by_cases positive : e.Positive ω.key
  · have answer : (dialogue P).answer j ω e = 1 := bitOf_eq_one.2 positive
    have seed : (dialogue P).yesSeeds j ω 0 e = (dialogue P).seed j ω e := ite_eq_left answer
    simp only [positive, true_and, bitOf_bit_eq_one]
    exact (congrFun seed k).symm
  · simp [Dialogue.yesSeeds, dialogue, positive, bitOf]

end ManyRounds.Receiver
