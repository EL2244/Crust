import EkexMemory.Statements.Dialogues
import EkexMemory.Run.Numbers
import EKEX.Stories

/-! # The codes of a real batch hold the values of the dialogues -/

namespace EkexMemory
open Matrix EKEX EKEX.Run Schedule

/-- A commitment that is not blank has the value that the story gives. -/
theorem Parameters.commitment_opens {P : Parameters} (s : Fin P.runs → Story P.last) {r : ℕ} (le : r ≤ P.last) {state}
    (mem : state ∈ (P.schedule.rounds P.degree (fun i => (s i).alice.script) (fun i => (s i).bob.script) r).support) (i)
    (filled : ¬(r = 0 ∧ (s i).alice.script.relays 0)) :
    ∃ C w, (state i).offer.2 = commit C (opening (withForms ((s i).held r)) w) := by
  have alternates (i) (t) (lt : t < P.last) : (s i).alice.script.relays (t + 1) → ¬(s i).alice.script.relays t := by
    simp only [Story.relays_iff]; exact (Relays.alternates · lt)
  erw [P.schedule.rounds_eq P.degree (fun i => P.realScripts (s i)) r
    fun i t lt h => eq_false_of_ne_true (alternates i t (lt.trans_le le) h)] at mem
  obtain ⟨stage, hs, rfl⟩ := Law.mem_support_map.1 mem
  obtain ⟨w, opens⟩ := assemble_opens (fun i => P.realScripts (s i)) i r (by
    cases r
    exacts [fun h _ => filled ⟨rfl, h⟩, alternates i _ le]) stage hs
  exact ⟨_, w, congrArg (commit _) (P.valueIn_real _ _ ▸ opens)⟩

theorem block_forms (j : Bool) (x : Values) : forms 4 *ᵥ block j (withForms x) = block j x := by
  have symm : (forms 4)ᵀ = forms 4 := by decide +kernel
  funext i
  have := block_dot_forms j x (Pi.single i 1)
  rwa [dotProduct_mulVec, ← mulVec_transpose, symm, dotProduct_single_one, dotProduct_single_one] at this

theorem commitmentsHoldValues : CommitmentsHoldValues := by
  intro alice bob decoded M rounds x y Holds
  let s (i) : Story eKEX402.last :=
    ⟨(alice i).bit, fun k => (bob i k).1, ((alice i).inRound, (alice i).shift, (alice i).own), fun k => (bob i k).2⟩
  have pos : 0 < eKEX402.last := eKEX402_valid.rounds
  have numbers (i k t) (le : t ≤ (form M k).T) (known : ¬(t = (form M k).T ∧ t.bodd ≠ ((alice i).bit ^^ (form M k).j))) :
      x i k t = (((s i).trace 0).numbers k).1 t := by
    rw [← (s i).numbers_eq pos decoded 0 k]
    exact ((ite_eq_left le).trans (ite_eq_right known)).symm
  have held (i) {r} (lt : r < M) (filled : ¬(r = 0 ∧ (alice i).script.relays 0)) : Holds (withForms ((s i).held r)) r (x i) := by
    intro k early
    have time := form_time eKEX402.last k
    have blank : ¬(r = 0 ∧ Relays eKEX402.last (s i).a r) := fun h => filled ⟨h.1, ((s i).relays_iff 0).2 (h.1 ▸ h.2)⟩
    rw [forms_withForms, numbers i k _ (Nat.sub_le ..) fun h => blank ?_]
    · simp only [Trace.numbers, Story.trace, ite_eq_left (Nat.sub_le ..), ite_eq_right (Nat.sub_ne_zero_of_lt early), Nat.sub_sub_self early.le,
        val_ofNat_of_le (Nat.le_of_lt_succ lt), Story.shown, ite_eq_right blank, M]
    · obtain rfl : r = 0 := by omega
      have := h.2
      obtain ⟨-, e⟩ | ⟨-, e⟩ := form_cases eKEX402.last k <;> simp only [M, e] at this <;> simpa [Relays, s] using this
  have answered (i) {r} (lt : r < M) (filled : ¬(r = 0 ∧ (alice i).script.relays 0)) :
      Holds (withForms ((s i).change r ((s i).held r))) r (y i) := fun k early => by
    have := held i lt filled k early
    rw [forms_withForms] at this ⊢
    exact (ite_eq_right (Nat.sub_ne_zero_of_lt early)).trans (congrArg _ this)
  refine ⟨fun r lt state mem i filled => ?_, fun state mem i answer ha => ?_⟩
  · obtain ⟨C, w, same⟩ := Parameters.commitment_opens s (Nat.le_of_lt_succ lt) mem i filled
    refine ⟨⟨_, w, by rw [same]; rfl, held i lt filled⟩, fun _ m hm => ?_⟩
    obtain ⟨z, inside, value, signs⟩ := EKEX.Parameters.answers_hold eKEX402.schedule (s i).bob.script r _ _ w (by rw [same]; rfl) m hm
    exact ⟨z, inside, by rw [funext value, (s i).turn_withForms]; exact answered i lt filled, signs⟩
  · obtain ⟨C, w, same⟩ := Parameters.commitment_opens s le_rfl mem i fun h => pos.ne' h.1
    rw [same] at ha
    erw [lastAnswer_commit (s i)] at ha
    obtain ⟨A, -, rfl⟩ := Law.mem_support_map.1 ha
    refine ⟨⟨_, A.2, rfl, answered i (Nat.lt_succ_self _) fun h => pos.ne' h.1⟩, fun c hc j => ?_⟩
    erw [aliceCosets_commit (s i)] at hc
    obtain ⟨w, -, hc⟩ := Law.mem_support_bind.1 hc
    obtain ⟨X, -, rfl⟩ := Law.mem_support_map.1 hc
    refine ⟨_, _, w j, rfl, (block_forms ..).trans (funext fun k => ?_)⟩
    have offset : (form M (if j then k.natAdd 4 else k.castAdd 4)).j = j := by cases j <;> fin_cases k <;> rfl
    have time := form_time eKEX402.last (if j then k.natAdd 4 else k.castAdd 4)
    rw [block, block, numbers i _ 0 (Nat.zero_le _) fun h => by simp only [M] at h; omega]
    simp only [Trace.numbers, Story.trace, Story.closing, Nat.zero_le, ite_true]
    exact (congrArg ((s i).inCoset · _) offset).symm

end EkexMemory
