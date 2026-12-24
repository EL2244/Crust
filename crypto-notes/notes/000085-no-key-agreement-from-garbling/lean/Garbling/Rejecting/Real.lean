import Garbling.Rejecting.Guess

/-!
# The imagined parties answer as the oracle does (Lemma 6.4)

And so Eve can obtain the result of an examination from `Eval` and `Reveal`, without any help from the parties.
-/

noncomputable section
namespace Garbling.Rejecting
open Cryptography Classical

variable {σ : Setting}

/-- All is well so far: there is no collision, the published answers are the oracle's, and the list `K'` of the party
that is not acting is true. -/
structure Truthful (σ : Setting) (pub : Pub) (H : Table) (K' : Known) : Prop where
  rejects : ∀ e, H (.eval e) = .error
  free : CollisionFree σ.n H
  plain : pub.TrueOf H
  evals : ∀ e r, pub (.eval e) = some r → oracle σ.F H (.eval e) = r
  small : ∀ z : LabeledCircuit, ¬z.shape.Large σ.n → pub (.garble z) = some (H (.garble z))
  other : Agrees H K'

variable {pub : Pub} {H : Table} {K K' : Known} {D : Finset Query} {e : GarbledPair}

/-- Unless `e` is a guess or is held by the other party, the acting party knows every circuit for which it is valid. -/
theorem Truthful.valid_iff (h : Truthful σ pub H K') (agrees : Agrees H K)
    (lists : ∀ q ∈ D, (q, H q) ∈ K ∨ (q, H q) ∈ K') (unpublished : pub (.eval e) = none)
    (free : ¬pub.HoldsEval K' e) (honest : ¬Guessed σ.n H D e) (z : LabeledCircuit) :
    pub.Public e z ∨ pub.Private K e z ↔ e.ValidFor H z := by
  have valid_of_public {z} : pub.Public e z → e.ValidFor H z := fun ⟨r, listed, matched⟩ => by
    rwa [GarbledPair.ValidFor, h.plain _ r (by simp) listed]
  refine ⟨fun known => known.elim valid_of_public fun ⟨_, r, mem, matched⟩ => ?_, fun valid => ?_⟩
  · rwa [GarbledPair.ValidFor, show H (.garble z) = r from agrees _ mem]
  cases listed : pub (.garble z) with
  | some r => exact .inl ⟨r, listed, h.plain _ r (by simp) listed ▸ valid⟩
  | none =>
    have large : e.shape.Large σ.n := by
      by_contra small
      rw [h.small z (GarbledPair.Matches.shape_eq valid ▸ small)] at listed; cases listed
    rcases lists (.garble z) (by_contra fun new => honest ⟨large, z, new, valid⟩) with mine | theirs
    · exact .inr ⟨listed, _, mine, valid⟩
    · refine .inl (by_contra fun hidden => free ⟨unpublished, fun z' public' => ?_, z, listed, _, theirs, valid⟩)
      exact hidden (h.free.unique large (valid_of_public public') valid ▸ public')

/-- **Lemma 6.4.** A party that guesses no garbled circuit, and asks nothing that the other holds, computes what it
would have computed with the real oracle. -/
theorem Truthful.run_carryOut {α : Type} (h : Truthful σ pub H K') {A : QueryAlg Query Answer α} (agrees : Agrees H K)
    (lists : ∀ q ∈ D, (q, H q) ∈ K ∨ (q, H q) ∈ K') (free : ∀ q ∈ (pub.carryOut σ.F A K).asked H, ¬pub.Holds K' q)
    (honest : ¬Guesses σ.n H D (pub.carryOut σ.F A K)) : (pub.carryOut σ.F A K).run H = A.run (oracle σ.F H) := by
  fun_induction Pub.carryOut pub σ.F A K generalizing D with
  | case1 a K => rfl
  | case2 q k K ih =>
    have answer : (pub.expand K σ.F (H q) q).run (oracle σ.F H) = oracle σ.F H q := by
      cases q with
      | eval e =>
        cases listed : pub (.eval e) with
        | some r => simp [Pub.expand, listed, h.evals e r listed]
        | none =>
          have known := first_congr (h.valid_iff agrees lists listed
            (fun held => free _ List.mem_cons_self (.inr ⟨e, rfl, held⟩)) fun guess => honest (.inl ⟨e, rfl, guess⟩))
          rw [oracle_eval, Pub.expand, listed, known]
          cases first (e.ValidFor H) <;> simp [h.rejects]
      | _ => simp [Pub.expand]
    have lists' (q') (mem : q' ∈ insert q D) : (q', H q') ∈ (q, H q) :: K ∨ (q', H q') ∈ K' := by
      rcases Finset.mem_insert.1 mem with rfl | old
      exacts [.inl List.mem_cons_self, (lists q' old).imp_left (List.mem_cons_of_mem _)]
    rw [QueryAlg.run_ask, ih (H q) (agrees_cons.2 ⟨rfl, agrees⟩) lists'
      (fun q' mem => free q' (List.mem_cons_of_mem _ mem)) fun guess => honest (.inr guess), QueryAlg.run_bind, answer]
    rfl

/-- How Eve obtains the announcement: from the oracle, or from the transcript. -/
def Board.observe (B : Board σ) (tr : List σ.C.Msg) : Action → QueryAlg EveQuery Answer (News σ)
  | .learn _ q => if q.length ≤ 2 * σ.n then .ask (.ask q) fun r => .ret (.entry q r) else .ret .nothing
  | .examine _ e =>
    if (Query.eval e).length ≤ 2 * σ.n then .ask (.ask (.eval e)) fun r =>
      match first (B.pub.Answered e.shape (.word e.circuit)) with
      | none => .ret (.entry (.eval e) r)
      | some e' => .ask (.reveal e e') fun revealed => .ret <|
        match revealed with
        | .circuit z => .entry (.garble z) (.word e.circuit)
        | _ => .entry (.eval e) r
    else .ret .nothing
  | .turn => .ret (.message (tr.getD B.msgs.length default))
  | .stop => .ret .nothing

theorem Board.observe_cost (B : Board σ) (tr : List σ.C.Msg) (act : Action) :
    (B.observe tr act).CostsAtMost EveQuery.length (6 * σ.n) := by
  cases act with
  | learn p q =>
    rw [observe]; split_ifs
    exacts [⟨by simp only [EveQuery.length]; omega, fun _ => trivial⟩, trivial]
  | examine p e =>
    rw [observe]; split_ifs with short
    · refine ⟨by simp only [EveQuery.length]; omega, fun r => ?_⟩
      cases earlier : first (B.pub.Answered e.shape (.word e.circuit)) with
      | none => trivial
      | some e' =>
        refine ⟨?_, fun _ => trivial⟩
        simp only [EveQuery.length, Query.length, (of_first_eq_some earlier).1] at short ⊢; omega
    · trivial
  | _ => trivial

/-- The garbler's three answers are those of `Eval` and `Reveal` (Section 3.2). -/
theorem Truthful.examine {B : Board σ} {w : View σ} {p : Party} (h : Truthful σ B.pub H K') (agrees : Agrees H w.known)
    (lists : ∀ q ∈ D, (q, H q) ∈ w.known ∨ (q, H q) ∈ K') (permitted : B.Permits (.examine p e))
    (short : (Query.eval e).length ≤ 2 * σ.n) (right : ¬B.pub.HoldsEval K' e) (real : ¬Guessed σ.n H D e)
    (free : ∀ q ∈ (B.task w (.examine p e)).asked H, ¬B.pub.Holds K' q)
    (honest : ¬Guesses σ.n H D (B.task w (.examine p e))) (tr : List σ.C.Msg) :
    (B.observe tr (.examine p e)).run (eveOracle σ.F H) = B.reply (.examine p e) w H := by
  have own (z) : B.pub.Private w.known e z ↔ e.ValidFor H z := by
    simpa [permitted.2 z] using h.valid_iff agrees lists permitted.1 right real z
  rw [Board.observe, ite_eq_left short, QueryAlg.run_ask, eveOracle, oracle_eval, Board.reply]
  rw [Board.task, first_congr own] at free honest ⊢
  cases hz : first (e.ValidFor H) with
  | none =>
    have nothing (e') : eveOracle σ.F H (.reveal e e') = .error := by
      rw [eveOracle, first_eq_none.2 fun z both => first_eq_none.1 hz z both.2.1]; rfl
    cases first (B.pub.Answered e.shape (.word e.circuit)) <;> simp [h.rejects, nothing]
  | some z =>
    have valid : e.ValidFor H z := of_first_eq_some hz
    cases earlier : first (B.pub.Answered e.shape (.word e.circuit)) with
    | none =>
      simp only [hz, ite_eq_right (not_exists.2 (first_eq_none.1 earlier)), QueryAlg.asked_map, guesses_map] at free honest ⊢
      simp [h.run_carryOut agrees lists free honest]
    | some e' =>
      have answered := of_first_eq_some earlier
      have ⟨shape, same, v, listed⟩ := answered
      have large : z.shape.Large σ.n := by
        by_contra small
        have := ((own z).2 valid).1
        rw [h.small z small] at this; cases this
      have valid' : e'.ValidFor H z := by
        have output := h.evals e' _ listed
        rw [oracle_eval] at output
        cases hz' : first (e'.ValidFor H) with
        | none => simp [hz', h.rejects] at output
        | some z' =>
          have valid' : e'.Matches z' (H (.garble z')) := of_first_eq_some (P := e'.ValidFor H) hz'
          have valid : e.Matches z (H (.garble z)) := valid
          rwa [h.free z z' large (valid.shape_eq.symm.trans (shape.symm.trans valid'.shape_eq))
            (valid.answer_eq.trans (same.symm.trans valid'.answer_eq.symm)) (by simp [valid.answer_eq, Answer.word])]
      have revealed : eveOracle σ.F H (.reveal e e') = .circuit z := by
        rw [eveOracle, first_eq_some (a := z) ⟨by rintro rfl; simp [permitted.1] at listed, valid, valid'⟩
          fun z' both => h.free.unique (GarbledPair.Matches.shape_eq valid ▸ large) both.2.1 valid]
        rfl
      simp only [QueryAlg.run_ask, revealed, ite_eq_left (Exists.intro e' answered), QueryAlg.run_ret]

/-- An evaluation that Eve records has the oracle's answer. -/
theorem Board.observe_eval {B : Board σ} {tr : List σ.C.Msg} {act : Action} {r : Answer}
    (h : (B.observe tr act).run (eveOracle σ.F H) = .entry (.eval e) r) : oracle σ.F H (.eval e) = r := by
  cases act with
  | learn p q => rw [observe] at h; split_ifs at h <;> cases h; rfl
  | examine p e' =>
    rw [observe] at h
    split_ifs at h
    · rw [QueryAlg.run_ask] at h
      split at h
      · cases h; rfl
      · rw [QueryAlg.run_ask, QueryAlg.run_ret] at h
        split at h <;> cases h; rfl
    · cases h
  | _ => cases h

end Garbling.Rejecting
