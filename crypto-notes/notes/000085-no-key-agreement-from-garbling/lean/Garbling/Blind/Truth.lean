import Garbling.Blind.Tracking
import Garbling.Blind.Touching

/-!
# What follows from tracking, and why publishing preserves it

As long as a configuration tracks the real execution, every valid evaluation has an owner (Lemma A.16(b)), and the
continuation contains the queries of the remaining real rounds (Lemma A.17(b)).

Publishing true answers preserves this. So does publishing false ones, if they concern nothing that the parties have
used or will use, and that is why decoys can go unnoticed.
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical

variable {σ : Setting} {B : Board σ} {v : Party → View σ} {H H' : Table} {ω : Reality σ} {p : Party} {q : Query}
  {e : GarbledPair} {z : LabeledCircuit} {prog : Finset GarbledPair}

@[simp] theorem Reality.truth_garble : ω.truth prog (.garble z) = ω.H (.garble z) := rfl

theorem Reality.truth_of_isPlain (h : q.IsPlain) : ω.truth prog q = ω.H q := by cases q <;> simp_all [Reality.truth]

@[simp] theorem Reality.validFor_truth : e.ValidFor (ω.truth prog) z ↔ e.ValidFor ω.H z := Iff.rfl

theorem mem_lists : q ∈ (lists v) ↔ ∃ p, q ∈ (v p).list :=
  Finmap.mem_union.trans ⟨fun h => h.elim (⟨_, ·⟩) (⟨_, ·⟩), fun ⟨p, h⟩ => by cases p <;> simp [h]⟩

theorem of_lookup_lists {r : Answer} (h : (lists v).lookup q = some r) : ∃ p, (v p).list.lookup q = some r :=
  (Finmap.mem_lookup_union'.1 h).elim (⟨_, ·⟩) (⟨_, ·.2⟩)

/-! ## Publications that a run does not notice -/

/-- The queries that a run touches, and the garblings of the circuits that it runs. -/
def World.needs {α : Type} (W : World) (F : Format) (A : QueryAlg Query Answer α) : Finset Query :=
  W.touched F A ∪ (W.touched F A).image fun
    | .eval e => (W.select e).elim (.eval e) .garble
    | q => q

theorem World.garble_mem_needs {α : Type} {W : World} {F : Format} {A : QueryAlg Query Answer α}
    (mem : .eval e ∈ W.touched F A) (sel : W.select e = some z) : .garble z ∈ W.needs F A :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, mem, by simp [sel]⟩)

theorem Board.Proper.card_needs_le (h : B.Proper) (T : Table) (v : Party → View σ) :
    ((B.world T).needs σ.F (B.rest v)).card ≤ 2 * σ.n :=
  (Finset.card_union_le _ _).trans
    ((Nat.add_le_add (h.card_touched_le T v) (Finset.card_image_le.trans (h.card_touched_le T v))).trans (by omega))

/-- The entry `(q, r)` is not in `K`, and is not a circuit that would change how an evaluation of `K` is answered. -/
def Board.Misses (B : Board σ) (K : Finset Query) (q : Query) (r : Answer) : Prop :=
  q ∉ K ∧ ∀ z e, q = .garble z → .eval e ∈ K → e ∉ B.prog → ¬B.Public (.eval e) → ¬e.Matches z r

/-- No evaluation is valid for two unpublished circuits. -/
def Board.Untied (B : Board σ) (T : Table) : Prop :=
  ∀ (e : GarbledPair) z z', .garble z ∉ B.pub → .garble z' ∉ B.pub → e.ValidFor T z → e.ValidFor T z' → z = z'

/-- A publication does not disturb a run, if there is no tie to break and its false answers miss what the run needs. -/
theorem Board.Proper.agreesAt_of_misses (h : B.Proper) {α : Type} {A : QueryAlg Query Answer α} {T : Table}
    {new : Entries}
    (misses : ∀ q r, new.lookup q = some r → q ∉ B.pub → r ≠ T q → B.Misses ((B.world T).needs σ.F A) q r)
    (unique : B.Untied T) :
    ∀ q ∈ (B.world T).touched σ.F A, (B.world T).AgreesAt ((B.publish new).world T) q := by
  have changed q (secret : q ∉ B.pub) (ne : new.overlay T q ≠ T q) := misses q _
    (Entries.lookup_eq_overlay (by_contra fun out => ne (Entries.overlay_of_notMem out)) T) secret ne
  refine fun q mem => h.agreesAt_publish
    (fun secret => by_contra fun ne => (changed q secret ne).1 (Finset.mem_union_left _ mem)) ?_
  rintro e rfl prog hidden z secret
  refine ⟨?_, fun _ valid z' secret' valid' => unique e z' z secret' secret valid' valid⟩
  by_cases same : new.overlay T (.garble z) = T (.garble z)
  · simp only [GarbledPair.ValidFor, same]
  obtain ⟨out, no⟩ := changed _ secret same
  refine iff_of_false (no z e rfl (Finset.mem_union_left _ mem) prog hidden)
    fun valid => out (World.garble_mem_needs mem ?_)
  have none := (h.not_public prog).1 hidden
  rw [world_select, ite_eq_right prog, none, Option.none_or]
  exact first_eq_some ((h.validFor_iff none).2 ⟨secret, valid⟩) fun z' other =>
    let ⟨secret', valid'⟩ := (h.validFor_iff none).1 other; unique e z' z secret' secret valid' valid

/-! ## Consequences of tracking -/

namespace Tracks

/-- A party's answer is true, unless it draws a query that the other has listed (Lemma A.16(a)). -/
theorem list_overlay (h : Tracks B v H ω) (secret : ¬B.Public q) (own : q ∈ (v p.other).list → q ∈ (v p).list) :
    (v p).list.overlay H q = ω.truth B.prog q := by
  by_cases mem : q ∈ (v p).list
  · exact (h.listed p q _ (Entries.lookup_eq_overlay mem H)).1.symm
  · rw [Entries.overlay_of_notMem mem]
    exact h.fresh q secret fun p' => by rcases p.eq_or_other p' with rfl | rfl <;> tauto

/-- The answers of the continuation are true. -/
theorem lists_overlay (h : Tracks B v H ω) (secret : ¬B.Public q) : (lists v).overlay H q = ω.truth B.prog q := by
  by_cases mem : q ∈ (lists v)
  · obtain ⟨p, hp⟩ := of_lookup_lists (Entries.lookup_eq_overlay mem H)
    exact (h.listed p q _ hp).1.symm
  · rw [Entries.overlay_of_notMem mem]
    exact h.fresh q secret fun p listed => mem (mem_lists.2 ⟨p, listed⟩)

theorem valid_of_listed (h : Tracks B v H ω) {r : Answer} (listed : (v p).list.lookup (.garble z) = some r)
    (m : e.Matches z r) : e.ValidFor ω.H z := by
  rwa [← (h.listed p _ r listed).1] at m

theorem valid_of_owns (h : Tracks B v H ω) (owns : B.Owns (v p) z e) : e.ValidFor ω.H z :=
  let ⟨_, _, listed, m⟩ := owns; h.valid_of_listed listed m

/-- An evaluation that a party owns is valid for no other circuit. -/
theorem eq_of_owns (h : Tracks B v H ω) (proper : B.Proper) (owns : B.Owns (v p) z e) {z' : LabeledCircuit}
    (valid : e.ValidFor ω.H z') : z' = z :=
  h.collisionFree.unique (proper.large_of_valid owns.1 (h.valid_of_owns owns)) valid (h.valid_of_owns owns)

/-- **Lemma A.16(b).** Unless it has been guessed, a valid evaluation that is neither programmed nor public belongs to
one of the parties. -/
theorem exists_owner (h : Tracks B v H ω) (proper : B.Proper) (prog : e ∉ B.prog) (secret : ¬B.Public (.eval e))
    (unguessed : ¬σ.IsGuess H e) (valid : e.ValidFor ω.H z) : ∃ p, B.Owns (v p) z e := by
  -- The true garbling of `z` has been drawn. It is not published, so it is in a private list.
  have guess (large : z.shape.Large σ.x) (same : H (.garble z) = ω.H (.garble z)) : False :=
    unguessed ⟨GarbledPair.Matches.shape_eq valid ▸ large, z, by rwa [GarbledPair.ValidFor, same]⟩
  have unpublished : .garble z ∉ B.pub := fun mem => by
    obtain ⟨r, hr⟩ := Finmap.mem_iff.1 mem
    rcases h.published z r hr with rfl | ⟨large, same⟩
    · exact proper.circuit_none e z _ ((proper.not_public prog).1 secret) hr valid
    · exact guess large same
  by_contra nobody
  refine guess (proper.large unpublished) (h.fresh _ (by simpa [Board.Public]) fun p mem => ?_)
  obtain ⟨r, hr⟩ := Finmap.mem_iff.1 mem
  exact nobody ⟨p, unpublished, r, hr, (h.listed p _ r hr).1 ▸ valid⟩

theorem compatible (h : Tracks B v H ω) (allowed : ∀ p, B.Allows (v p)) : B.Compatible v where
  alive := h.alive
  agree p p' q r r' _ hr hr' := (h.listed p q r hr).1.symm.trans (h.listed p' q r' hr').1
  unique p _ z _ _ _ _ hr hr' m m' :=
    h.collisionFree.unique (m.shape_eq ▸ (allowed p).large z (Finmap.mem_of_lookup_eq_some hr))
      (h.valid_of_listed hr m) (h.valid_of_listed hr' m')

theorem asked_eq (h : Tracks B v H ω) :
    (B.rest v).asked ((B.world (ω.truth B.prog)).answer σ.F) = (B.rest v).asked (oracle σ.F ω.H) :=
  QueryAlg.asked_congr h.agrees

/-- **Lemma A.17(b).** The continuation contains the queries that the parties really make in the remaining rounds. -/
theorem mem_future (h : Tracks B v H ω) (proper : B.Proper) (allowed : ∀ p, B.Allows (v p))
    (asked : q ∈ (B.rest v).asked (oracle σ.F ω.H)) : q ∈ B.future v H := by
  rw [Board.future, ite_eq_left (h.compatible allowed), World.touched_congr (W := B.world (ω.truth B.prog))]
  · exact World.touched_of_asked (h.asked_eq ▸ asked)
  · refine fun q _ => proper.agreesAt h.lists_overlay fun e _ _ _ z secret => ?_
    rw [GarbledPair.ValidFor, h.lists_overlay (by simpa [Board.Public])]; rfl

/-! ## Changes that preserve tracking -/

/-- Entries whose true values have been recorded may be drawn again. This is how the table stays fresh from step to
step. -/
theorem refresh (h : Tracks B v H ω) {D : Finset Query} (same : ∀ q ∉ D, H' q = H q)
    (recorded : ∀ q ∈ D, (B.Public q ∨ ∃ p, q ∈ (v p).list) ∧ B.pub.overlay (ω.truth B.prog) q = ω.truth B.prog q) :
    Tracks B v H' ω :=
  { h with
    fresh := fun q secret unlisted => (same q fun mem => by simpa [secret, unlisted] using (recorded q mem).1).trans
      (h.fresh q secret unlisted)
    published := fun z r hr => by
      by_cases mem : .garble z ∈ D
      · exact .inl ((recorded _ mem).2.symm.trans (Entries.overlay_of_lookup hr))
      · rw [same _ mem]; exact h.published z r hr }

/-- **Decoys go unnoticed.** Answers may be published if they are true, or if they miss the parties' lists, the set `K`
and the remaining rounds. -/
theorem publish (h : Tracks B v H ω) (proper : B.Proper) {new : Entries}
    (decoy : ∀ q r, new.lookup q = some r → q ∉ B.pub → r ≠ ω.truth B.prog q →
      (∀ p, q ∉ (v p).list) ∧ q ∉ ω.K ∧ B.Misses ((B.world (ω.truth B.prog)).needs σ.F (B.rest v)) q r) :
    Tracks (B.publish new) v H ω := by
  have kept q (safe : (∃ p, q ∈ (v p).list) ∨ q ∈ ω.K) :
      (B.pub ∪ new).overlay (ω.truth B.prog) q = B.pub.overlay (ω.truth B.prog) q := by
    rw [Entries.overlay_union]
    refine Entries.overlay_congr fun secret => by_contra fun ne => ?_
    have := decoy q _ (Entries.lookup_eq_overlay (by_contra fun out => ne (Entries.overlay_of_notMem out)) _) secret ne
    exact safe.elim (fun ⟨p, mem⟩ => this.1 p mem) this.2.1
  have world := proper.agreesAt_of_misses (fun q r hr secret ne => (decoy q r hr secret ne).2.2)
    fun e z z' secret _ valid valid' => h.collisionFree.unique (proper.large_of_valid secret valid) valid valid'
  refine {
    alive := h.alive, outcome := h.outcome, collisionFree := h.collisionFree
    fresh := fun q secret => h.fresh q (secret <| ·.publish new)
    reserves := fun p q mem held => h.reserves p q mem held.of_publish
    foreseen := fun q asked mem secret => h.foreseen q asked mem (secret <| ·.publish new)
    agrees := fun q asked => ?agrees, listed := fun p q r hr => ?listed, published := fun z r hr => ?published
    harmless := fun q mem plain => ?harmless }
  case agrees => exact (World.asked_congr world q (h.asked_eq ▸ asked)).trans (h.agrees q asked)
  case listed =>
    exact ⟨(h.listed p q r hr).1, (kept q (.inl ⟨p, Finmap.mem_of_lookup_eq_some hr⟩)).trans (h.listed p q r hr).2⟩
  case published =>
    rcases Finmap.mem_lookup_union'.1 hr with old | ⟨secret, hr⟩
    · exact h.published z r old
    · exact or_iff_not_imp_left.2 fun ne =>
        ⟨proper.large secret, h.fresh _ (by simpa [Board.Public]) (decoy _ r hr secret (Ne.symm ne)).1⟩
  case harmless =>
    have plain' (P : Entries) : P.overlay (ω.truth B.prog) q = P.overlay ω.H q :=
      Entries.overlay_congr fun _ => Reality.truth_of_isPlain plain
    rw [Board.publish_pub, ← plain', kept q (.inr mem), plain', h.harmless q mem plain]

/-- True answers may be published, and their entries drawn again. -/
theorem publish_true (h : Tracks B v H ω) (proper : B.Proper) {T : Table} {D : Finset Query}
    (real : ∀ q ∈ D, q ∉ B.pub ∧ T q = ω.truth B.prog q) (same : ∀ q ∉ D, H' q = H q) :
    Tracks (B.publish (.of T D)) v H' ω := by
  refine (h.publish proper fun q r hr _ ne => ?_).refresh same fun q mem =>
    ⟨.inl (Board.public_publish_of_mem (Entries.mem_of.2 mem)), ?_⟩
  · obtain ⟨mem, rfl⟩ := Entries.lookup_of_eq_some.1 hr
    exact absurd (real q mem).2 ne
  · simp [Entries.overlay_union, Entries.overlay_of_notMem (real q mem).1, Entries.overlay_of, mem, (real q mem).2]

end Tracks

end Garbling.Blind
