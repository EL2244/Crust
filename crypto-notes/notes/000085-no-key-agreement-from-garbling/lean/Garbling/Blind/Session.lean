import Garbling.Blind.Touching
import Garbling.Common.Guessing

/-!
# Sessions

A party that answers its own queries (Definition A.1) reads only the entries that it touches, so the others stay fresh.
Its session is nevertheless almost always the same as the run in the world, which sees all garblings. The two can part
only at an evaluation that is valid for a circuit that the party has not drawn, and this is the event (Guess) of Lemma
A.14.
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical

variable {α : Type} {σ : Setting} {B : Board σ} {T T' : Table} {A : QueryAlg Query Answer α} {D : Finset Query}
  {q : Query} {b : ℕ}

namespace Board

/-- The answer to one query of a session, and what it touches. -/
def attempt (B : Board σ) (T : Table) (D : Finset Query) (q : Query) : Answer × Finset Query :=
  ((B.worldKnowing (B.pub.overlay T) (· ∈ D)).answer σ.F q, (B.worldKnowing (B.pub.overlay T) (· ∈ D)).touches σ.F q)

@[simp] theorem session_ret (a : α) : B.session T (.ret a) D = (a, ∅) := rfl

theorem session_ask (k : Answer → QueryAlg Query Answer α) : B.session T (.ask q k) D =
    ((B.session T (k (B.attempt T D q).1) (D ∪ (B.attempt T D q).2)).1,
      (B.attempt T D q).2 ∪ (B.session T (k (B.attempt T D q).1) (D ∪ (B.attempt T D q).2)).2) := rfl

theorem attempt_congr (h : ∀ q' ∈ D ∪ (B.attempt T D q).2, q' ∉ B.pub → T' q' = T q') :
    B.attempt T' D q = B.attempt T D q := by
  have same := World.answer_congr (σ := σ) (q := q) (W := B.worldKnowing (B.pub.overlay T) (· ∈ D))
    (W' := B.worldKnowing (B.pub.overlay T') (· ∈ D)) fun q' mem =>
      ⟨fun e _ => by
        refine if_congr Iff.rfl rfl (congrArg _ (first_congr fun z => and_congr_right fun known => ?_))
        rw [GarbledPair.ValidFor, Entries.overlay_congr (h _ (Finset.mem_union_left _ known))]; rfl,
      fun _ => Entries.overlay_congr (h _ (Finset.mem_union_right _ mem))⟩
  simp only [attempt, World.touches, same.1, same.2]

/-- A session depends only on the unpublished entries that it knew at the start or has touched. -/
theorem session_congr (h : ∀ q ∈ D ∪ (B.session T A D).2, q ∉ B.pub → T' q = T q) :
    B.session T' A D = B.session T A D := by
  induction A generalizing D with
  | ret a => rfl
  | ask q k ih =>
    simp only [session_ask, ← Finset.union_assoc] at h ⊢
    rw [attempt_congr fun q' mem => h q' (Finset.mem_union_left _ mem), ih _ h]

/-- A session that starts from the list `P` draws what it touches, apart from what is listed or published. -/
theorem reads_session (B : Board σ) (P : Entries) (A : QueryAlg Query Answer α) :
    Reads (fun H => B.session (P.overlay H) A P.keys) fun H =>
      (B.session (P.overlay H) A P.keys).2 \ (B.pub.keys ∪ P.keys) := by
  intro H H' same
  have : B.session (P.overlay H') A P.keys = B.session (P.overlay H) A P.keys :=
    session_congr fun q mem secret => Entries.overlay_congr fun unlisted =>
      same q (by simpa [secret, unlisted] using mem)
  simp only [this, and_self]

theorem Proper.card_session_le (h : B.Proper) (cost : A.CostsAtMost Query.length b) :
    2 * (B.session T A D).2.card ≤ b := by
  induction A generalizing D b with
  | ret a => simp
  | ask q k ih =>
    have := ih (D := D ∪ (B.attempt T D q).2) _ (cost.2 (B.attempt T D q).1)
    have : 2 * (B.attempt T D q).2.card ≤ _ := (h.typed _ _).card_touches_le σ.F q
    have := cost.1
    refine (Nat.mul_le_mul_left 2 (Finset.card_union_le (B.attempt T D q).2
      (B.session T (k (B.attempt T D q).1) (D ∪ (B.attempt T D q).2)).2)).trans (by omega)

/-- One query of a session goes as it does in the world, unless it is valid for a circuit that nobody has drawn. -/
theorem Proper.pr_attempt_ne (h : B.Proper) (P : Entries) (q : Query) :
    (σ.table.pr fun H => B.attempt (P.overlay H) P.keys q ≠
      ((B.world (P.overlay H)).answer σ.F q, (B.world (P.overlay H)).touches σ.F q)) ≤ 1 / (σ.x : ℝ) ^ 18 := by
  cases q with
  | eval e =>
    refine le_trans (Law.pr_mono _ fun H differ => by_contra fun unguessed => differ ?_) (pr_valid_le σ.x_pos e)
    have : (B.worldKnowing (B.pub.overlay (P.overlay H)) (· ∈ P.keys)).select e = (B.world (P.overlay H)).select e := by
      refine (if_congr Iff.rfl rfl ?_).trans (B.world_select _ e).symm
      cases none : B.circuit e with
      | some _ => rfl
      | none =>
        refine congrArg _ (first_congr fun z => and_iff_right_of_imp fun valid => by_contra fun unlisted => ?_)
        obtain ⟨secret, valid⟩ := (h.validFor_iff none).1 valid
        exact unguessed ⟨h.large_of_valid secret valid, z,
          by rwa [GarbledPair.ValidFor, Entries.overlay_of_notMem unlisted] at valid⟩
    simp only [attempt, World.answer, World.touches, World.hidden, this]; rfl
  | _ => exact (Law.pr_eq_zero _ fun _ ne => ne rfl).le.trans (by positivity)

/-- **A session is the run in the world,** except with the probability of one guess for each query. -/
theorem Proper.pr_session_ne (h : B.Proper) (P : Entries) (cost : A.CostsAtMost Query.length b) :
    (σ.table.pr fun H => B.session (P.overlay H) A P.keys ≠
      (A.run ((B.world (P.overlay H)).answer σ.F), (B.world (P.overlay H)).touched σ.F A)) ≤ b / (σ.x : ℝ) ^ 18 := by
  induction A generalizing P b with
  | ret a => simp; positivity
  | ask q k ih =>
    -- After the first query the rest is again a session, with a longer list, and the unlisted entries are fresh.
    let differs (out : Answer × Entries) (H : Table) := B.session (out.2.overlay H) (k out.1) out.2.keys ≠
      ((k out.1).run ((B.world (out.2.overlay H)).answer σ.F), (B.world (out.2.overlay H)).touched σ.F (k out.1))
    let read H := (B.attempt (P.overlay H) P.keys q).2
    let next H : Answer × Entries := ((B.attempt (P.overlay H) P.keys q).1, P ∪ .of H (read H))
    have reads : Reads next read := fun H H' same => by
      have eq : B.attempt (P.overlay H') P.keys q = B.attempt (P.overlay H) P.keys q :=
        attempt_congr fun q' mem _ => Entries.overlay_congr fun unlisted => same q' (by simpa [unlisted] using mem)
      have : Entries.of H' (read H) = .of H (read H) := Entries.of_congr same
      simp only [next, read, eq, this, and_self]
    have covered H H' : (next H).2.overlay ((read H).piecewise H H') = (next H).2.overlay H' :=
      funext fun q => Entries.overlay_congr fun out => ite_eq_right fun mem => out (by simp [next, mem])
    have later : (σ.table.pr fun H => differs (next H) H) ≤ (b - q.length : ℕ) / (σ.x : ℝ) ^ 18 := by
      rw [Law.pr_eq, ← reads.ex_resample fun out H => if differs out H then 1 else 0]
      refine Law.ex_le_const _ fun H => ?_
      rw [← Law.pr_eq]
      simp only [differs, covered]
      exact ih _ _ (cost.2 _)
    -- So the difference is in the first query or in the rest.
    refine (Law.pr_le_add _ fun H ne => ?_).trans ((add_le_add (h.pr_attempt_ne P q) later).trans ?_)
    · have same : (next H).2.overlay H = P.overlay H := by
        simp only [next, Entries.overlay_union]; congr 1; funext q; simp [Entries.overlay_of]
      by_contra fine
      obtain ⟨here, later⟩ := not_or.1 fine
      simp only [differs, same, not_not] at here later
      simp only [next, read, Finmap.keys_union, Entries.keys_of] at later
      rw [session_ask, later, here] at ne
      simp at ne
    · rw [← add_div]
      gcongr
      have := cost.1
      have := q.four_le_length
      exact_mod_cast (by omega : 1 + (b - q.length) ≤ b)

end Board

end Garbling.Blind
