import WalkPrivacy.RemixMinerDefs
import WalkPrivacy.OnlyReleasedForm
namespace WalkPrivacy
open PrunedLedger
variable {U : ℕ} (P : Params) (S : Scheme ℕ) {Q : ℕ} {Tau Td Ξ St In X Str Os D₁ D₂ Pt Rc Ob : Type}
  (w : World U Q Tau Td Ξ Unit St In X Str Os D₁ D₂ Pt Rc Ob) {τ : Tau}
theorem pairs_free (E : Env U ℕ) (e : Entry U ℕ) (h : e.q.ins = []) (a b) : e.pairs P E a = e.pairs P E b := by
  refine List.flatMap_congr fun c hc => List.map_congr_left fun x hx => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
  obtain ⟨it, hi, rfl⟩ := List.mem_map.1 hx
  obtain ⟨⟨z | z, i⟩, m, rfl⟩ := List.mem_map.1 (chunk_sub hi)
  · simpa [Req.acts, h] using List.mem_of_getElem? (mem_order.1 m)
  · rfl
/-- plans spend nothing, and every form named is the only release, at any epoch -/
def Free : AdvBox U → Rec U → Prop
  | .move m k, R => (∀ Y ∈ m.chains.flatten.flatten, R.rels ≠ [] ∧ ∀ r ∈ R.rels, Y = {r.2 with ℓ := Y.ℓ, e := Y.e}) ∧
      (∀ x, m = .plan x → ∀ s, (x s).2.1.ins = []) ∧ ∀ r, Free (k r) (R.after m r)
  | .boxV .., _ => False
  | _, _ => True
theorem no_halt' (hP : P.Ok) {s ξ E a hv} {g : Test U} (c : g ≤ stray P)
    (ok : ∀ h B n m Y an sg, (moveR P S E h B (Pair.move s m)).1 = .form Y an →
      w.ok τ (n, w.stm Y an, w.inner τ ξ (host E) h n m () sg)) (A : AdvBox U) : ∀ R h B n, Iv P s E R h →
      (∀ e ∈ h.plans, e.q.ins = []) → Free A R → ∃ b, w.run P S hv g s τ ξ E a (lift A) R h B n = .bit b := by
  induction A with
  | move m k ih =>
    intro R h B n i z q
    simp only [lift, World.run]
    generalize cmOf _ _ = cm
    split
    · exact ⟨_, rfl⟩
    rename_i ct
    have j := i.step (S := S) hP B m ((not_not.mp ct).2.1 s)
    have ok := fun n => ok h B n m
    have z' : ∀ e ∈ (moveR P S E h B (m.move s)).2.1.plans, e.q.ins = [] := by
      cases m <;> simp only [Pair.move, moveR, Move.shows] <;> (try split) <;> try exact z
      exact List.forall_mem_append.2 ⟨z, List.forall_mem_singleton.2 (by simp [Ask.get, q.2.1 _ rfl s])⟩
    rw [List.find?_eq_none.2 fun Y hY e => ?_]
    · generalize moveR P S E h B (m.move s) = r at ok j z'
      rcases r with ⟨_ | _ | _, h', B'⟩ <;> simp only []
      · exact ih _ _ _ _ _ j z' (q.2.2 _)
      · exact ih _ _ _ _ _ j z' (q.2.2 _)
      · split_ifs with c1 c2
        exacts [absurd (ok _ _ _ _ rfl) c2.2, ih _ _ _ _ _ j z' (q.2.2 _), ⟨_, rfl⟩]
    · obtain ⟨ne, al⟩ := q.1 Y hY
      rcases (c _ _ _ _ _ _ (by simpa using e)).2 with ⟨n, -⟩ | ⟨r, m, -, n⟩
      · obtain ⟨r, m⟩ := List.exists_mem_of_ne_nil _ ne
        exact n ⟨r, m, by rw [al r m]⟩
      · obtain ⟨x, u, -, f, -, p, t⟩ := i.host.rel r m
        have mx := List.mem_of_getElem? u
        rw [al r m] at n
        exact n ⟨rfl, x, u, f.trans (i.ok x mx).2.2.2.2.2.1, by
          rw [Entry.terms, pairs_free P _ x (z x mx) _ r.2.e, ← p, ← t]; rfl⟩
  | boxV => intro _ _ _ _ _ _ q; exact q.elim
  | _ => intros; exact ⟨_, rfl⟩

theorem mixer_moves : Moves mixer 5 := by
  refine ⟨by omega, fun r => ?_⟩
  cases r <;> try trivial
  refine ⟨by omega, fun r => ?_⟩
  cases r <;> try trivial
  exact ⟨by omega, fun r => by dsimp only; split <;> trivial⟩
theorem mixer_free (tx) : Free mixer (.init tx) := by
  refine ⟨nofun, fun x e s => by cases e; cases s <;> rfl, fun r => ?_⟩
  cases r <;> try trivial
  refine ⟨by simp [Pair.chains], nofun, fun r => ?_⟩
  cases r <;> try trivial
  exact ⟨by simp [Pair.chains, Rec.after, Rec.init], nofun, fun r => by dsimp only; split <;> trivial⟩
theorem mixer_keeps (s) : mixer.Keeps Past.Admitted s ⟨[], [], [], false⟩ := by
  cases s <;>
  · refine ⟨?_, fun r => ?_⟩; swap
    cases r <;> try trivial
    refine ⟨?_, fun r => ?_⟩; swap
    cases r <;> try trivial
    refine ⟨?_, fun r => by dsimp only; split <;> trivial⟩
    all_goals simp [Past.Admitted, Past.Ok, Past.Valid, Pair.move, Past.after, Past.payee, nameOf, NoteName.at]
theorem mixer_run : ∀ s, toyRun (above ToySizeRuns.P) s mixer = some true := by decide +kernel
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem mixer0 (tx o) : Short 99999 (play' ToySizeRuns.P ToySizeRuns.S (mixer.side ToySizeRuns.P tx o false)) 90 := by repeat sstep
theorem mixer1 (tx o) : Short 99999 (play' ToySizeRuns.P ToySizeRuns.S (mixer.side ToySizeRuns.P tx o true)) 90 := by repeat sstep
end WalkPrivacy
