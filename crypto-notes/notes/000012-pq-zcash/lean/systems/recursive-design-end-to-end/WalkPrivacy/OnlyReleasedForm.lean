import WalkPrivacy.ToyRunMints
import WalkPrivacy.WalletRecord
import WalkPrivacy.MachineHaltedGame
import Ledger.ShortPairedPlays
namespace WalkPrivacy
open PrunedLedger
variable {U : ℕ} (P : Params) (S : Scheme ℕ) {Q : ℕ} {Tau Td Ξ St In X Str Os D₁ D₂ Pt Rc Ob : Type}
  (w : World U Q Tau Td Ξ Unit St In X Str Os D₁ D₂ Pt Rc Ob) {τ : Tau}
/-- every form of a named chain is the only form released -/
def Only : AdvBox U → Rec U → Prop
  | .move m k, R => (∀ Y ∈ m.chains.flatten.flatten, R.rels ≠ [] ∧ ∀ r ∈ R.rels, r.2 = Y) ∧ ∀ r, Only (k r) (R.after m r)
  | .boxV .., _ => False
  | _, _ => True
theorem no_halt (hP : P.Ok) {s ξ E a hv} {g : Test U} (c : g ≤ stray P)
    (ok : ∀ h B n m Y an sg, (moveR P S E h B (Pair.move s m)).1 = .form Y an →
      w.ok τ (n, w.stm Y an, w.inner τ ξ (host E) h n m () sg)) (A : AdvBox U) : ∀ R h B n, Iv P s E R h → Only A R →
      ∃ b, w.run P S hv g s τ ξ E a (lift A) R h B n = .bit b := by
  induction A with
  | move m k ih =>
    intro R h B n i q
    simp only [lift, World.run]
    generalize cmOf _ _ = cm
    split
    · exact ⟨_, rfl⟩
    rename_i ct
    have j := i.step (S := S) hP B m ((not_not.mp ct).2.1 s)
    have ok := fun n => ok h B n m
    rw [List.find?_eq_none.2 fun Y hY e => ?_]
    · generalize moveR P S E h B (m.move s) = r at ok j
      rcases r with ⟨_ | _ | _, h', B'⟩ <;> simp only []
      · exact ih _ _ _ _ _ j (q.2 _)
      · exact ih _ _ _ _ _ j (q.2 _)
      · split_ifs with c1 c2
        exacts [absurd (ok _ _ _ _ rfl) c2.2, ih _ _ _ _ _ j (q.2 _), ⟨_, rfl⟩]
    · obtain ⟨ne, al⟩ := q.1 Y hY
      rcases (c _ _ _ _ _ _ (by simpa using e)).2 with ⟨n, -⟩ | ⟨r, m, -, n⟩
      · obtain ⟨r, m⟩ := List.exists_mem_of_ne_nil _ ne
        exact n ⟨r, m, by rw [al r m]⟩
      · obtain ⟨x, u, -, f, -, p, t⟩ := i.host.rel r m
        obtain rfl := al r m
        exact n ⟨rfl, x, u, f.trans (i.ok x (List.mem_of_getElem? u)).2.2.2.2.2.1, by rw [Entry.terms, ← p, ← t]; rfl⟩
  | boxV => intro _ _ _ _ _ q; exact q.elim
  | _ => intros; exact ⟨_, rfl⟩

theorem form_same (E : Env U ℕ) (h B s) (m : Pair U) {Y an} (e : (moveR P S E h B (m.move s)).1 = .form Y an) :
    (moveR P S (host E) h ⟨[], []⟩ (m.move false)).1 = .form Y an := by
  refine (move_host (B := ⟨[], []⟩) rfl).1.trans ?_
  cases m <;> simp only [Pair.move, moveR, Move.shows] at e ⊢
  case release => revert e; split <;> exact id
  case plan => split at e <;> cases e
  all_goals cases e

theorem bound_list {α : Type} (f : α → ℚ) (l : List α) : ∃ e, 0 ≤ e ∧ ∀ a ∈ l, f a ≤ e := by
  induction l with
  | nil => exact ⟨0, le_rfl, nofun⟩
  | cons a l ih =>
    obtain ⟨e, p, q⟩ := ih
    exact ⟨max e (f a), le_max_of_le_left p, List.forall_mem_cons.2 ⟨le_max_right _ _, fun b m => le_max_of_le_left (q b m)⟩⟩

theorem movesCaps : Moves pairsStop 5 := by
  refine ⟨by omega, fun r => ?_⟩
  cases r <;> try trivial
  refine ⟨by omega, fun _ => ⟨by omega, fun r => ?_⟩⟩
  cases r <;> try trivial
  exact ⟨by omega, fun _ => ⟨by omega, fun r => by cases r <;> trivial⟩⟩
theorem onlyCaps (tx) : Only pairsStop (.init tx) := by
  refine ⟨nofun, fun r => ?_⟩
  cases r <;> try trivial
  refine ⟨nofun, fun r => ⟨by simp [Pair.chains], fun r' => ?_⟩⟩
  cases r' <;> try trivial
  refine ⟨nofun, fun r' => ⟨?_, fun r => by cases r <;> trivial⟩⟩
  have a : ∀ (R : Rec 2) p i f r, (R.after (.opn p i f) r).rels = R.rels := fun R p i f r => by
    unfold Rec.after; split <;> first | rfl | (rename_i q; cases q)
  have b : ∀ (R : Rec 2) x r, (R.after (.plan x) r).rels = R.rels := fun R x r => by cases r <;> rfl
  have c : ∀ (R : Rec 2) p ch l f Y an, (R.after (.release p ch l f) (.form Y an)).rels = (p, Y) :: R.rels :=
    fun _ _ _ _ _ _ _ => rfl
  simp [Pair.chains, a, b, c, Rec.init]
end WalkPrivacy
