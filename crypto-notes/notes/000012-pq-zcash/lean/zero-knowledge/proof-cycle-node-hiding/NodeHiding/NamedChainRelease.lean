import NodeHiding.ToyLedgerTests
import NodeHiding.ByteGameHops
namespace NodeHiding
open PrunedLedger
variable {U : ℕ} (P : Params) (S : Scheme ℕ)
def full (m : Pair U) : Box :=
  ⟨(chains m).flatMap fun ch => (forms ch).flatMap fun x =>
    ⟨0, 0, 0, x.2.cms, 0, [], none, none⟩ :: (List.range (x.2.eff.c + 1)).map (x.2.inst P 0), []⟩
def rawSide (s : Bool) : Adv2 U → Rec U → Adv U
  | .out b, _ => .out b
  | .move m k, R => askCm ([false, true].flatMap fun t => (R.names t m).filterMap (R.plain t)) fun cm =>
      if (∀ t, ∀ N ∈ R.names t m, (R.note t N).isSome) ∧
          R.verdict P false cm m = R.verdict P true cm m ∧ R.Fair P (full P m) cm m
      then .move (m.move s) fun r => rawSide s (k r) (R.after m r) else .out false
  | _, _ => .out false

theorem agree_iff (R : Rec U) (cm m) : Agree P R cm m ↔ (∀ t, ∀ N ∈ R.names t m, (R.note t N).isSome) ∧
    R.verdict P false cm m = R.verdict P true cm m ∧ R.Fair P (full P m) cm m := by
  refine ⟨fun c => ⟨c.1, c.2.1, fair_of P (hl := unrec P) (fun _ _ _ _ h => h.2) c.2.2.choose_spec ?_⟩,
    fun c => ⟨c.1, c.2.1, _, c.2.2⟩⟩
  rintro ⟨ch, m1, x, hx, n⟩
  have k : ∀ j < x.2.eff.c + 1, x.2.inst P 0 j ∈ (full P m).v := fun j hj => List.mem_flatMap.2 ⟨ch, m1,
    List.mem_flatMap.2 ⟨x, hx, .tail _ (List.mem_map_of_mem (List.mem_range.2 hj))⟩⟩
  by_cases c : x.2.pairs = []
  · exact n (.inr ⟨c, _, List.mem_flatMap.2 ⟨ch, m1, List.mem_flatMap.2 ⟨x, hx, .head _⟩⟩, rfl⟩)
  · exact n (.inl ⟨c, fun j hj => ⟨_, k j (by omega), rfl⟩⟩)

variable {Q : ℕ} {Tau Td Ξ St In X Str Os D₁ D₂ Pt Rc Ob : Type}
  (w : World U Q Tau Td Ξ Unit St In X Str Os D₁ D₂ Pt Rc Ob) {τ : Tau} (hc : ∀ m, w.chk τ m ())
include hc
theorem prog_lift (a) (A : Adv2 U) : ∀ d n, Moves A d → n + d ≤ Q → w.prog τ a (lift A) n = A := by
  induction A with
  | out b => intros; rfl
  | move m k ih =>
    intro d n c l
    have := c.1
    simp only [lift, World.prog, hc, if_true]
    refine congrArg _ (funext fun r => ?_)
    cases r <;> simp only [dif_pos (show n < Q by omega)] <;> exact ih _ _ _ (c.2 _) (by omega)
  | _ => intro _ _ c; exact c.elim

theorem run_lift {s ξ E a} (A : Adv2 U) : ∀ d n R h B, Moves A d → n + d ≤ Q →
    w.run P S never s τ ξ E a (lift A) R h B n = some (gameR P S E (rawSide P s A R) h B) := by
  induction A with
  | out b => intros; rfl
  | move m k ih =>
    intro d n R h B c l
    have := c.1
    simp only [lift, World.run, rawSide, askCm_run, hc, true_and, never, false_and, and_false, exists_false, if_false]
    generalize cmOf _ _ = cm
    by_cases g : Agree P R cm m
    · rw [if_neg (not_not.mpr ⟨hc m, g⟩), if_pos ((agree_iff P R cm m).mp g)]
      simp only [gameR]
      generalize moveR P S E h B (m.move s) = r
      rcases r with ⟨_ | _ | _, h', B'⟩ <;> simp only [dif_pos (show n < Q by omega)] <;>
        exact ih _ _ _ _ _ _ (c.2 _) (by omega)
    · rw [if_pos (fun e : _ ∧ _ => g e.2), if_neg (mt (agree_iff P R cm m).mpr g)]; rfl
  | _ => intro _ _ _ _ _ c; exact c.elim
omit hc

/-- every form of a named chain is a release -/
def Copies : Adv2 U → Rec U → Prop
  | .move m k, R => (∀ ch ∈ chains m, ∀ x ∈ forms ch, ∃ r ∈ R.rels, x.2 = r.2) ∧ ∀ r, Copies (k r) (R.after m r)
  | _, _ => True
theorem no_halt {s ξ E a} (v : Prop) (t : Prop)
    (ok : ∀ h B n m Y an, (moveR P S E h B (Pair.move s m)).1 = .form Y an → w.ok τ (n, w.stm Y an, w.inner τ ξ E h n m ()))
    (A : Adv2 U) : ∀ R h B n, Copies A R →
      w.run P S ⟨v, fun R cm _ Y => t ∧ R.Splice cm Y⟩ s τ ξ E a (lift A) R h B n ≠ none := by
  induction A with
  | move m k ih =>
    intro R h B n c
    simp only [lift, World.run]
    have ok := fun n => ok h B n m
    generalize moveR P S E h B (m.move s) = r at ok
    generalize cmOf _ _ = cm
    have n1 : ¬ ∃ ch ∈ chains m, ∃ x ∈ forms ch, t ∧ R.Splice cm x.2 := fun ⟨ch, m1, x, m2, _, e⟩ => by
      obtain ⟨r, m3, q⟩ := c.1 ch m1 x m2
      exact e.2 r m3 (q ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩)
    rw [if_neg n1]
    rcases r with ⟨_ | _ | _, h', B'⟩ <;> simp only [] <;> split_ifs with c1 c2 c3 <;>
      first | exact ih _ _ _ _ _ (c.2 _) | exact absurd (ok _ _ _ rfl) c3.2 | nofun
  | _ => intros; nofun

theorem form_same (E : Env U ℕ) (h B s) (m : Pair U) {Y an} (e : (moveR P S E h B (m.move s)).1 = .form Y an) :
    (moveR P S E h ⟨[], []⟩ (m.move false)).1 = .form Y an := by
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

theorem moves_pairsStop : Moves pairsStop 5 := by
  refine ⟨by omega, fun r => ?_⟩
  cases r <;> try trivial
  refine ⟨by omega, fun _ => ⟨by omega, fun r => ?_⟩⟩
  cases r <;> try trivial
  exact ⟨by omega, fun _ => ⟨by omega, fun r => by cases r <;> trivial⟩⟩
theorem copies_pairsStop : Copies pairsStop ⟨[], [], [], [], [], []⟩ := by
  refine ⟨nofun, fun r => ?_⟩
  cases r <;> try trivial
  refine ⟨nofun, fun _ => ⟨by simp [chains, forms], fun r => ?_⟩⟩
  cases r <;> try trivial
  refine ⟨nofun, fun r => ⟨?_, fun r => by cases r <;> trivial⟩⟩
  cases r <;> simp [chains, forms, Rec.after]
theorem moves_start (o k) (h : ∀ Y n, Moves (k Y n) 1) : Moves (start o k) 5 := by
  refine ⟨by omega, fun _ => ⟨by omega, fun _ => ⟨by omega, fun r => ?_⟩⟩⟩
  cases r <;> try trivial
  refine ⟨by omega, fun r => ?_⟩
  dsimp only
  split
  exacts [h _ _, trivial]
theorem moves_goes (o f) : Moves (goesOn o f) 5 := moves_start _ _ fun _ _ => ⟨by omega, fun _ => trivial⟩
theorem moves_spliced : Moves spliced 5 := moves_start _ _ fun _ _ => ⟨by omega, fun r => by
  dsimp only
  split <;> trivial⟩
theorem raw_spliced : ∀ s, gameR ToySizeRuns.P ToySizeRuns.S toyE (rawSide ToySizeRuns.P s spliced ⟨[], [], [], [], [], []⟩) ⟨[], [], []⟩ ⟨[], []⟩ = !s := by
  decide +kernel
theorem rule_spliced : gameR ToySizeRuns.P ToySizeRuns.S toyE (spliced.side ToySizeRuns.P false) ⟨[], [], []⟩ ⟨[], []⟩ = false := by
  decide +kernel
def twoRuns (A : Adv2 2) (s : Bool) : Bool × Bool :=
  (gameR ToySizeRuns.P ToySizeRuns.S toyE (A.side ToySizeRuns.P s) ⟨[], [], []⟩ ⟨[], []⟩,
    gameR ToySizeRuns.P ToySizeRuns.S toyE (rawSide ToySizeRuns.P s A ⟨[], [], [], [], [], []⟩) ⟨[], [], []⟩ ⟨[], []⟩)
theorem runs : ∀ s, twoRuns (goesOn false fun _ _ => foreign 12) s = (true, true) ∧
    twoRuns (goesOn false fun Y _ => Y) s = (true, true) ∧
    twoRuns (goesOn false fun Y _ => foreign (Y.shows.headD 0)) s = (false, true) ∧
    twoRuns (goesOn false fun Y _ => foreign Y.cms) s = (false, true) ∧
    twoRuns (goesOn false fun Y _ => {Y with fee := 2}) s = (false, true) ∧
    twoRuns (goesOn false fun _ nf => foreign nf) s = (false, true) ∧
    twoRuns (goesOn true fun Y _ => foreign (Y.shows.headD 0)) s = (true, true) := by
  decide +kernel
end NodeHiding
