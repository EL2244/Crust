import WalletProgram.FreeFrames
/-! All lives, copies and RAM images of the program, any Env, all inputs, clocks, coins, advice. Premises: chain inputs are true; a disk opens only as some state of a run saved it, under the same keys (MAC). -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
variable {E : Env} (T : E.I → Option (Ch E.sys))
/-- built by E.build for an act of that id; answers tested by E.good, one a place. Cards, keys, roster file: any -/
def X0 (E : Env) : E.Pv where
  fine k p l := (∃ a ch x ins pl co, E.build a k ch x ins pl co = some p.2.2 ∧ p.2.1 = E.aid x) ∧ (l.map (·.1)).Nodup ∧ ∀ y ∈ l, ∃ a rd d, E.good a k p.2.2 rd d y.2 = true ∧ E.place d = y.1 ∧ E.cdAcct d = E.acct p.2.2
  card _ _ := True; key _ := True; booted _ := True; nil h := ⟨h.1, .nil, nofun⟩
/-- the files that an input names: only the user's pay and go -/
def named (s : State E) (o : List (Out E)) : In E → List E.Q
  | .user (.go .plan r) | .user (.go .press r) => s.pend.filter (·.rid = r)
  | .user (.pay x) => s.pend.filter (·.aid = E.aid x) ++ o.filterMap fun | .planned _ _ _ q => some q | _ => none
  | .user (.go .redo _) => o.filterMap fun | .planned _ _ _ q => some q | _ => none
  | _ => []
/-- the words that stand: gone at boot, sleep, a clock set back; a drop takes its file's -/
def words (c : Ctx E) (s : State E) (i : In E) (W : List (E.I × E.I × E.P)) : List (E.I × E.I × E.P) := let r := step c s i
  r.1.sig.pl.filter (fun p => (named (wk c s) r.2 i).any (nameOf ·.id = nameOf p)) ++ if slept c s then [] else match i with | .user (.drop j) => W.filter (·.1 ≠ j) | _ => W
inductive Run : State E → List (E.I × E.I × E.P) → Prop
  | start {load} (file) (src : E.K → State E × _) : (∀ k, load k ≠ none → Run (src k).1 (src k).2) → (∀ k, ∀ d ∈ load k, (src k).1.disk = some (k, d)) → Run (start load file).1 []
  | step {s W} (c i) : Run s W → (i.chain = true → InOk T (X0 E) c (wk c s) [] i) → Run (step c s i).1 (words c s i W)
def RI (s : State E) (W : List (E.I × E.I × E.P)) (U : List E.I) : Prop := Inv T (X0 E) s U ∧ (s.core = none → U = [] ∧ s.pend = []) ∧ ∀ p, Act s.sig U p → p ∈ W
variable {T} (tr : Truth (S := E.sys) T) {s : State E} {W U} {c : Ctx E} {i : In E}
include tr
theorem RI.step (j : RI T s W U) (ok : i.chain = true → InOk T (X0 E) c (wk c s) [] i) : ∃ U', Step T (X0 E) c (wk c s) (if slept c s then [] else U) i (step c s i) U' ∧ RI T (step c s i).1 (words c s i W) U' := by
  obtain ⟨U', p⟩ := step_ok tr j.1 (c := c) (i := i) (by
    cases i
    case blocks | feed => exact ok rfl
    case user => exact fun k x ins q _ o p => let ⟨_, _, b, a, _⟩ := plan_spec tr o.1 p; ⟨⟨_, _, _, _, _, _, b, a⟩, .nil, nofun⟩
    case card => exact ⟨fun _ => trivial, fun _ _ _ _ => trivial⟩
    case pressed => exact fun k _ q _ y _ d rd _ _ a g n f => ⟨f.1, nodup_cons.2 ⟨n, f.2.1⟩, fun z u => (mem_cons.1 u).elim (fun u => u ▸ ⟨_, rd, d, g, rfl, a⟩) (f.2.2 z)⟩
    all_goals trivial)
  have n (z : (wk c s).core = none) : (if slept c s then [] else U) = [] ∧ (wk c s).pend = [] := by
    have := j.2.1 (by unfold wk at z; split at z; simpa using z; exact z); exact ⟨by simp [this.1], map_eq_nil_iff.1 (wk_pl.1.trans (by simp [State.sig, this.2]))⟩
  refine ⟨U', p, p.inv, fun z => ⟨p.nil n z, ?_⟩, fun y a => ?_⟩
  · obtain ⟨_, _, _, _, _, _, f, -⟩ := step_misc (c := c) (s := s) i; refine (f.2.2.1 z (n ?_).2).1
    cases e : (wk c s).core; rfl; obtain ⟨_, u, -⟩ := p.key _ (Option.mem_map_of_mem _ e); simp [State.sig, z] at u
  have kept (b : Act (wk c s).sig (if slept c s then [] else U) y) (d : i ≠ .user (.drop y.1)) : y ∈ words c s i W := by
    refine mem_append_right _ ?_; split at b; exact nomatch b.2.2
    have := j.2.2 y ⟨wk_pl.1 ▸ b.1, wk_pl.2 ▸ b.2.1, b.2.2⟩; rw [if_neg ‹_›]; split; exact mem_filter.2 ⟨this, by simpa using fun e => d (by rw [e])⟩; exact this
  rcases p.act (n · |>.1) a with ⟨-, b, d⟩ | ⟨q, -, -, h, b⟩; exact kept b d
  have m : q ∈ named (wk c s) (LedgerRules.ConsentProgram.step c s i).2 i := by
    rcases h with ⟨m, (rfl | rfl) | ⟨x, rfl, e⟩⟩ | ⟨x, l, m⟩
    iterate 2 exact mem_filter.2 ⟨m, by simp⟩
    · exact mem_append_left _ (mem_filter.2 ⟨m, by simp [e]⟩)
    · rcases ((p.outs _ m).resolve_left id).2.1 with ⟨_, rfl, -⟩ | ⟨_, -, rfl, -⟩; exact mem_append_right _ (mem_filterMap.2 ⟨_, m, rfl⟩); exact mem_filterMap.2 ⟨_, m, rfl⟩
  exact b.elim (fun b => mem_append_left _ (mem_filter.2 ⟨a.1, any_eq_true.2 ⟨q, m, decide_eq_true b.symm⟩⟩)) fun b => kept b.1 (by rintro rfl; cases m)
theorem Run.inv (r : Run T s W) : ∃ U, RI T s W U := by
  induction r with
  | step c i _ ok ih => obtain ⟨_, j⟩ := ih; exact (j.step tr ok).imp fun _ => (·.2)
  | @start load file src _ h ih =>
    refine ⟨[], ⟨⟨nofun, nofun, fun k _ d u => ?_, fun _ => id, .nil, nofun, fun _ => nofun, fun _ => nofun, fun _ _ => .inl trivial, nofun, fun _ => nofun⟩, nofun, nofun, nofun⟩, fun _ => ⟨rfl, rfl⟩, fun _ a => nomatch a.1⟩
    obtain ⟨U, j, -⟩ := ih k (by rw [show load k = _ from u]; nofun); obtain ⟨k0, b, e⟩ := Option.map_eq_some_iff.1 (h k d u); generalize (src k).1 = t at j b e; cases e
    exact ⟨.load _ (j.core _ b) fun _ => rfl, j.sig.fn, j.sig.fs, fun q m => (j.pend q m).2 _ (Option.mem_map_of_mem _ b)⟩
/-- every step of every run: Step (Inv, Spec or Top of each output, Word, keeps, news, key, boot, file); what is armed and not stopped has a word that stands -/
theorem Run.safe (r : Run T s W) (ok : i.chain = true → InOk T (X0 E) c (wk c s) [] i) : ∃ U U', Step T (X0 E) c (wk c s) U i (LedgerRules.ConsentProgram.step c s i) U' ∧ (∀ p, Act (wk c s).sig U p → p ∈ W) ∧ ∀ p, Act (LedgerRules.ConsentProgram.step c s i).1.sig U' p → p ∈ words c s i W := by
  obtain ⟨U, j⟩ := r.inv tr; obtain ⟨U', p, q⟩ := j.step tr ok
  exact ⟨_, U', p, fun y b => by split at b; exact nomatch b.2.2; exact j.2.2 y ⟨wk_pl.1 ▸ b.1, wk_pl.2 ▸ b.2.1, b.2.2⟩, q.2.2⟩
/-- no form, job or request without a standing word on that file; forms and jobs only with the tested answers that the plan needs -/
theorem Run.consent (r : Run T s W) (ok : i.chain = true → InOk T (X0 E) c (wk c s) [] i) : ∀ o ∈ (LedgerRules.ConsentProgram.step c s i).2, match o with
    | .pack _ _ q _ => q.id ∈ words c s i W ∧ ∃ k l, E.need k q.plan ≤ l.length ∧ (X0 E).fine k q.id l
    | .job j x => ∃ q : E.Q, q.id ∈ words c s i W ∧ (∃ f, x = E.job c.a f q.plan j) ∧ ∃ k, E.need k q.plan ≤ q.sigs.length ∧ (X0 E).fine k q.id q.sigs
    | .press _ j x _ => ∃ q : E.Q, q.id ∈ words c s i W ∧ q.rid = j ∧ ∃ k rd d, x = E.req c.a k q.plan rd d
    | _ => True := fun o m => by
  obtain ⟨U, U', p, -, w⟩ := r.safe tr ok; have := p.outs o m; split
  · obtain ⟨_, _, _, _, -, -, a, -, -, -, -, -, -, -, _, _, _, _, _, -, -, b⟩ := pack_spec tr (this.resolve_right id); exact ⟨w _ a, _, _, b⟩
  · obtain ⟨k, q, _, _, -, a, b, d, -, e⟩ := this.resolve_right id; exact ⟨q, w _ ⟨a.1.1, b ▸ a.1.2, d.1⟩, ⟨_, e.1⟩, _, d.2.2.1, d.2.1⟩
  · obtain ⟨k, q, _, _, o, a, b, d, e, -, -, -, f⟩ := this.resolve_right id; obtain ⟨-, _, e, -⟩ := attended_inv e
    exact ⟨q, w _ ⟨a.1.1, d ▸ a.1.2, (HostCore.inv (Tk_truth tr _) o.1).2 _ e⟩, b, _, _, _, f⟩
  · trivial
end LedgerRules.ConsentProgram
#print axioms LedgerRules.ConsentProgram.Run.safe
#print axioms LedgerRules.ConsentProgram.Run.consent
