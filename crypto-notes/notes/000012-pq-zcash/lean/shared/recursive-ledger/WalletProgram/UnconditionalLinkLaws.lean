import WalletProgram.ProgramOnNet
import WalletProgram.WorldInvariants
/-! The laws of the link that need no clash. -/
variable [WalletNet.Prims]
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {E : Env N}
theorem acts_pass {w : World P} {i h s co} : (pass E w i h s co).acts = w.acts := by
  have F {α} {f : World P → α → World P} (h : ∀ w a, (f w a).acts = w.acts) (l : List α) : ∀ w, (l.foldl f w).acts = w.acts := by induction l with | nil => exact fun _ => rfl | cons a _ i => exact fun w => (i _).trans (h w a)
  have A (w : World P) (k) : (answer E w k co false).acts = w.acts := by unfold answer; split; rfl; split; rfl; simp only [ring_eq]
  unfold pass; extract_lets w1 nw net w2 w3 w5 w4
  have n (w y) : (net w y).acts = w.acts := by unfold net; split; exact fr_feed.ac; rfl
  have a : w2.acts = w.acts := (F n _ _).trans ((n _ _).trans (by unfold w1; split <;> rfl))
  have b : w3.acts = w2.acts := F (fun w x => by dsimp only; split; rfl; split; rfl; exact fr_feed.ac.trans (A ..)) _ _
  have e : w4.acts = w3.acts := by unfold w4; split; exact fr_feed.ac; exact (fr_feed.trans fr_feed).ac
  exact (F (fun _ _ => fr_feed.ac) _ _).trans (e.trans (b.trans a))
theorem acts_step {w v : World P} {m} (s : step E w m = some v) : v.acts.length ≤ w.acts.length + 1 := by
  obtain ⟨u, _, h, rfl⟩ := step_inv s; rw [ring_eq.2.1]
  cases m <;> simp only [move, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.pure_def, Option.some.injEq, Option.ite_none_right_eq_some, grd] at h
  case act a _ _ => obtain ⟨_, _, x, e, _, g, _, _, rfl⟩ := h; rw [fr_feed.ac]; split; omega; cases a <;> simp [tell]
  case press => subst h; unfold answer; split; omega; split; omega; simp only [ring_eq]; omega
  all_goals (repeat' (first | subst h | obtain ⟨_, h⟩ := h)) <;> simp [fr_feed.ac, fr_close.ac, fr_put.ac, acts_pass, mine_eq.2.1, tell]
theorem acts_run : ∀ (ms : List (Move P)) {w v : World P}, ms.foldlM (step E) w = some v → v.acts.length ≤ w.acts.length + ms.length
  | [], _, _, h => by cases h; simp
  | m :: l, _, _, h => by obtain ⟨u, a, b⟩ := Option.bind_eq_some_iff.1 h; have := acts_step a; have := acts_run l b; simp; omega
theorem act_lt {ms : List (Move P)} {i a} (h : (Univ.of E ms).act i a) : i < ms.length := by
  obtain ⟨w, ⟨l, p, r⟩, m⟩ := h; have := acts_run l r; have := p.length_le; have := (List.getElem?_eq_some_iff.1 m).1; simp at *; omega
end LedgerRules.HushGames
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames LedgerRules.ConsentProgram
variable {cf : Conf} {X : Xt} {st : Bool}
theorem law_aid {i} (h : i < 2 ^ 32) : (linkK cf X st).unaid ((linkK cf X st).aid i) = i := (W4.toNat_ofNat (by omega)).trans (by omega)
theorem law_aid_inj {n i} (h : i < 2 ^ 32) (e : (linkK cf X st).aid n = (linkK cf X st).aid i) : n = i := by
  have : W4.toNat (.ofNat _) = W4.toNat (.ofNat _) := congrArg W4.toNat e; rw [W4.toNat_ofNat (by omega), W4.toNat_ofNat (by omega)] at this; omega
theorem law_work (e hs sg pf h) : (env cf st).work ((linkK cf X st).ora e hs sg pf) h = hs.contains ((linkK cf X st).hx h) := by show (oraK ..).work h = _; unfold oraK; cases Eg.lie e <;> rfl
theorem law_gap : (env cf st).gap ≤ 1000 * (netW cf X).gap := Nat.le_refl 600000
theorem built_act {c cc a k ch x ins pl co p} (h : build c cc a k ch x ins pl co = some p) : p.act = x := by
  have h := (Option.filter_eq_some_iff.1 (Option.filter_eq_some_iff.1 h).1).1
  simp only [buildPlan, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h; grind [Option.bind_eq_some_iff]
theorem law_is {k i y ln lg v x} (h : Is (linkK cf X st) k i y ln lg v x) : x.aid = .ofNat (min i (2 ^ 64)) ∧ x.deleg = v := by
  induction h with
  | act h => simp only [actK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h; obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | redo _ b r i => cases built_act b; simp only [Pl.redo] at r; split at r <;> cases r; exact i
  | same _ _ _ _ i => exact i
theorem lawP_aid {k i y ln lg v x} (h : Is (linkK cf X st) k i y ln lg v x) : (env cf st).aid x = (linkK cf X st).aid i ∧ ((env cf st).deleg x = true → v = true) :=
  ⟨(law_is h).1, fun d => (law_is h).2 ▸ (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 d).1).1⟩
theorem lawP_about (a k p rd d) : (linkK cf X st).about ((env cf st).req a k p rd d) = (env cf st).txid p ∧ (linkK cf X st).ins ((env cf st).req a k p rd d) = ((env cf st).ins p).map id := by
  obtain ⟨_, _ | _, _⟩ := p <;> exact ⟨rfl, (List.map_id _).symm⟩
theorem law_labN {pg a l s} (h : OnceLinks.read (setup cf X) pg = some s) (e : s.acct = some (a, false, l)) : a = l := by
  unfold OnceLinks.read at h; dsimp only at h; repeat' split at h
  all_goals first | cases h | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h)
  all_goals simp only [Scr.acct, Option.map, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at e <;> grind
theorem lawX_blk (g) : (readK cf X st).blk g = (readK cf X st).blk ⟨g.grp, g.born, 0, 0⟩ := rfl
theorem weight_len (c : Chain (netW cf X)) : weight c = c.length := by induction c with | nil => rfl | cons _ _ i => simp only [weight, List.map_cons, List.sum_cons, List.length_cons] at *; omega
theorem lawX_time (t : ∀ c h, X.legal c h = true → h.time ≠ 0) {U : Univ (linkK cf X st).prog} {b c} (u : U.ch (b :: c)) : (netW cf X).time b ≠ 0 := by
  obtain ⟨⟨_, _, -, o⟩, -⟩ := u; simp only [OnceLinks.ok, Option.bind_eq_bind, Option.bind_eq_some_iff, grd, Bool.and_eq_true] at o; obtain ⟨_, o, -⟩ := o; exact t _ _ o.2.2
theorem lawS_src {k i y ln lg v x} (h : (linkK cf X st).act k i y ln lg v = some x) : y.src ∈ ((readK cf X st).ks k).map (netW cf X).avk := by
  obtain ⟨a, e, -⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨l, e, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e
  exact List.mem_map.2 ⟨_, List.mem_map_of_mem (List.getElem_mem l), beq_iff_eq.1 e⟩
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.lawP_aid
#print axioms LedgerRules.HushGames.act_lt
