import WalletProgram.LinkBlindLaw
import WalletProgram.IdOrigins
import WalletProgram.DefaultPlanLaw
import WalletProgram.QuietEnd
/-! Fresh on the recursive design: the plans that pay could file are listed too; off a clash only Twice is left. -/
variable [WalletNet.Prims]
namespace LedgerRules.ConsentProgram.Op
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Cfg Net Lst)
variable {N : Net} {E : Env} {L : Link N E} {S : Read (N := N) (E := E)} {U : Univ L.prog} {G : HushGames.Env N} {X : LawEg L U}
def picks (c : Ctx E) (s : State E) (k : St E.sys) (x : E.Act) : List (List (Ent E.sys)) :=
  [plain c k x (unlocked s k x), (k.v.pick (s.pend.filter fun q => q.aid = E.aid x || if k.v.void q then owed s k x q else !loose s k q) (askOf c { s with sure := 0 } k x)).2]
theorem Picked.mem {t co a s k x l} (h : Picked (E := E) ⟨t, t, co, a⟩ s k x l) : l ∈ picks ⟨0, 0, co, a⟩ s k x := by
  rcases h with rfl | ⟨u, rfl⟩; exact .head _
  refine .tail _ (mem_singleton.2 ?_); rw [u]; simp only [Bool.not_false, Bool.and_true]; congr 2
  unfold askOf at u ⊢; dsimp only at u ⊢; rw [u]; simp only [ne_eq, not_true, decide_false, Bool.and_false, Bool.false_and]; rfl
/-- each state with the file that an act and a coin of the run would add -/
def would (Y : Lst L.prog) : List L.prog.St := Y.st.flatMap fun s => Y.act.flatMap fun
  | (i, .pay a false lg v) => Y.word.flatMap fun co => s.2.s.core.toList.flatMap fun k => (L.act k.k i a false lg v.isSome).toList.flatMap fun x =>
      (picks (cxt s.2 0 co) s.2.s k x).flatMap fun l => (fileOf (cxt s.2 0 co) s.2.s k x l).toList.map fun q => ⟨s.1, { s.2 with s := { s.2.s with pend := [q] } }⟩
  | _ => []
def more (Y : Lst L.prog) : Lst L.prog := { Y with st := Y.st ++ would Y }
def wider (U : Univ L.prog) (Y : Lst L.prog) : Univ L.prog := { U with st := fun s => U.st s ∨ s ∈ would Y }
variable {Y : Lst L.prog}
theorem wide_in (I : U.In Y) : (wider U Y).In (more Y) := ⟨I.blk, I.rq, I.word, fun s => mem_append.2 (s.imp_left I.st), I.msg, I.act⟩
theorem wide_ch : ∀ {c}, U.ch c → (wider U Y).ch c | [], _ => trivial | _ :: _, u => ⟨u.1, wide_ch u.2⟩
theorem wide_old {k p} : U.plan k p → (wider U Y).plan k p := fun ⟨g, h, s, r⟩ => ⟨g, h, .inl s, r⟩
theorem wide_new (I : U.In Y) {g h k c co i a lg v x l q t} (s : Sit (g := g) S G X h k c co i a lg v) (e : L.act k.k i a false lg v.isSome = some x) (p : Picked (cxt h t co) h.s k x l) (f : fileOf (cxt h t co) h.s k x l = some q) : (wider U Y).plan k.k q.plan := by
  obtain ⟨b, u, e1, e2⟩ := s.st; have o := s.core; have m := p.mem; unfold cxt at f; rw [← e1] at o m f; rw [← e2] at m f; obtain ⟨_, y, z⟩ := Option.map_eq_some_iff.1 f
  exact ⟨g, { b with s := { b.s with pend := [q] } }, .inr (mem_flatMap.2 ⟨_, I.st u, mem_flatMap.2 ⟨_, I.act s.act, mem_flatMap.2 ⟨_, I.word s.co, mem_flatMap.2 ⟨k, Option.mem_toList.2 o, mem_flatMap.2 ⟨x, Option.mem_toList.2 e,
    mem_flatMap.2 ⟨l, m, mem_map.2 ⟨q, Option.mem_toList.2 f, rfl⟩⟩⟩⟩⟩⟩⟩), ⟨k, o, rfl⟩, ⟨q, mem_cons_self, rfl⟩, _, _, _, _, _, _, _, by subst z; exact y⟩
theorem Sit.seen {g h k c co i a lg v t} (s : Sit (g := g) S G X h k c co i a lg v) (m : k.v.mined.any (·.1 = t) = true) : ∃ y ∈ keptOf L S g k.k c, t ∈ E.txids y.2 := by
  rw [s.view, viewOf_eq] at m; obtain ⟨_, m, o⟩ := stamp_any.1 m; obtain ⟨z, u, rfl⟩ := mem_map.1 m; exact ⟨z, u, o⟩
def Named (U : Univ L.prog) : Prop := ∀ {g} {h : Host L g} {k}, U.st ⟨g, h⟩ → h.s.core = some k → ∀ q ∈ h.s.pend, PressSources.Fi U q.id ∧ U.plan k.k q.plan
theorem named_of {ms} (Λ : Laws L S (.of G ms) G) (qu : LawQuo L S (.of G ms) G) (sa : ∀ p x, E.aid (E.same p x) = E.aid x) (f : G.wf = true) : Named (.of G ms) := fun u o q m => by
  obtain ⟨w, ⟨l, p, r⟩, s, y, e⟩ := id u; obtain ⟨V, j, -, ji⟩ := (Plug.rest (p := PressSources.plugJ Λ (consP Λ qu sa) id) Λ f (HushGames.play_of (ms := ms) l.reverse (by simpa) (by simpa))).hosts s (.inl y)
  have jm := j.m; change M S _ G w _ s.st.2 V at jm; change PressSources.JI _ s.st.2 at ji; rw [e] at jm ji; have t := mem_map_of_mem (f := Env.Q.id) m
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, b, -⟩ := jm.blt (kv_mem o) t; exact ⟨ji.2.1 _ t, _, _, u, ⟨_, o, rfl⟩, ⟨q, m, rfl⟩, _, _, _, _, _, _, _, b⟩
end LedgerRules.ConsentProgram.Op
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames LedgerRules.HushGames.OnceLinks LedgerRules.ConsentProgram.Op List
variable {cf : Conf} {X : Xt} {pk h} (r : Set cf X pk h)
def Set.freshC (Y : Lst (linkK cf X true).prog) : Cs := let Z := more Y; .join [heldC cf X true r.F (spK cf) Z, planC cf X true r.F (spK cf) Z, ridC cf X true Z]
theorem Set.freshC_wf (G : HushGames.Env (netW cf X)) (Y) : (r.freshC Y).Wf (setup cf X) := .join (by
  simp [(held_gives (st := true) r.fitH).1 G, (lawP_built (st := true) r.1.1 (dqs r.dok r.dq none) (by rw [r.cap]; decide) r.key).1 G, ridC_wf])
theorem fresh_K {G} {U : Univ (linkK cf X true).prog} {Y a} {Z : ConsentProgram.LawEg _ U} (I : U.In Y) (g : OnceLinks.Good (setup cf X) a) (s : (r.freshC Y).Sub a) (lt : ∀ {j a}, U.act j a → j < 2 ^ 32) (nm : Named U) (tw : ¬Twice true (wider U Y)) :
    Fresh (readK cf X true) G Z := fun {c b k d co i y lg v x l q} _ t e p f => by
  have J := wide_in I; have s1 := s.of_join (.head _); have s2 := s.of_join (.tail _ (.head _)); have n := wide_new I t e p f; have u := wide_ch (Y := Y) t.ch
  obtain ⟨pl, bd, rfl⟩ := Option.map_eq_some_iff.1 f; replace bd : ((linkK cf X true).fn c).build _ k.k _ x (l.map (·.x)) _ co = some pl := bd; have is : ConsentProgram.Is (linkK cf X true) .. := .act e
  refine ⟨Bool.eq_false_iff.2 fun m => ?_, fun z m o => ?_, fun ua is' b' p' o => Classical.byContradiction fun z => tw ⟨_, _, _, _, n, wide_old p', o.symm, (law_pool 0 is bd).1, ?_⟩⟩
  · have w := (law_ins bd).1; have ne := (law_ins bd).2; refine (t.seen m).elim fun z mo => ?_; cases l; exact ne rfl
    have hl := p.held mem_cons_self; rw [t.view] at hl
    exact law_spent r.fitH r.fitP J s1 s2 g (t.host.imp fun _ => .imp_left .inl) u t.born n (law_seen r.fitP J s2 g u z mo.1 mo.2) _ hl (w.symm.subset mem_cons_self)
  · obtain ⟨b', u, e1, -⟩ := t.st; obtain ⟨⟨_, a1, a2⟩, a3⟩ := nm u (e1 ▸ t.core) z (e1 ▸ m); exact law_file J (s.of_join (by simp)) g (wide_old a3) a1 n t.co (a2.symm.trans o)
  · rw [built_act bd, built_act b']; exact fun o => z (law_aid_inj (lt t.act) ((lawP_aid is').1.symm.trans (o.symm.trans (lawP_aid is).1)))
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.fresh_K
#print axioms LedgerRules.ConsentProgram.Op.named_of
