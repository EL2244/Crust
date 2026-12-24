import WalletProgram.PlanSourceLaws
import WalletProgram.PickCovers
import WalletProgram.LiveOpens
/-! LawB.can, first half: the act is read and the pick covers it. -/
variable [WalletNet.Prims]
namespace LedgerRules.HostCore
open List
theorem box_first {S : Sys} {k : S.K} {b r x} (m : x ∈ S.scan k b) : ∀ {ch}, b :: r <:+ ch → ∃ e ∈ boxOf k ch, S.nid e.x = S.nid x ∧ e.born ≤ r.length + 1
  | [], s => by simp at s
  | a :: ch, s => by
    rcases suffix_cons_iff.1 s with ⟨⟨⟩⟩ | s; obtain ⟨e, u, v⟩ := (box_spec _).2 b (.head _) x m; exact ⟨e, u, v, ((box_spec _).1 e u).1.2⟩
    obtain ⟨e, u, v⟩ := box_first m s; refine ⟨e.mark k a (ch.length + 1), ?_, by rwa [mark_x.1, mark_x.2]⟩; have := mem_map_of_mem (f := (·.mark k a (ch.length + 1))) u
    unfold boxOf grow; generalize map _ _ = y at this; generalize S.scan k a = l; induction l generalizing y with | nil => exact this | cons _ _ i => exact i _ (by unfold learn; split <;> simp [this])
end LedgerRules.HostCore
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore LedgerRules.HushGames LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe List
theorem chG_len {N : HushGames.Net} {S : Sys} {rd} : ∀ {c : Chain N}, (chG (S := S) rd c).length = c.length | [] => rfl | _ :: _ => congrArg (· + 1) chG_len
theorem chG_suf {N : HushGames.Net} {S : Sys} {rd} {r c : Chain N} (h : r <:+ c) : chG (S := S) rd r <:+ chG rd c := by obtain ⟨p, rfl⟩ := h; induction p with | nil => exact suffix_refl _ | cons _ _ i => exact i.trans (suffix_cons ..)
variable {cf : Conf} {X : Xt} {st : Bool}
theorem mapM_all {α β : Type} {f : α → Option β} {g} : ∀ {l : List α}, (∀ a ∈ l, f a = some (g a)) → l.mapM f = some (l.map g)
  | [], _ => rfl | a :: _, h => by rw [mapM_cons, h a (.head _), mapM_all fun b m => h b (.tail _ m)]; rfl
theorem act_can (ok : cf.tb.ok = true) {k : Ks} {y l ins a} (b : OnceLinks.br (setup cf X) l ∈ cf.tb.rows) (m : y ∈ k) (e : y.au = a.src) (cur : ∀ s ∈ a.strs, OnceLinks.cur (setup cf X) l s = true) (h : OnceLinks.can (setup cf X) y.key l ins a false = true)
    (t : a.total = none) (n : a.to ≠ [] ∨ a.out ≠ 0) (i lg v) : ∃ x, actK cf X k i a false lg v = some x ∧ (x.coins = false ∧ x.all = false ∧ x.only = [] ∧ x.oldest = false ∧ x.most = 64) ∧ x.again = false ∧ let c := Vs.cells (OnceLinks.br (setup cf X) l).par ins.length (x.to.length + x.own.length)
      ins ≠ [] ∧ (c ≤ 22 ∧ 4 * cf.m * max c 1 ≤ x.cap) ∧ x.pool + Lane.vO x.outs + 4 * cf.m * max c (x.outs.length + 1) ≤ (ins.map (·.1.to.2.1)).sum := by
  have sq (t : To W) : (a.strs.find? fun s => OnceLinks.fpOf (setup cf X) s == t.1 && OnceLinks.cur (setup cf X) l s) = a.strs.find? (OnceLinks.fpOf (setup cf X) · == t.1) := by
    generalize a.strs = j at cur; induction j with | nil => rfl | cons _ _ i => simp only [find?_cons, cur _ (.head _), Bool.and_true, i fun s m => cur s (.tail _ m)]
  simp only [OnceLinks.can, sq, partition_eq_filter_filter, Bool.and_eq_true, Bool.false_and, Bool.false_eq_true, ite_false, Bool.not_false, ite_true, decide_eq_true_eq, all_eq_true, any_eq_true, beq_iff_eq, Option.any_eq_true, Option.bind_eq_some_iff, mem_filter] at h
  generalize es : (fun t : To W => a.strs.find? (OnceLinks.fpOf (setup cf X) · == t.1)) = str; simp only [congrFun es] at h; obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, -⟩, h0⟩, -⟩, h3⟩, V, mV, h4⟩, ⟨h5, h6⟩, -⟩ := h
  have sm t (m : t ∈ a.to) : str t = some ((str t).getD []) := by cases e : str t; obtain ⟨-, _, ⟨_, u, -⟩, -⟩ := h4 t ⟨m, by simp [e]⟩; cases e.symm.trans u; rfl
  have fl (f : Bool → Bool) : (a.to.map fun t => ((str t).getD [], t.2)).filter (fun z => f (z.1.length == 3)) = (a.to.filter fun t => f ((str t).any (·.length == 3))).map fun t => ((str t).getD [], t.2) := by
    rw [filter_map]; exact congrArg _ (filter_congr fun t m => by rw [sm t m]; rfl)
  obtain ⟨j, ej⟩ := Option.isSome_iff_exists.1 ((findIdx?_isSome (p := fun z : AK => z.au == a.src)).trans (any_eq_true.2 ⟨y, m, beq_iff_eq.2 e⟩))
  have sp := ((filter_append_perm (fun t => (str t).any (·.length == 3)) a.to).map (·.2.1)).sum_nat; rw [map_append, sum_append] at sp
  simp only [actK, congrFun es, ej, partition_eq_filter_filter, Option.bind_eq_bind, Option.bind_some, t, Function.comp_def] at h0 h2 h4 h6 ⊢
  rw [mapM_all (g := fun t => ((str t).getD [], t.2)) fun t m => by rw [sm t m]; rfl, Option.bind_some, fl fun z => z, fl (!·), mapM_all (g := fun z => { (OnceLinks.outOf z.1).getD ⟨0, 0, 0, 0⟩ with v := z.2.1 }) (forall_mem_map.2 fun z u => by
    obtain ⟨u, w⟩ := mem_filter.1 u; obtain ⟨s, w1, w2⟩ := (Option.any_eq_true ..).1 w; have := (h3 z ⟨u, s, w1, by simpa using w2⟩).1.1; rw [w1]; obtain _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ := s <;> simp at w2; simp [OnceLinks.outOf, this]), Option.bind_some, guard, if_pos]
  · refine ⟨_, rfl, ⟨by simp only [Act.coins, Bool.false_eq_true, ite_false]; split <;> rfl, by simp [Act.all, h5], rfl, rfl, rfl⟩, rfl, length_pos_iff.1 h1, by rw [length_map]; exact ⟨Nat.le_trans (Nat.le_max_left ..) h2, Nat.le_trans (Nat.mul_le_mul_left _ ((by omega : ∀ a b t : Nat, max a 1 ≤ max (max a t) (max b 1)) _ _ _)) h0⟩, ?_⟩
    simp only [Act.pool, Lane.vO, map_map, Function.comp_def, length_map, length_nil, sum_nil, Nat.add_zero]; exact Nat.le_trans (Nat.add_le_add (Nat.le_of_eq ((Nat.add_comm ..).trans sp)) (Nat.mul_le_mul_left _ ((by omega : ∀ a b t : Nat, max a b ≤ max (max a t) (max b 1)) _ _ _))) h6
  · simp only [Bool.and_eq_true, all_eq_true, forall_mem_map, decide_eq_true_eq, Lane.vO, map_map, Function.comp_def, Bool.false_eq_true, ite_false, beq_iff_eq]; refine ⟨⟨fun z u => ?_, by simpa using n⟩, h5⟩
    obtain ⟨⟨-, q⟩, w, ⟨s, w1, w2⟩, w3⟩ := h4 z (mem_filter.1 u); rw [w1, Option.getD_some, w2, q]; obtain ⟨c, -, g⟩ := exists_of_findSome?_eq_some w2; obtain ⟨⟨_, a1⟩, a2⟩ := DefaultFormat.getPub_spec c.on g
    simp only [Table.ok, Bool.and_eq_true, all_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, Prod.mk.injEq] at ok
    exact Nat.le_of_eq ((ok.2.2 _ (DefaultFormat.row_all a1) _ (mem_flatMap.2 ⟨_, mem_map_of_mem b, mem_map_of_mem mV⟩)).resolve_left fun z => z ((beq_iff_eq.1 a2.2.1).symm.trans (beq_iff_eq.1 w3))).2.2.1
/-- the act's ripe notes fit history together, and own files serve each -/
def Serves {g} (h : ConsentProgram.Host (linkK cf X st) g) (k : St ((linkK cf X st).env g).sys) (n : Nat) (co : W) (l : Nat) (x : Act) : Prop := let A := k.v.held.filter fun e => x.ok (cf.for none g.born) l e.x e.born
  (∀ s, s <+~ A.map (·.born) → s.length ≤ 64 → (netK cf.d).fitsH s l = true) ∧ ∀ e ∈ A, (env cf st).parked (ConsentProgram.Op.cxt h n co).a k.k k.v.chain e.x e.born = false
variable {F : Fam (setup cf X).o (setup cf X).b0.par (setup cf X).Hs} {sp} (t : FitH cf X F sp) {U : Univ (linkK cf X st).prog} {Y} (i : U.In Y) {a : OnceLinks.Cs} (s1 : (heldC cf X st F sp Y).Sub a) (gd : OnceLinks.Good (setup cf X) a)
include t i s1 gd
theorem cover (ok : cf.tb.ok = true) (row : ∀ l, OnceLinks.br (setup cf X) l ∈ cf.tb.rows) (mono : ∀ a b, a ≤ b → cf.d.hs.exp a ≤ cf.d.hs.exp b) (lf : cf.life = {}) (gr : cf.d.P.g = 8 ∧ cf.d.P.D = 8) {G Z g h k c co j p lg v y lk dust} (n)
    (s : ConsentProgram.Op.Sit (U := U) (g := g) (readK cf X st) G Z h k c co j p lg v) (m0 : y ∈ (show Ks from k.k).map AK.key) (e : y.au = p.src) (ez : Easy dust y g.born c p lk) (cur : ∀ s ∈ p.strs, OnceLinks.cur (setup cf X) c.length s = true)
    (sv : ∀ x ∈ actK cf X k.k j p false lg v.isSome, Serves h k n co c.length x) :
    ∃ x, actK cf X k.k j p false lg v.isSome = some x ∧ x.again = false ∧ ∀ f, (∀ e ∈ k.v.held, Nt.id cf.d e.x ∉ lk → f e = true) → let r := ConsentProgram.Op.plain (ConsentProgram.Op.cxt h n co) k x f; let d := cf.for none g.born
      r <+~ k.v.held.filter (fun e => x.ok d c.length e.x e.born) ∧ r ≠ [] ∧ r.length ≤ 64 ∧ (cel d x c.length r.length ≤ 22 ∧ cf.m * cel d x c.length r.length ≤ x.cap) ∧ x.covered d (r.map (Nt.v ·.x)).sum (cel d x c.length r.length) = true := by
  obtain ⟨y, my, rfl⟩ := mem_map.1 m0; obtain ⟨-, e1, e2, m, e3, e4⟩ := ez; obtain ⟨x, a0, px, ag, q1, q2, q3⟩ := act_can ok (row _) my e cur e3 e1 e2 j lg v.isSome; refine ⟨x, a0, ag, fun f hf => ?_⟩; obtain ⟨fh, pk⟩ := sv x a0
  obtain ⟨gg, born, up, me⟩ := g; cases s.one; rw [(born_to s.born _ (mem_map_of_mem my)).eq.1] at q1 q2 q3; rw [show (OnceLinks.br (setup cf X) c.length).par = (cf.at c.length).P from t.fit.par _] at q2 q3; generalize ev : take m _ = ins at q1 q2 q3
  have iv : ins <+~ (HushGames.credit (N := netW cf X) y.key 0 c).filter _ := ev ▸ (take_sublist ..).subperm.trans (mergeSort_perm ..).subperm; have il : ins.length ≤ m := ev ▸ length_take_le ..
  obtain _ | ⟨b, c⟩ := c; (obtain ⟨_, u⟩ := exists_mem_of_ne_nil _ q1; cases iv.subset u)
  have H := has (g := ⟨none, born, up, me⟩) t i s1 gd s.host s.ch; have T := vtie t gd.ncL H; have hv := kept_box t gd H; rw [← s.view] at hv; have ln : k.v.chain.length = (b :: c).length := by rw [s.view, viewOf_eq]; exact kept_len _
  have nd : (k.v.box.map (Nt.id cf.d ·.x)).Nodup := by rw [hv, viewOf_eq]; exact box_nd _
  obtain ⟨ix, iy⟩ := getElem?_of_mem my; have ac : x.acct = ix := by
    have := (act_spec mono a0).1; simp only [actK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at a0; obtain ⟨_, u, _, -, _, -, _, -, rfl⟩ := a0
    obtain ⟨l, u, -⟩ := findIdx?_eq_some_iff_getElem.1 u; obtain ⟨l', rfl⟩ := List.getElem?_eq_some_iff.1 iy; have u := (eq_of_beq u).trans e.symm; have A := pairwise_iff_getElem.1 H.ap
    rcases Nat.lt_trichotomy _ ix with h | h | h; exact absurd u (A _ _ l l' h).1; exact h; exact absurd u.symm (A _ _ l' l h).1
  have C := OnceLinks.clean t.lane.num.2 H.led (H.kc _ my); have Ti := OnceLinks.tie t.lane.num.2 H.led (H.kc _ my); have lf' := (is_kind (.act a0 : ConsentProgram.Is (linkK cf X st) ..)).2.2.1
  have ex z (u : z ∈ ins) : ∃ e, (e ∈ k.v.held ∧ (x.ok (cf.for none born) (b :: c).length e.x e.born && f e) = true) ∧ Nt.id cf.d e.x = z.1.id ∧ Nt.v e.x = z.1.to.2.1 := by
    obtain ⟨u, w⟩ := mem_filter.1 (iv.subset u); simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, OnceLinks.ripe, Bool.not_eq_true', contains_eq_mem, decide_eq_false_iff_not] at w; rw [credit0] at u
    obtain ⟨r, r0, rz⟩ := mem_map.1 ((box_eq C Ti).sub' (mem_map_of_mem u)); obtain ⟨r1, r2⟩ := mem_filter.1 r0
    obtain ⟨e, g1, d, dn, g2, g3, g4, g5⟩ := T.held2 s.born (i := ix) (by rw [getElem?_map, iy]; rfl) r1 (by simpa using r2); rw [LedgerRules.HostCore.View.held, ← hv] at g1; rw [rz] at g3 g4
    obtain ⟨o, o1, o2, o3⟩ := HushGames.box_born u
    obtain ⟨r', r3, r4⟩ := mem_map.1 ((Ti.md o o1).sub' o3); have sf := mem_evs.1 o1
    obtain ⟨nt, n1, _, -, -, n2, -⟩ := T.s2 (i := ix) s.born sf.1 (by rw [getElem?_map, iy]; rfl) ⟨_, sf.2, r3⟩
    have sx := (chG_suf (N := netW cf X) (rd := rdK cf X st ⟨none, born, up, me⟩) sf.1).map Prod.snd; obtain ⟨e', b1, b2, b3⟩ := box_first (S := ((linkK cf X st).env ⟨none, born, up, me⟩).sys) n1 sx; rw [viewOf_eq] at hv
    obtain rfl : e' = e := nd_inj nd (hv ▸ b1) (mem_filter.1 g1).1 (b2.trans (n2.symm.trans (r4 ▸ g3))); rw [length_map, chG_len, ← o2] at b3; have o4 : 0 < z.2 := o2 ▸ Nat.succ_pos _
    obtain ⟨⟨_, _, ex⟩ | ex, bn, _⟩ := e'; swap
    · rcases OnceLinks.fnd_cases r1 with ⟨_, -, _, -, rfl⟩ | ⟨_, -, -, z, -⟩; cases g5; exact absurd (rz ▸ w.1.1.1) z
    replace g4 : z.1.to.2.1 = ex.v.toNat := g4; refine ⟨_, ⟨g1, Bool.and_eq_true_iff.2 ⟨?_, hf _ g1 (g3 ▸ w.2)⟩⟩, g3.symm, g4.symm⟩; have w1 := w.1.1.2; have w2 := w.1.2
    simp only [w.1.1.1, length_cons] at w2 b3 g2 ⊢; simp only [Act.ok, Act.mine, g2, ac, px, Nt.v, ← g4, Act.span, lf', HostTiming.ripeG, HostTiming.grid, Par.ancAt, HostTiming.plan, HostTiming.baseF, Conf.for, lf, gr]; split <;> simp at w2 ⊢ <;> (try split) <;> (try dsimp only) <;> (try split) <;> omega
  have : Nonempty (LedgerRules.HostCore.Ent ((linkK cf X st).env ⟨none, born, up, me⟩).sys) := let ⟨_, u⟩ := exists_mem_of_ne_nil _ q1; ⟨(ex _ u).choose⟩
  choose! φ hφ using ex; have n1 : (ins.map (·.1.id)).Nodup := by
    obtain ⟨_, u, w⟩ := iv; refine (u.map _).nodup_iff.1 (((w.trans filter_sublist).map _).nodup ?_); have q := congrArg (map fun i : HushGames.Item W => i.id) (box_eq C Ti); rw [map_map, map_map] at q; rw [credit0]; erw [q]; exact C.nd.sublist (filter_sublist.map _)
  have sA : (k.v.held.filter fun e => x.ok (cf.for none born) (b :: c).length e.x e.born && f e) <+ k.v.held := filter_sublist; have sB := monotone_filter_right k.v.held (p := fun e => x.ok (cf.for none born) (b :: c).length e.x e.born && f e) fun _ => And.left ∘ Bool.and_eq_true_iff.1; have nA := nd.sublist ((sA.trans filter_sublist).map _)
  simp only [ConsentProgram.Op.plain, View.pick, View.free, filter_nil, foldl_nil, all_nil, filter_true, Bool.false_eq_true, ite_false, ln]
  refine (pick_covers (cf := cf.for none born) (pr := fun e : LedgerRules.HostCore.Ent ((linkK cf X st).env ⟨none, born, up, me⟩).sys => (e.x, e.born)) (t := ins.map φ) px nA (fun e m => ?_) (fun s u l => fh _ ?_ (by simpa using l)) (fun s e u => ?_) (fun e => by rw [ConsentProgram.Op.keyP, ln]; rfl)
    (subperm_of_subset (.of_map (Nt.id cf.d ·.x) (by rw [map_map, Function.comp_def, map_congr_left fun z m => (hφ z m).2.1]; exact n1)) fun _ m => let ⟨z, u, w⟩ := mem_map.1 m; w ▸ mem_filter.2 (hφ z u).1) ⟨by simpa using q1, by simp; omega, by rw [length_map]; exact q2.1⟩ ?_).imp
    (·.trans (monotone_filter_right _ fun _ => And.left ∘ Bool.and_eq_true_iff.1).subperm) (.imp_right (.imp_right (.imp_left (.imp_right fun h => Nat.le_trans (Nat.mul_le_mul_left _ (length_map φ ▸ h))
      (Nat.le_trans (by rw [Nat.mul_comm 4, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ ((by omega : ∀ a : Nat, a + 1 ≤ 4 * max a 1) _)) q2.2)))))
  · have := (mem_filter.1 m).2; obtain ⟨_ | _, _, _⟩ := e; exact UInt64.toNat_lt _; simp [Act.ok, Act.mine, px] at this
  · obtain ⟨_, u, w⟩ := u; exact ⟨_, u.map _, (w.map _).trans (by rw [map_map]; exact sB.map _)⟩
  · obtain ⟨_, u, w⟩ := u; have z := (nodup_cons.1 ((u.map _).nodup_iff.1 (nA.sublist (w.map _)))).1; have := pk e (sB.subset (w.subset (u.symm.subset (.head _))))
    simp only [head?_cons, Option.all_some]; rw [show (if st then parked cf else _) _ k.k k.v.chain e.x e.born = false from this, Bool.eq_iff_iff]; simp [px]; exact fun _ _ y m q => z (mem_map.2 ⟨y, m, q⟩)
  · rw [map_map, Function.comp_def, map_congr_left fun z m => (hφ z m).2.2, length_map]; have := px.1; unfold Act.covered; simp only [px.2.1, Act.coins] at this ⊢
    cases e : x.kind <;> simp [e] at this ⊢ <;> exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.min_le_right ..) (Nat.mul_le_mul_left _ ((by omega : ∀ a b : Nat, max a (max b 1) ≤ max a (b + 1)) _ _))) _) q3
omit t i s1 gd in variable (U) in
/-- TOTAL, a premise: strings are current, Serves, and fileOf answers on the pick if it is of own ripe notes and covers the act -/
def Total (G : HushGames.Env (netW cf X)) (Z : ConsentProgram.LawEg (linkK cf X st) U) (dust : Nat) (Room : OnceLinks.Key → List OnceLinks.Blk → Pay W → Bool → Prop) : Prop := ∀ {g h k c co j p lg v y lk} n, ConsentProgram.Op.Sit (U := U) (g := g) (readK cf X st) G Z h k c co j p lg v → y ∈ (show Ks from k.k).map AK.key → y.au = p.src →
  Easy dust y g.born c p lk → Room y c p lg → ((∀ s ∈ p.strs, OnceLinks.cur (setup cf X) c.length s = true) ∧ ∀ x ∈ actK cf X k.k j p false lg v.isSome, Serves h k n co c.length x) ∧ ∀ x, actK cf X k.k j p false lg v.isSome = some x → let d := cf.for none g.born
    let r := ConsentProgram.Op.plain (ConsentProgram.Op.cxt h n co) k x (ConsentProgram.Op.unlocked (E := (linkK cf X st).env g) h.s k x)
    r <+~ k.v.held.filter (fun e => x.ok d c.length e.x e.born) ∧ r ≠ [] ∧ r.length ≤ 64 ∧ (cel d x c.length r.length ≤ 22 ∧ cf.m * cel d x c.length r.length ≤ x.cap) ∧ x.covered d (r.map (Nt.v ·.x)).sum (cel d x c.length r.length) = true → ConsentProgram.Op.fileOf (ConsentProgram.Op.cxt h n co) h.s k x r ≠ none
/-- LawB.can -/
theorem law_can (ok : cf.tb.ok = true) (row : ∀ l, OnceLinks.br (setup cf X) l ∈ cf.tb.rows) (mono : ∀ a b, a ≤ b → cf.d.hs.exp a ≤ cf.d.hs.exp b) (lf : cf.life = {}) (gr : cf.d.P.g = 8 ∧ cf.d.P.D = 8) {G Z dust Room} (T : Total U G Z dust Room) :
    ConsentProgram.Op.Can (readK cf X st) G Z dust Room := fun n s m e ez r =>
  have ⟨a, b⟩ := T n s m e ez r; have ⟨x, u, v, w⟩ := cover t i s1 gd ok row mono lf gr n s m e ez a.1 a.2; ⟨x, u, v, fun z => b x u (w _ z)⟩
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.law_can
#print axioms WalletNet.PlanLaws.cover
