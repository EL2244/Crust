import WalletProgram.LinkDevice
import WalletProgram.PlanLaws
import LedgerRules.WideQuorumRelease
/-! The user of the program (means = SingleDevice.give and a count) approves only what the games' user approves. -/
variable [WalletNet.Prims]
namespace LedgerRules.HushGames.OnceLinks
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.ChainCircuits.SingleDevice LedgerRules.ChainCircuits.DevicePress LedgerRules.Safe
/-- pages of outputs: a payee with its text, or a note that comes back -/
inductive Outs : List (Pg W4) → Prop | nil : Outs [] | own {l} v k : Outs l → Outs (.pg (.own v k) :: l) | pay {l} f v t : Outs l → Outs (.pg (.to f v) :: .pg (.text t) :: l)
theorem Outs.app {a b} (h : Outs a) (k : Outs b) : Outs (a ++ b) := by induction h; exact k; exact .own _ _ ‹_›; exact .pay _ _ _ ‹_›
theorem outs_of {o P ys} : ∀ {l : List (Note W4 × ChainCircuits.Shown W4)} {pp}, l.mapM (DefaultFormat.page o P ys) = some pp → Outs (pp.map (map .pg)).flatten
  | [], _, h => by cases h; exact .nil
  | _ :: _, _, h => by
    simp only [mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h; obtain ⟨a, u, _, v, rfl⟩ := h; refine .app ?_ (outs_of v)
    unfold DefaultFormat.page at u; split at u; cases u; exact .own _ _ .nil; split at u; cases u; exact .nil; obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 u; exact .pay _ _ _ .nil
def infos (z g : W4) (w c t v s : Int) (e x sp br n : Nat) (ks : List Int) : List (Pg W4) := [.inf .fee z [w, c, t], .inf .pub g [v, v, s], .inf .life z [e, x], .inf .range z [sp, br, 0, n, n, 0], .inf .keys z ks]
theorem Outs.read {G} (h : Outs G) {I : List (Pg W4)} (i : ∀ p ∈ I, p matches .inf ..) : (∀ t, page (G ++ I) t = page I t) ∧ trips (G ++ I) = trips G ∧
    (G ++ I).countP (fun | .pg (.to ..) | .pg (.acct ..) => true | _ => false) = (trips G).length := by
  induction h with
  | nil => exact ⟨fun _ => rfl, by induction I with | nil => rfl | cons p _ k => have := i p (.head _); cases p; cases this; exact k fun q m => i q (.tail _ m), countP_eq_zero.2 fun p m => by have := i p m; cases p; cases this; nofun⟩
  | own _ _ _ k => exact ⟨k.1, by simpa [trips] using k.2.1, by simpa [trips] using k.2.2⟩
  | pay _ _ _ _ k => exact ⟨k.1, by simpa [trips] using k.2.1, by simpa [trips, countP_cons] using k.2.2⟩
variable {S : Setup}
def LnD (s : Int) (y : TransparentLane.Scr × Bytes) : Prop := y.1.exp ≠ 0 ∧ 0 ≤ y.1.rest ∧ y.1.rest ≤ s
theorem run_ln {b k en v m c s w} {l : Lq} (h : l.run S.net S.o S.T S.c w b k en v m c = some s) : s.1.rest = l.x.vin + v - Lane.vO l.x.outs ∧ LnD s.1.rest (s.1, l.mm) := by
  obtain ⟨t, -, d⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨⟨-, ⟨e, n, -⟩, -, r, ⟨p, -⟩, -⟩, -⟩ := devLane_signs (Option.filter_eq_some_iff.1 d).1; exact ⟨r, e ▸ n, p, Int.le_refl _⟩
/-- the screen of a press -/
theorem press_shape {occ w br k en ys q l g r} (h : dv S occ w (br, .press k en ys q l) = some (g, r)) : ∃ d G a c t s x sp P, Outs G ∧ g.kind = 0 ∧ g.dig = q.hd.lane ∧ (∃ b ∈ S.T.at? q.hd.branch, b.par = P) ∧
    g.pages = banner S.o d (sd S w) k :: (G ++ infos (zero S.o) q.hd.lane a c t (toInt q.hd.vbal) s q.hd.till.toNat x sp q.hd.branch.toNat q.hd.As.length (laneKeys (if k.single && own l then some k.label.toNat else none) (own l))) ∧
    (reads S.c).surplus S.o P q.hd (l.map fun l => (l.y, false, l.x)) = some s ∧ (g.lane = none → l = none) ∧ ∀ y ∈ g.lane, LnD s y := by
  obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.1 h; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, z, c, t, d, rfl, -⟩ := h
  obtain ⟨-, -, -, -, -, wh, -⟩ := Table.press_inv c; obtain ⟨B, mb, c⟩ := Option.bind_eq_some_iff.1 c; obtain ⟨_, m, -, f, ps, u, e⟩ := pressK_iff.1 (Option.filter_eq_some_iff.1 c).1
  cases (row_at mb).1.symm.trans m; obtain ⟨fe, cd, -⟩ := whole_shape B.on f wh; obtain ⟨s, ls, ss, -, su, -, ll, sg, r0, ez⟩ := (pressF_iff B.on fe cd).1 f
  obtain ⟨sg, ⟨lo, hi⟩, -⟩ := (sign_solo B.on fe cd).1 sg; rw [ez] at u e; rw [pages_solo cd (by rw [length_map]; exact ll)] at u; replace u := Option.map_eq_some_iff.1 u; obtain ⟨pp, u, rfl⟩ := u
  obtain ⟨y, fy⟩ := Option.isSome_iff_exists.1 fe; have ne : q.cells ≠ [] := fun n => by simp [SReq.fee, n] at fy
  obtain ⟨x, mx⟩ := Option.isSome_iff_exists.1 (isSome_min?_iff.2 (mt (map_eq_nil_iff (f := fun c : Cell W4 => (c.x1.toNat : Int))).1 ne)); obtain ⟨x, -, rfl⟩ := mem_map.1 (min?_mem mx)
  have sv : ∀ l : List (Note W4), ∃ n : Nat, ChainCircuits.sumV l = n := fun l => Int.eq_ofNat_of_zero_le (by induction l; exact Int.le_refl _; simp only [ChainCircuits.sumV, map_cons, sum_cons] at *; omega)
  obtain ⟨sp, es⟩ := sv (q.acts true)
  refine ⟨B.d, _, y.2.2.1.toNat, y.2.2.2.toNat, (FReq.tail S.o B.par ⟨q, [], none, false⟩).1, s, x.x1.toNat, sp, _, (outs_of u).app (.own (y.2.2.1 - .ofNat y.2.2.2.toNat) (FReq.mine S.o B.par ⟨q, [], none, false⟩ k (if k.single && own l then some k.label.toNat else none)) .nil), rfl, rfl, ⟨B, mb, rfl⟩, e.trans ?_, su, fun n => ?_, fun v n => ?_⟩
  · replace r0 : (q.display S.o B.row.par).rest = 0 := r0; dsimp only at lo hi cd fy
    simp only [FReq.info, FReq.fees, r0, infos, tail_solo fe, mx, lo, hi, es, cd, fy]; simp only [SReq.display, SReq.chg, fy, cons_append]; rfl
  · cases l; rfl; simp only [Option.mapM_some, Option.map_eq_map, Option.map_eq_some_iff] at d; obtain ⟨_, -, rfl⟩ := d; cases n
  · cases l; cases d; cases n; simp only [Option.mapM_some, Option.map_eq_map, Option.map_eq_some_iff] at d; obtain ⟨_, ⟨_, j, rfl⟩, rfl⟩ := d; cases n
    exact ⟨(run_ln j).2.1, (run_ln j).2.2.1, (run_ln j).1 ▸ surplus_ge su⟩
theorem read_press {G a lb t n z g w c u v e x sp br k ks str} {p : Screen} (o : Outs G) (k0 : p.kind = 0) (pg : p.pages = .pg (.acct a lb t n) :: (G ++ infos z g w c u v 0 e x sp br k ks))
    (l : ∀ y ∈ p.lane, LnD 0 y ∧ ∀ f ∈ y.1.leaf, f.2 = 0) (n0 : p.lane = none → g = .z ∧ v = 0) (tx : ∀ y ∈ trips G, y.2.2 ≠ []) (hd : p.head ≠ []) :
    read S (p, str) = some (.pay ⟨a, (trips G).map (fun z => (z.1, z.2.1.toNat, z.2.2)) ++ p.lane.toList.flatMap (laneTo S), v, (u - (w - c)).toNat, ((if e = 0 then [] else [e]) ++ p.lane.toList.map fun y : TransparentLane.Scr × Bytes => y.1.exp - 1).foldl min (S.Hs.exp x), [],
      p.head, (n == 1, if n == 1 then lb else a), sp + (p.lane.map (·.1.vin)).getD 0⟩ (G.countP (· matches .pg (.own ..)) - 2 + ks.countP fun i : Int => i != -1 && (n != 1 || i != lb.toNat))) := by
  obtain ⟨r1, r2, r3⟩ := o.read (I := infos z g w c u v 0 e x sp br k ks) (by simp [infos]); obtain ⟨_, _, _, ln, _, _⟩ := p; cases k0; cases pg
  simp only [read, r1, r2, flatMap_cons, flatMap_nil]; simp only [infos, page, filterMap_cons, filterMap_nil, beq_iff_eq, reduceCtorEq, ite_true, ite_false] at r3 ⊢
  refine (ite_eq_left (Bool.and_eq_true_iff.2 ⟨?_, beq_iff_eq.2 r3⟩)).trans ?_; swap
  · cases ln <;> simp [LnD] at l ⊢ <;> (try refine ⟨by omega, ?_⟩) <;> rfl
  · cases ln <;> simp [LnD] at l n0 tx ⊢; exact ⟨⟨hd, n0⟩, tx⟩; exact ⟨⟨⟨hd, ⟨by omega, l.1.2.1⟩, l.2⟩, by omega⟩, tx⟩
theorem fp_row (la : Lawful S.o S.T) {b l y} (m : b ∈ S.T.rows) (h : DefaultFormat.getPub S.o b.par S.T.tab l = some y) : S.T.rows.findSome? (DefaultFormat.getPub S.o ·.par S.T.tab l) = some y := by
  cases e : S.T.rows.findSome? _; cases (findSome?_eq_none_iff.1 e b m).symm.trans h
  obtain ⟨c, -, u⟩ := exists_of_findSome?_eq_some e; obtain ⟨⟨_, a1⟩, a2, a3, -⟩ := DefaultFormat.getPub_spec b.on h; obtain ⟨⟨_, c1⟩, c2, c3, -⟩ := DefaultFormat.getPub_spec c.on u
  exact congrArg some (put_one la (DefaultFormat.row_all a1) (DefaultFormat.row_all c1) a3 c3 (c2.trans a2.symm))
end LedgerRules.HushGames.OnceLinks
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames LedgerRules.HushGames.OnceLinks List
attribute [local irreducible] FixedLane.prim TransparentLane.laneMsg Codec.toLE
variable {cf : Conf} {X : Xt}
def lOf : SingleDevice.Act → Option SingleDevice.LMeans | .pay _ L _ => L | .move _ L _ => L | _ => none
theorem leaf_spec {a : Act} {g act} (h : a.one cf g = some act) : ∀ L ∈ lOf act, ∀ f ∈ L.leaf, f.2 = 0 := by
  unfold Act.one at h; dsimp only at h; split at h <;> simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.ite_none_right_eq_some] at h
  obtain ⟨-, rfl⟩ := h; swap; obtain ⟨_, -, _, -, _, -, rfl⟩ := h; all_goals simp +contextual [lOf]
theorem keys_spec {a : Act} {g act} (h : a.one cf g = some act) (M L w) (e : act = .pay M L w) : ∀ i ∈ M.keys, i = -1 ∨ cf.n = 1 ∧ i = a.acct := by
  unfold Act.one at h; dsimp only at h; split at h <;> simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.ite_none_right_eq_some] at h
  cases h.2.trans e; obtain ⟨_, -, _, -, _, -, h⟩ := h; cases h.trans e; simp only [laneKeys]; split; split <;> simp_all [or_comm]; nofun
/-- tx: texts have a word -/
theorem means_approves (num : ∀ i : Nat, i < 2 ^ 256 → cf.d.o.num i = .ofNat i) (par : ∀ b, ∃ B ∈ cf.tb.rows, parOf cf b = B.par) (la : DevicePress.Lawful cf.d.o cf.tb) (tx : ∀ V ∈ DefaultFormat.all cf.tb.tab, 0 < V.s.t)
    {c w x co g r a} (h : dPress (cf.for c 0) (sdK cf X w) x co = some (g, r)) (u : means (cf.for c 0) a g = true) (ac : a.acct < 2 ^ 256) (ow : a.own = []) (T) (lt : a.late ≤ T ∧ ∀ j < a.last, cf.d.hs.exp j ≤ T) :
    ∃ s, OnceLinks.read (setup cf X) g = some (.pay s 0) ∧ (if (cf.for c 0).n = 1 then s.lab = some (true, cf.d.o.num a.acct) else s.src = a.src) ∧
      s.to ~ a.lines cf ++ (a.outs.drop a.self).map (toL (setup cf X)) ∧ s.out = a.out ∧ s.cap ≤ a.cap ∧ s.till ≤ T ∧ (a.all = true → s.total = some a.amt) := by
  simp only [dPress, Option.bind_eq_some_iff] at h; obtain ⟨⟨z, y⟩, ⟨⟨br, A⟩, q, d⟩, v⟩ := h; cases y <;> cases v; replace d := dvK d; obtain ⟨-, lq, k, -⟩ := ask_inv q; dsimp only at k
  simp only [means, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Option.any_eq_true, Option.bind_eq_some_iff, ow] at u; obtain ⟨⟨hd, ct⟩, _, ⟨act, e, wh⟩, ys⟩ := u
  obtain ⟨b, -, -, bn⟩ := SingleDevice.tag_inv d (ask_inv q).1; have lf := leaf_spec e; have ky := keys_spec e; obtain ⟨L, nm, -, l1, l2, l3, e⟩ := one_spec e
  obtain ⟨v, rfl, wv⟩ : ∃ v, _ = act.under v ∧ if (cf.for c 0).n = 1 then x.c.n = 1 ∧ x.c.label = cf.d.o.num a.acct else v = a.src := by
    unfold who at wh; split <;> rename_i n <;> simp only [n, beq_iff_eq, ite_true, ite_false, SingleDevice.Who.act, bn, banner] at wh; swap; exact ⟨_, (Option.some.inj (Option.ite_none_right_eq_some.1 wh).2).symm, rfl⟩
    split at wh; swap; cases wh; rename_i f; obtain ⟨j, wh⟩ := Option.ite_none_right_eq_some.1 wh; simp only [Option.some.injEq, Pg.pg.injEq, Page.acct.injEq] at f; exact ⟨_, (Option.some.inj wh).symm, f.2.2.2, f.2.1.trans j.1⟩
  have ln {y} (h : L.ok y = true) : y.1.vin = L.vin ∧ laneTo (setup cf X) y ~ (a.outs.drop a.self).map (toL (setup cf X)) ∧ y.1.rest ≤ L.tip ∧ y.1.exp - 1 ≤ T ∧ y.1.leaf = L.leaf := by
    simp only [SingleDevice.LMeans.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, isPerm_iff, l1, l2, l3] at h; exact ⟨h.1.1.1.1.1, by simpa [laneTo, h.1.2] using h.1.1.1.1.2.map _, h.1.1.1.2, by omega, h.2⟩
  rcases e with ⟨kd, t0, tp, vi, rfl⟩ | ⟨kd, tp, vi, M, P, rfl, -, m1, m2, m3, m4, m5, -, -, m6, ⟨-, _, rfl⟩, -, -, m7, m8⟩ <;> simp only [SingleDevice.Act.under, SingleDevice.yes, Bool.and_eq_true, beq_iff_eq] at ys <;>
    rcases k with ⟨ys', q', l, -, rfl⟩ | ⟨l, -, rfl⟩
  · obtain ⟨_, -, -, i, -⟩ := SingleDevice.inv d; cases i.symm.trans ys.1.1.1
  · obtain ⟨_, -, f⟩ := Option.bind_eq_some_iff.1 d; replace f := Option.map_eq_some_iff.1 f; obtain ⟨s, f, i⟩ := f; cases i; obtain ⟨-, f1, f2, -⟩ := run_ln (Option.filter_eq_some_iff.1 f).1; obtain ⟨n1, n2, n3, n4, n5⟩ := ln ys.1.2
    refine ⟨_, ite_eq_left (by simp at hd f1 f2 ⊢; exact ⟨hd, ⟨by omega, f2⟩, fun _ _ m => lf _ rfl _ (n5 ▸ m)⟩), ?_, by simpa [Act.lines, t0] using n2, by simp [Act.out, kd], by simp only [tp] at n3 ⊢; omega, n4,
      fun t => congrArg some (n1.trans (vi (by simpa [Act.all, kd] using t)))⟩
    have := ys.2; clear * - this wv; split <;> simp_all [banner]
  · obtain ⟨_, G, f1, f2, f3, s, x1, sp, _, o, k0, dg, -, pg, su, n0, lo⟩ := press_shape d; obtain ⟨⟨⟨⟨-, -, st⟩, -⟩, cs⟩, lL⟩ := ys; have tr a b c d e f g := (o.read (I := infos a b f1 f2 f3 c s d x1 sp e f g) (by simp [infos])).2.1
    simp only [consents, pg, banner, trips, tr, Bool.and_eq_true, isPerm_iff, all_cons, all_append, beq_iff_eq] at cs; simp only [infos, all_cons, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, m1, m2, m3, m5, m6, any_cons, any_nil, Bool.or_eq_true, bne_iff_ne] at cs
    obtain ⟨⟨-, pm⟩, rfl, -, c1, ⟨c2, ⟨c3, -⟩, -⟩, c4, -, c5, -⟩ := cs; obtain ⟨B, mb, eb⟩ := par _; rw [show parOf (cf.for c 0) _ = _ from eb] at m7
    have lF : ∀ y ∈ z.lane, (if a.kind = .deposit ∨ a.outs ≠ [] then some L else none) = some L := by clear * - lL; split at lL <;> simp_all
    replace lL : (∀ y ∈ z.lane, L.ok y = true) ∧ (z.lane = none → a.outs = []) := by clear * - lL; split at lL <;> simp_all
    have n0 : z.lane = none → s = 0 ∧ q'.hd.lane = .z ∧ toInt q'.hd.vbal = 0 := fun n => by
      cases n0 n; obtain ⟨i, j⟩ := Option.ite_none_right_eq_some.1 su; simp only [Bool.and_eq_true, beq_iff_eq] at i; exact ⟨(Option.some.inj j).symm, i.1.1.trans (num 0 (by decide)), by rw [i.2]; rfl⟩
    obtain rfl : s = 0 := by cases e : z.lane; exact (n0 e).1; have := (lo _ e).2; omega
    have py : M.pay.map (fun z => (z.1, z.2.1.toNat, z.2.2)) = a.lines cf ∧ ∀ y ∈ M.pay, y.2.2 ≠ [] := by
      rw [Act.lines]; clear * - m7 m8 mb la tx; generalize M.pay = r at *; generalize a.to = l at *; induction l generalizing r with
      | nil => cases m7; exact ⟨rfl, nofun⟩
      | cons y l i =>
        simp only [mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at m7; obtain ⟨_, ⟨u, e, rfl⟩, _, f, rfl⟩ := m7
        have j := i _ (fun y m => m8 y (.tail _ m)) f; have := m8 y (.head _); have : 0 < u.1.s.t := tx _ (DefaultFormat.row_all (DefaultFormat.getPub_spec B.on e).1.choose_spec)
        exact ⟨by simp only [map_cons, j.1, show cf.tb.rows.findSome? _ = _ from fp_row (S := setup cf X) la mb e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show y.2.1 < 2 ^ 64 by omega)]; rfl,
          forall_mem_cons.2 ⟨ne_nil_of_length_pos (by simp; omega), j.2⟩⟩
    refine ⟨_, (read_press o k0 pg (fun y m => ⟨lo y m, fun f u => lf _ (lF y m) _ ((ln (lL.1 y m)).2.2.2.2 ▸ u)⟩) (fun n => (n0 n).2) (fun y m => py.2 y (pm.subset m)) hd).trans (congrArg (fun n => some (Scr.pay _ n)) ?_), ?_, ?_, ?_, by dsimp only; omega, ?_, fun t => ?_⟩
    · rw [pg, countP_cons, countP_append] at ct; simp only [Bool.and_eq_true]; rw [c5, (countP_eq_zero (l := M.keys)).2 fun i m => by rcases ky _ _ _ rfl i m with rfl | ⟨n, rfl⟩; simp; clear * - wv n num ac; simp_all [W4.toNat_ofNat]]; exact Nat.sub_eq_zero_of_le (Nat.le_trans (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)) ct)
    · clear * - wv; split <;> simp_all
    · refine (py.1 ▸ pm.map _).append ?_; cases e : z.lane; simp [lL.2 e]; simpa using (ln (lL.1 _ e)).2.1
    · rw [c2, Act.out]; clear * - kd; cases e : a.kind <;> simp_all
    · have : ¬x1 < a.last ∨ (setup cf X).Hs.exp x1 ≤ T := Decidable.imp_iff_not_or.1 (lt.2 x1)
      clear * - this c4 lt; generalize (setup cf X).Hs.exp x1 = E at this ⊢; cases z.lane <;> split <;> split at c4 <;> simp only [Option.toList_some, Option.toList_none, map_cons, map_nil, foldl_append, foldl_cons, foldl_nil, Bool.false_eq_true, or_false] at c4 ⊢ <;> omega
    · simp only [Act.all, Bool.and_eq_true, bne_iff_ne] at t; simp [SingleDevice.Screen.spent, m4, t, pg, infos] at st; cases e : z.lane; simp; omega; have := (ln (lL.1 _ e)).1; simp [this, vi t.1]; omega
  · obtain ⟨_, -, -, i, -⟩ := SingleDevice.inv d; cases i.symm.trans ys.1.1.1.1
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.means_approves
#print axioms LedgerRules.HushGames.OnceLinks.press_shape
#print axioms LedgerRules.HushGames.OnceLinks.read_press
