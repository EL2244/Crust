import WalletProgram.KeyPhaseGroups
import WalletProgram.FoundingLaws
/-! Founding on linkK, all members honest. -/
variable [WalletNet.Prims]
namespace LedgerRules.HushGames.OnceLinks
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.ChainCircuits.SingleDevice LedgerRules.Safe
variable (S : Setup) (l : W4) (t n : Nat)
def acF (s : W4) : Ac := ⟨s, ⟨false, l, .ofNat t, n, 0, .z, .z, .z, .z⟩, [], [], []⟩
def leafC (s : W4) : Cs := let u := (acF l t n s).seed S; .join [(acF l t n s).calls S, { D := [(DomainTagNumber.tk, [(S.ask u).1, (S.ask u).2])], X := [.ask u true] }]
abbrev lfK (s : W4) := myLeaf S.o (KL S) (sd S s) l
abbrev lkK (s : W4) := laneKey S.net s.toNat .z l [1, t, 0, 0, n]
variable {S l t n}
theorem leafC_wf (s) : (leafC S l t n s).Wf S := .join (forall_mem_cons.2 ⟨by
    have d {l : List (Safe.Call W4)} (h : Tg l) : ∀ x ∈ l, x.1 < 64 ∨ 128 ≤ x.1 ∧ x.1 < 512 := fun y m => by have := h y m; unfold ledgerTag at this; omega
    refine ⟨d (Tg_app.2 ⟨by tg, Tg_app.2 ⟨by unfold cardC; tg, by unfold polQ treeC ndC; tg⟩⟩), nofun, nofun, forall_mem_append.2 ⟨?_, nofun⟩⟩; simp [Call.form, ln, Cs.list, Ac.calls, hN, W4.ofNat_toNat],
  forall_mem_singleton.2 ⟨forall_mem_singleton.2 (by decide : DomainTagNumber.tk < 64 ∨ 128 ≤ DomainTagNumber.tk ∧ DomainTagNumber.tk < 512), nofun, nofun, forall_mem_singleton.2 rfl⟩⟩)
theorem leaf_far {a s s'} (g : Good S a) (P : Pre S) (b : t < 2 ^ 64) (p : (leafC S l t n s).Sub a) (q : (leafC S l t n s').Sub a)
    (e : (lfK S l s).1 = (lfK S l s').1 ∨ (lfK S l s).2 = (lfK S l s').2 ∨ lkK S l t n s = lkK S l t n s') : s = s' := by
  have p1 := p.of_join (.head _); have q1 := q.of_join (.head _); have p2 := p.of_join (.tail _ (.head _)); have q2 := q.of_join (.tail _ (.head _)); rcases e with e | e | e
  · exact (seed_eq g P p1 q1 (leaf_eq g P p1 q1 e)).1
  · exact (seed_eq g P p1 q1 (Call.ask.inj (g.same _ (mem_append_right _ (p2.X (.head _))) _ (mem_append_right _ (q2.X (.head _))) _ rfl rfl (congrArg some (cons.inj (g.nc.args (p2.D (.head _)) (q2.D (.head _)) e).2).1.symm))).1).1
  · replace e : (acF l t n s).lk S = (acF l t n s').lk S := by simp only [Ac.lk, Ac.lb, acF, UInt64.toNat_ofNat', Nat.mod_eq_of_lt b]; exact e
    have k : Call.lkg _ _ = Call.lkg _ _ := g.same _ (inX p1 (.tail _ (.tail _ (.head _)))) _ (inX q1 (.tail _ (.tail _ (.head _)))) _ rfl lk_val (e ▸ lk_val)
    have k := congrArg W4.toNat (Call.lkg.inj k).1; rw [W4.toNat_ofNat hN_lt, W4.toNat_ofNat hN_lt] at k
    have c (z : Ac) : ∀ u ∈ [z.s.toNat, z.lb S, 1, 0], u < 2 ^ 256 := by simp [W4.toNat_lt, lab, hN_lt, -Nat.reducePow]
    exact W4.toNat_inj (cons.inj ((ln_inj g (inX p1 (by simp [Ac.calls])) (inX q1 (by simp [Ac.calls])) k).2 (c _) (c _))).1
theorem at_idx {α β γ} [BEq β] [LawfulBEq β] {f : α → β} (g : α → γ) {o : List α} {m} (u : m ∈ o) (i : ∀ x ∈ o, f x = f m → x = m) : (o.map g)[(o.map f).idxOf (f m)]? = some (g m) := by
  have j := idxOf_lt_length_of_mem (mem_map_of_mem (f := f) u); have e := getElem_idxOf j; rw [getElem_map] at e; rw [getElem?_map, getElem?_eq_getElem (by simpa using j), i _ (getElem_mem _) e]; rfl
theorem rising_of {o : Ops W4} : ∀ {l}, Pairwise (o.lt · · = true) l → ChainCircuits.rising o l = true
  | [], _ | [_], _ => rfl | _ :: _ :: _, .cons h p => Bool.and_eq_true_iff.2 ⟨h _ (.head _), rising_of p⟩
variable {F} (O : DOk (S := S) F) {occ s br} (tb : S.T.at? br = some S.b0) (ft : (net S).fits l t n = true) (tn : t ≤ n)
include O tb ft tn
theorem d_leaf : ∃ g, (dv S occ s (br, .leaf l [1, t, 0, 0, n])).filter (·.1.fit) = some (g, .words [(lfK S l s).1, (lfK S l s).2, .ofNat (lkK S l t n s)]) ∧ read S (g, []) = some (.part l) := by
  simp only [net, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ft; have w (x : W4) : x.toNat < 256 ^ 32 := x.toNat_lt; have k : laneKey S.net s.toNat .z l [1, t, 0, 0, n] < 256 ^ 32 := O.pk ..
  refine ⟨_, Option.filter_eq_some_iff.2 ⟨Option.bind_eq_some_iff.2 ⟨_, Option.filter_eq_some_iff.2 ⟨tb, by simp [Ask.alg, Ask.lq, Ask.card, ft]⟩, if_pos (by simp; omega)⟩, ?_⟩, rfl⟩
  simp [Screen.fit, Screen.rows, -Nat.reducePow, w, k]; decide
variable {R : Roster W4} (e1 : R.label = l) (e2 : R.t = .ofNat t)
include e1 e2
theorem d_share (m : lfK S l s ∈ R.ks) : ∃ g, (dv S occ s (br, .share R)).filter (·.1.fit) = some (g, .words [myShare S.o (sd S s) R]) ∧ read S (g, []) = some (.part l) := by
  simp only [net, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ft; have w (x : W4) : x.toNat < 256 ^ 32 := x.toNat_lt; subst e1
  refine ⟨_, Option.filter_eq_some_iff.2 ⟨Option.bind_eq_some_iff.2 ⟨_, Option.filter_eq_some_iff.2 ⟨tb, by simp [Ask.alg, Ask.lq, Ask.card, ft]⟩,
    if_pos (Bool.and_eq_true_iff.2 ⟨decide_eq_true (by rw [e2, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat']; simp; omega), contains_iff_mem.2 m⟩)⟩, ?_⟩, rfl⟩
  simp [Screen.fit, Screen.rows, -Nat.reducePow, w]; decide
/-- o: the seeds in the roster's order -/
theorem d_join {o : List W4} {zk} (ln : o.length = n) (m : s ∈ o) (nd : o.Nodup) (up : o.Pairwise fun a b => S.o.lt (lfK S l b).1 (lfK S l a).1 = false) (ks : R.ks = o.map (lfK S l)) (cs : R.cs = o.map fun x => myShare S.o (sd S x) R)
    (far : ∀ a ∈ o, ∀ b ∈ o, (lfK S l a).1 = (lfK S l b).1 ∨ (lfK S l a).2 = (lfK S l b).2 ∨ lkK S l t n a = lkK S l t n b → a = b) (z : R.lz = .z ∨ zk = o.map (lkK S l t n) ∧ R.lz = Text.lz S.net ⟨1, t, 0, 0, zk⟩) :
    let k := R.card S.o (KL S) S.b0.d (sd S s); DevicePress.Made S.net (fun _ => KL S) s.toNat S.o S.b0 k ∧
    ∃ g, (dv S occ s (br, .join R (some ⟨1, t, 0, 0, zk⟩))).filter (·.1.fit) = some (g, .card (k, k.tag S.o S.b0.d (sd S s))) ∧ read S (g, []) = some (.enrol l (k.avk S.o S.b0.d (sd S s)) t n) := by
  simp only [net, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, all_eq_true] at ft; have w (x : W4) : x.toNat < 256 ^ 32 := x.toNat_lt; subst e1; obtain ⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩ := ft
  have tt : R.t.toNat = t := by rw [e2, UInt64.toNat_ofNat']; omega
  have t2 : 2 ≤ R.t := UInt64.le_iff_toNat_le.2 (tt ▸ f2); have kn : R.ks.length = n := by rw [ks, length_map, ln]
  have ix {γ} (g : W4 → γ) : (o.map g)[R.ks.idxOf (lfK S R.label s)]? = some (g s) := ks ▸ at_idx (f := lfK S R.label) g m fun x u e => far x u s m (.inl (congrArg Prod.fst e))
  have pl := (List.getElem?_eq_some_iff.1 (ix id)).1; rw [length_map] at pl
  refine ⟨⟨(if_pos ⟨show R.ks.length < _ by omega, show R.ks.idxOf (lfK S R.label s) < _ by omega⟩).trans ((if_pos t2).trans f1), rfl, nofun⟩, _, Option.filter_eq_some_iff.2 ⟨Option.bind_eq_some_iff.2 ⟨_, Option.filter_eq_some_iff.2 ⟨tb, by simp [Ask.alg, Ask.lq, Ask.card, f1]⟩,
    Option.map_eq_some_iff.2 ⟨_, Option.bind_eq_some_iff.2 ⟨_, tb, (if_pos t2).trans ((if_pos ?_).trans (if_pos ?_))⟩, rfl⟩⟩, ?_⟩, ?_⟩
  · rw [O.z]; rcases z with z | ⟨rfl, z⟩; simp [z]
    have b : (Text.less ⟨1, t, 0, 0, o.map (lkK S R.label t n)⟩ ++ o.map (lkK S R.label t n)).all (· < 2 ^ 256) = true := by
      simp only [Text.less, length_map, all_eq_true, decide_eq_true_eq, forall_mem_append, forall_mem_cons, forall_mem_map]; exact ⟨⟨by omega, by omega, by omega, by omega, by omega, nofun⟩, fun _ _ => O.pk ..⟩
    refine Bool.or_eq_true_iff.2 (.inr ?_); simp only [Option.any_some, lzRead, lzOk, Text.wf, O.ok.lane.2.1, O.ok.lane.2.2.2, hB, b, z, Text.lz, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, tt, kn, length_map, ln]
    exact ⟨rfl, ⟨⟨⟨trivial, trivial⟩, by decide⟩, by omega⟩, ⟨⟨⟨⟨rfl, trivial⟩, Nat.zero_le _⟩, trivial⟩, pairwise_map.2 (nd.imp_of_mem fun u v h e => h (far _ u _ v (.inr (.inr e))))⟩, (ix _).trans (by rw [Text.less, length_map, ln]; rfl)⟩
  · have r : t ≤ S.T.dev.foldr (min ·.tmax) (2 ^ S.b0.d) := by
      rw [Table.dev]; generalize S.T.rows = r at f5; induction r with | nil => exact Nat.le_trans tn f4 | cons b r i => exact Nat.le_min.2 ⟨f5 b (.head _), i fun x u => f5 x (.tail _ u)⟩
    simp only [Roster.cks, all_cons, all_nil, S.b0.on, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, tt, kn, and_true]
    refine ⟨⟨⟨⟨⟨⟨UInt64.lt_iff_toNat_lt.2 (by rw [tt]; exact Nat.lt_of_lt_of_le (by decide) f2), by omega⟩, r⟩, tn⟩, f4⟩, by rw [cs, length_map, ln]⟩, ⟨rising_of ?_, ?_⟩, by rw [cs]; exact ix _⟩ <;> rw [ks, map_map]
    · refine pairwise_map.2 ((up.and nd).imp_of_mem fun u v h => ?_); have := fun e => h.2 (far _ u _ v (.inl (W4.toNat_inj e))); have h := h.1; simp only [O.ok.num.2, W4.lt_iff, Function.comp, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢; exact Nat.lt_of_le_of_ne (Nat.not_lt.1 h) this
    · exact pairwise_map.2 (nd.imp_of_mem fun u v h e => h (far _ u _ v (.inr (.inl e))))
  · simp [Screen.fit, Screen.rows, -Nat.reducePow, w]; decide
  · refine (if_pos ?_).trans (by rw [← tt, ← kn]; rfl); dsimp only [drop, Roster.card]; rw [O.z, tt, kn]; split; rfl
    obtain ⟨rfl, -⟩ := z.resolve_left ‹_›; simp [plain, Text.less, ln]
end LedgerRules.HushGames.OnceLinks
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames LedgerRules.HushGames.OnceLinks List
variable (cf : Conf) (X : Xt) (G : HushGames.Env (netW cf X)) (γ : Grp (netW cf X))
attribute [local irreducible] FixedLane.prim
def seedAt (m : Nat) : W := (γ.mem[m]?.join.bind (G.seeds[·]?)).getD .z
def lfAt (m : Nat) : Pt := let s := seedAt cf X G γ m; let y := lfK (setup cf X) γ.label s; ⟨y.1, y.2, lkK (setup cf X) γ.label γ.t γ.mem.length s⟩
def r1At : Ro := (ros1 (cf.for γ.gp 0) ((range γ.mem.length).map (lfAt cf X G γ))).getD ⟨[], [], [], []⟩
def shAt (m : Nat) : Pt := ⟨myShare cf.d.o (sd (setup cf X) (seedAt cf X G γ m)) ((r1At cf X G γ).r (cf.for γ.gp 0)), .z, 0⟩
def foundC : Cs := .join (G.grps.flatMap fun γ => G.seeds.map (leafC (setup cf X) γ.label γ.t γ.mem.length))
variable {cf X G γ} {st : Bool} {F} (O : DOk (S := setup cf X) F) (dq : cf.dq = X.b0.d) (off : ∀ k, cf.d.P.off k = false) {U : Univ (linkK cf X st).prog}
theorem dvE {g s br a} : dev (cf.for g 0) (sdK cf X s) br a = (dv (setup cf X) (occ (cf.for g 0) (sdK cf X s) []) s (br, a)).filter (·.1.fit) := rfl
theorem r1_spec {f : Nat → Pt} {n R} (lt : cf.d.o.lt = W4.lt) (h : ros1 cf ((range n).map f) = some R) : R.ord ~ range n ∧ R.ord.Pairwise (fun a b => cf.d.o.lt (f b).a (f a).a = false) ∧ R.ks = R.ord.map (fun i => ((f i).a, (f i).b)) ∧ (R.zk = [] ∨ R.zk = R.ord.map (f · |>.z)) := by
  rw [← Option.some.inj h]; simp only [map_map, pairwise_map]
  have s := pairwise_mergeSort (le := fun a b : Pt × Nat => !cf.d.o.lt b.1.a a.1.a) (by simp only [lt, W4.lt_iff]; intro a b c; simp; omega) (by simp only [lt, W4.lt_iff]; intro a b; simp; omega) ((range n).map f).zipIdx
  have p := mergeSort_perm ((range n).map f).zipIdx fun a b => !cf.d.o.lt b.1.a a.1.a; generalize mergeSort _ _ = L at s p
  have e x (m : x ∈ L) : x.1 = f x.2 := by have := mem_zipIdx_iff_getElem?.1 (p.subset m); simp only [getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff, getElem_range] at this; obtain ⟨_, ⟨_, rfl⟩, h⟩ := this; exact h.symm
  refine ⟨(p.map _).trans (.of_eq (by rw [zipIdx_map_snd, length_map, length_range, range_eq_range'])), s.imp_of_mem fun u v h => by rw [← e _ u, ← e _ v]; exact (Bool.not_eq_true' _).mp h, map_congr_left fun x m => by rw [e x m]; rfl, ?_⟩
  split; exact .inr (map_congr_left fun x m => by rw [e x m]; rfl); exact .inl rfl
def lawFd (dq : cf.dq = X.b0.d) {a} (g : OnceLinks.Good (setup cf X) a) (sb : (foundC cf X G).Sub a) (w : G.wf = true) (mg : γ ∈ G.grps) (bad : γ.bad = 0) : ConsentProgram.LawFd (linkK cf X st) U G γ :=
  have wf : γ.hon.Nodup ∧ (∀ p ∈ γ.hon, p < G.seeds.length) ∧ γ.t ≤ γ.mem.length ∧ (netW cf X).fits γ.label γ.t γ.mem.length = true := by
    simp only [HushGames.Env.wf, Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at w; have := w.2 γ mg; exact ⟨this.1.1.1.1.1, this.1.1.1.1.2, this.1.1.2, by simpa using this.2⟩
  have sa {m p s} (u : γ.mem[m]? = some (some p)) (v : s ∈ G.seeds[p]?) : s = seedAt cf X G γ m := by rw [seedAt, u]; exact (congrArg (·.getD .z) v).symm
  have ⟨r0, r1, r2, r3⟩ := r1_spec (cf := cf.for γ.gp 0) (f := lfAt cf X G γ) (n := γ.mem.length) (R := r1At cf X G γ) O.ok.num.2 rfl
  have io {m p} (u : γ.mem[m]? = some (some p)) : m ∈ (r1At cf X G γ).ord := r0.symm.subset (mem_range.2 (List.getElem?_eq_some_iff.1 u).1)
  { lf := lfAt cf X G γ, sh := shAt cf X G γ, R1 := r1At cf X G γ, r1 := fun _ => rfl
    leaf := fun {m p} u => ⟨[], fun _ v _ => by
      cases sa u v; obtain ⟨y, p, q⟩ := d_leaf O (occ := occ (cf.for γ.gp 0) (sdK cf X (seedAt cf X G γ m)) []) (s := seedAt cf X G γ m) (at0 O γ.gp) wf.2.2.2 wf.2.2.1
      have D : dLeaf (cf.for γ.gp 0) (sdK cf X (seedAt cf X G γ m)) = some ((y, []), lfAt cf X G γ m) := by
        rw [dLeaf, dvE, ltx, TransparentLane.Text.less, length_replicate]; exact (congrArg (·.bind mkPt) p).trans (congrArg (fun z => some (_, Pt.mk _ _ z)) (W4.toNat_ofNat (O.pk ..)))
      exact ⟨_, congrArg (Option.map _) D, q⟩⟩
    share := fun {m p} u => ⟨[], fun _ v _ => by
      cases sa u v; obtain ⟨y, p, q⟩ := d_share O (s := seedAt cf X G γ m) (R := (r1At cf X G γ).r (cf.for γ.gp 0)) (at0 O γ.gp) wf.2.2.2 wf.2.2.1 rfl rfl (r2 ▸ mem_map_of_mem (io u) : _ ∈ (r1At cf X G γ).ks)
      exact ⟨_, congrArg (Option.map _) (Option.bind_eq_some_iff.2 ⟨_, dvE.trans p, rfl⟩ : dShare _ _ _ = some ((y, []), _)), q⟩⟩
    enrol := fun {m p} u => by
      have ft := wf.2.2.2; simp only [OnceLinks.net, Bool.and_eq_true, decide_eq_true_eq] at ft; have t64 : γ.t < 2 ^ 64 := by omega
      have hs i (v : i ∈ (r1At cf X G γ).ord) : ∃ q, γ.mem[i]? = some (some q) ∧ G.seeds[q]? = some (seedAt cf X G γ i) := by
        have l := mem_range.1 (r0.subset v); cases e : γ.mem[i]; exact absurd (e ▸ getElem_mem l) (count_eq_zero.1 bad)
        have e := List.getElem?_eq_some_iff.2 ⟨l, e⟩; have k := getElem?_eq_getElem (wf.2.1 _ (mem_filterMap.2 ⟨_, mem_of_getElem? e, rfl⟩)); exact ⟨_, e, sa e k ▸ k⟩
      have mn : γ.mem.Nodup := (pairwise_filterMap.1 wf.1).imp_of_mem fun {x y} u _ h e => by cases x; exact count_eq_zero.1 bad u; exact h _ rfl _ e.symm rfl
      have cl i v := let ⟨_, _, h⟩ := hs i v; sb.of_join (mem_flatMap.2 ⟨γ, mg, mem_map_of_mem (mem_of_getElem? h)⟩)
      let R := ros2 (r1At cf X G γ) ((range γ.mem.length).map (shAt cf X G γ)); have tx : R.tx (cf.for γ.gp 0) = ⟨1, γ.t, 0, 0, R.zk⟩ := congrArg (ltx · R.zk) (Nat.mod_eq_of_lt t64)
      obtain ⟨mk, y, d1, d2⟩ := d_join O (occ := occ (cf.for γ.gp 0) (sdK cf X (seedAt cf X G γ m)) []) (R := R.r (cf.for γ.gp 0)) (zk := R.zk) (at0 O γ.gp) wf.2.2.2 wf.2.2.1 rfl rfl ((length_map ..).trans (r0.length_eq.trans length_range)) (mem_map_of_mem (f := seedAt cf X G γ) (io u))
        (pairwise_map.2 ((r0.symm.nodup nodup_range).imp_of_mem fun u v h e => by
          obtain ⟨_, a1, a2⟩ := hs _ u; obtain ⟨_, b1, b2⟩ := hs _ v; cases seed_p w a2 (e ▸ b2); exact h ((getElem?_inj (List.getElem?_eq_some_iff.1 a1).1 mn).1 (a1.trans b1.symm))))
        (pairwise_map.2 r1) (by rw [map_map]; exact r2) (by rw [map_map]; exact map_congr_left fun i v => by rw [getElem?_map, getElem?_range (mem_range.1 (r0.subset v))]; rfl)
        (forall_mem_map.2 fun i u => forall_mem_map.2 fun j v => leaf_far g O.pre t64 (cl i u) (cl j v))
        (by cases e : R.zk.isEmpty; exact .inr ⟨(by rw [map_map]; exact r3.resolve_left fun h => by rw [show R.zk = [] from h] at e; cases e), by rw [← tx]; exact if_neg (by simp [e])⟩; exact .inl (if_pos e))
      obtain ⟨⟨z, r⟩, v⟩ := Option.isSome_iff_exists.1 (SingleDevice.ans_show (c := FixedLane.cz) (occ := occ (cf.for γ.gp 0) (sdK cf X (seedAt cf X G γ m)) []) (at0 O γ.gp) mk rfl (by simp [DefaultFormat.lim, Roster.card])).1
      obtain ⟨_, _, _, rfl⟩ : ∃ a w t, r = .words (a :: w :: t) := by
        obtain ⟨_, -, v⟩ := Option.bind_eq_some_iff.1 (Option.filter_eq_some_iff.1 v).1; exact ⟨_, _, _, (Prod.mk.inj (Option.some.inj (Option.ite_none_right_eq_some.1 v).2)).2.symm⟩
      obtain ⟨kk, j⟩ := mkCd_of (c := cf.for γ.gp 0) (s := sdK cf X (seedAt cf X G γ m)) (ks := R.ks) (zk := R.lk (cf.for γ.gp 0)) v
      have D : dEnrol (cf.for γ.gp 0) (sdK cf X (seedAt cf X G γ m)) R = some _ := Option.bind_eq_some_iff.2 ⟨_, by rw [dvE, tx]; exact d1, j y⟩
      exact ⟨_, [], fun _ v _ => by cases sa u v; exact ⟨_, congrArg (Option.map _) D, d2⟩, fun _ => enrol_fits (cf := cf.for γ.gp 0) (dqs O dq _) t64 ((congrArg length r2).trans ((length_map ..).trans (r0.length_eq.trans length_range))) D⟩
    lab := fun {p g q a t n y} h => by
      have k := lawK_kind O off h; cases q <;> try exact k.elim
      refine ⟨⟨_, rfl⟩, fun x u => ?_⟩; cases u; obtain ⟨-, _, -, _, _, -, d, e⟩ := h.1; obtain ⟨_, v, -⟩ := (specK off).dev d; obtain ⟨_, -, -, -, i⟩ := SingleDevice.inv v
      replace e := read_inv e; simp [OnceLinks.Rd, (Prod.mk.inj i).1, banner] at e; exact e.2.1 }
include O dq off in
theorem lawFd_gives : Gives (fun G _ => foundC cf X G) fun G U => ∀ γ ∈ G.grps, γ.bad = 0 → Nonempty (ConsentProgram.LawFd (linkK cf X st) U G γ) :=
  ⟨fun _ _ => .join (forall_mem_flatMap.2 fun _ _ => forall_mem_map.2 fun s _ => leafC_wf s), fun _ _ _ w s g _ m b => ⟨lawFd O off dq g s w m b⟩⟩
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.lawFd_gives
