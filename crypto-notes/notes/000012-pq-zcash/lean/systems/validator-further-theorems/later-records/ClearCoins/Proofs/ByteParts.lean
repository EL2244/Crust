import ClearCoins.Proofs.ChainBalance
import ClearCoins.Proofs.SameColumns
import ClearCoins.Proofs.CleanKeySeat
import Authority.AuthorityProofs.ValidatorParts
import Authority.AuthorityProofs.Via
/-! PartsI for the validator on bytes. -/
open Classical
set_option linter.deprecated false
namespace ByteValidator
open SealFront SealLevels _root_.ByteValidator.Core
attribute [local irreducible] Tables.gw ApTab.words GW.w5 ApW.a5 Tables.keep Tables.pre Tables.okW Tables.ok Tables.census Tables.censusFacts Prog.wf PFile.agree
  CodeLoaders.tables Kit0.lib Kit0.tabB ApTab.can ApTab.test PFile.selfTest PFile.selfTestA
theorem ex_two {α β : Type} {A B C D E F : α → β → Prop} : (∃ a b, A a b ∧ B a b ∧ C a b ∧ D a b ∧ E a b ∧ F a b) →
    (∃ a b, A a b ∧ B a b ∧ C a b ∧ D a b ∧ E a b) ∧ ∃ a b, A a b ∧ B a b ∧ D a b ∧ F a b :=
  fun ⟨a, b, x, y, z, u, v, w⟩ => ⟨⟨a, b, x, y, z, u, v⟩, a, b, x, y, u, w⟩
theorem partsI : Nonempty (PartsI mkZ) := by
  obtain ⟨I, i0, i1, i2, i3⟩ := SealLevels.frame (stepTuple (Kt := {k : Kit0 // k.Ok ∧ (k.files ⟨#[]⟩ []).Good}) (fun k => k.1.fdOf k.1.f0T) (·.1.aty)
    (fun k => (k.1.files ⟨#[]⟩ []).nco) fun {_ k k'} b e => Subtype.ext (kit_inj b k.2.1 k'.2.1 e))
    (fun x => theM.ver (x.1.1.files ⟨#[]⟩ []) x.2.1) fun x => proves x.1.2.2 x.2.1 x.2.2
  suffices h : ∀ c (f : Raws) r g bs R, theU.run c f r g bs = some R → _ ∧ _ by
    refine ⟨⟨⟨leaf0, pcOf, achk, akeep, fun hm rt f => ?_, fun s => (ApprovalWords.places_ok s).imp_right And.right, I, i0, i1, i2,
      fun _ (f : Raws) => ∀ fl ∈ f.load.k0 :: f.load.ks, fl.Good, kits_few, fun c f r g bs R e => (h c f r g bs R e).1⟩, fun c f r g bs R e => by dsimp only; exact (h c f r g bs R e).2⟩⟩
    by_cases h : 112 ≤ rt.length ∧ (ApTab.can hm).test hm
    · exact ((apI h.2).know rt f h.1).mono fun _ _ x ck pk => x ck.2.2 (pk.trans_le (TapeTheorems.Law.P_mono _ fun _ y p m => y p m _))
    · exact safe_any (by unfold mA; positivity) (fun _ _ ck => absurd ⟨ck.1, ck.2.1⟩ h) _ _ _
  intro c f r g bs R e
  refine ex_two ?_
  obtain ⟨D, R0, ck, e0, rfl⟩ := run_in e
  obtain ⟨ok, s, ks, t, -, os, a1, a2, a3, a4, a5⟩ := run_ok e0
  obtain ⟨n13, ok⟩ := Bool.and_eq_true_iff.1 ok
  have n13 : (f.bs.map (·.files)).length < 2 ^ 12 := (of_decide_eq_true n13).1
  rw [List.length_map] at n13
  replace ok := fun {i : ℕ} {b} (e : (f.b0 :: f.bs)[i]? = some b) => ok_on (List.all_eq_true.1 ok _ (List.mem_map_of_mem (f := (·.files)) (List.mem_of_getElem? e)))
  obtain ⟨⟨ch, pa, cok, va⟩, b2⟩ := ledgerV_ok c f.load.net g bs s ks t
  have bd : ∀ o ∈ os, ∀ x ∈ o.xs, Bound c f.load.net g x := fun o m x w => by
    obtain ⟨y, u, w⟩ := (a2 o m).2.1 x w
    obtain ⟨k, u, v⟩ := List.mem_flatMap.1 u
    exact b2 k u y v x w
  have key : ∀ o ∈ os, ∃ κ : Ty, ((brOf o.xs < 2 ^ 16 ∧ stepOf o.xs < 2) ∧ ∃ b, (f.b0 :: f.bs)[brOf o.xs]? = some b ∧ stepOf o.xs ≤ b.files.x.two.toNat) ∧
      (f.load.of o.xs).tb = tyT κ ∧ κ.1.take 31 = c.pid ∧ ∀ x ∈ o.xs,
      TyOf g κ x.ty ((D.getD (brOf o.xs) []).getD (stepOf o.xs + 1) []) ∧ x.norm = leaf0.so κ x.ty x.pre x.recs x.nx x.nr x.g := fun o m => by
    obtain ⟨st, no, z⟩ := (a2 o m).1
    have z := (CallFormat.octet_is z).2
    rw [Nets.of, brOf, stepOf]
    generalize o.xs.headD default = y at z
    obtain ⟨_, _, -, -, -, ey⟩ := bd o m y z.mem
    have w : ∀ x ∈ o.xs, (x.K, x.ty) = (f.load.net.steps.getD y.br []).getD y.step (0, []) := fun x u => by
      obtain ⟨_, _, -, -, -, ex⟩ := bd o m x u
      obtain ⟨j, l, rfl⟩ := List.getElem_of_mem u
      rw [congrArg Stmt.br ey, congrArg Stmt.step ey, congrArg Stmt.K ex, congrArg Stmt.ty ex, (z.each j l).1.1]; rfl
    have l := z.lens.1.1
    rw [show y.ty = _ from congrArg Prod.snd (w y z.mem)] at l
    simp only [Raws.load, List.getD_eq_getElem?_getD, List.getElem?_map] at w l
    cases e1 : (f.b0 :: f.bs)[y.br]? with
    | none => simp [e1] at l
    | some b =>
    simp only [e1, Option.map_some, Option.getD_some, Br0.steps, List.getElem?_map, List.getElem?_zipIdx] at w l
    cases e2 : b.Ks[y.step]? with
    | none => simp [e2] at l
    | some K =>
    simp only [e2, Option.map_some, Option.getD_some, Nat.zero_add, Prod.mk.injEq] at w
    obtain ⟨⟨c1, c2, E⟩, -, -, c3⟩ := check_ok ck e1
    have u1 := (List.getElem?_eq_some_iff.1 e1).1
    have u2 := (List.getElem?_eq_some_iff.1 e2).1
    have u3 := c1.1.2.1
    have u4 := c1.2.1
    simp only [List.map_cons, List.cons.injEq, List.length_cons] at u1 u4
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := ty_spec (b := b) cok.1 u4.2.2.1 cok E ((w y z.mem).1 ▸ z.fits.1.1)
    refine ⟨(b.tyS c K, toS (b.k.tabB y.step)), ⟨by omega, b, rfl, by rw [Br0.files, Kit0.files, (lib_eq _).2]; by_cases h : b.k.ns = 2 <;> simp only [h, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false] <;> omega⟩,
       by rw [kit_eq e1, tb_eq (by omega) u3], t2, fun x u => ⟨(w x u).2 ▸ c3 _ _ e2 t1, ?_⟩⟩
    obtain ⟨_, _, -, -, -, ex⟩ := bd o m x u
    show _ = Stmt.norm _
    dsimp only at t3 t4 t5 t6 ⊢
    rw [t2, t3, t4, t5, t6, ← (w x u).1]
    exact (congrArg (fun z : Stmt => Stmt.norm {z with K := x.K, ty := x.ty}) ex :)
  choose! κ k1 k2 k3 k4 using key
  have ap : ∀ o ∈ os, ∀ j < o.xs.length, ∀ a, o.xs[j]!.g < o.xs[j]!.R → apx g (f.load.kit (brOf o.xs)).aty o.xs[j]! = some a → ∃ a' : Ap0, a'.toApx = a ∧
      a.x = o.xs[j]! ∧ a'.Der g ∧ (a.tag (brOf o.xs)).wider D 0 [] = a'.pub ∧ sl a'.κ 76 144 = f.b0.k.hm := fun o m j l a p e => by
    obtain ⟨-, -, -, _, it, -⟩ := a4 o m j l
    obtain ⟨n, b, e1, -⟩ := k1 o m
    obtain ⟨⟨c1, -⟩, -, ⟨c2, -⟩, -⟩ := check_ok ck e1
    have u := c1.2.1
    simp only [List.map_cons, List.cons.injEq] at u
    rw [kit_eq e1] at e it
    have x := (CallFormat.apx_spec e).1
    refine ⟨⟨a, b.k.aty, b.atS c, (D.getD (brOf o.xs) []).getD 0 []⟩, rfl, x, ⟨x ▸ (it.wf u.2.2.2.2.1 p).2, x ▸ e, c2⟩, ?_, (hm_eq ck e1) ▸ ?_⟩
    · simp only [Octet.wider, Apx.tag, Ap0.pub, Apx.pub, List.map_map, List.take_of_length_le (le_len 2 _).le, val_le, Nat.mod_eq_of_lt (show _ < 256 ^ 2 from n.1)]; rfl
    · rw [sl, Br0.atS, List.drop_left' (by simp [zf_len (cok.1.trans_le (by decide : 31 ≤ 32))]), List.take_left' u.2.1]
  refine ⟨ch, os.map fun o => ⟨o, κ o, (D.getD (brOf o.xs) []).getD (stepOf o.xs + 1) [], o.ctx f.load⟩, ⟨pa, ?_⟩, ?_, fun p m => ?_,
    fun n g0 i u v sd S hS => List.forall_mem_map.2 fun o m j l => ?_, ?_⟩
  · simp only [Report.wider, a1, List.map_map]
    refine List.map_congr_left fun o m => ?_
    simp only [Function.comp, Octet.wider, Leaf0.pub, Oc.pub, List.map_map, Oc.ctx, keep_at (k1 o m).1]; rfl
  · refine List.forall_mem_map.2 fun o m => ⟨⟨(a2 o m).1, fun x w => ⟨(k4 o m x w).1, ?_⟩, fun i l => ?_⟩, ?_⟩
    · obtain ⟨p, q, d1, d2, d3, -⟩ := bd o m x w
      exact ⟨p, q, d1, (k3 o m).symm ▸ d2, d3, (k4 o m x w).2⟩
    · show Tables.okA _ _ _
      rw [← k2 o m]; exact (a2 o m).2.2 i l
    · show ((f.load.kit (val ((o.ctx f.load).take 2))).at (val (((o.ctx f.load).drop 2).take 1))).tb.keep (((o.ctx f.load).drop 2).drop 1) = _
      simp only [Oc.ctx, keep_at (k1 o m).1]
      exact congrArg (fun T : Tables => T.keep (T.co6 o.six)) (k2 o m)
  · obtain ⟨p', m', rfl⟩ := List.mem_map.1 m
    obtain ⟨o, w, x, t, a, p, e, rfl⟩ := a5 p' m'
    obtain ⟨j, l, rfl⟩ := List.getElem_of_mem t
    rw [← getElem!_pos o.xs j l] at p e
    exact (ap o w j l a p e).imp fun _ y => ⟨y.2.2.1, y.2.2.2.1⟩
  · obtain ⟨z, z1, am, t, it, fi⟩ := a4 o m j l
    obtain ⟨-, b, e1, -⟩ := k1 o m
    obtain ⟨⟨c1, -⟩, ⟨d, c2, c3⟩, -⟩ := check_ok ck e1
    have gd := sd _ (List.mem_map_of_mem (f := (·.files)) (List.mem_of_getElem? e1))
    have tb := k2 o m
    have ap := ap o m j l
    rw [Nets.of] at tb
    rw [kit_eq e1] at am it fi tb ap
    obtain ⟨S', sh, s⟩ := fi _ (Fine.move (Q := fun S i => Shows (b.files.at i.st.step).tb b.files.x.ap.hm S i)
      ((i3 n g0 i).imp_right fun y x sid s r ev => y ⟨⟨_, c1, gd⟩, x⟩ sid s r ⟨d, gr_eq u ▸ c3, c2 ▸ ev⟩) u v)
    replace s : ∀ x, S' x → S x := fun x y => hS x fun a d => ⟨z, z1, (read_same (V := theV) (V' := theU) rfl rfl rfl ▸ s x y a d :)⟩
    obtain ⟨fo, p1, p2, p3⟩ := it.ok
    obtain ⟨o1, o2⟩ := it.co
    rw [p1, show b.files.x.ap.hm = f.b0.k.hm from (lib_eq _).1.trans (hm_eq ck e1)] at sh
    rw [tb] at sh p2 o1 o2
    obtain ⟨y, ⟨q1, q2, q3, q4⟩, q5⟩ := sh
    rw [o1] at q2 q3
    refine ⟨y, ⟨p3 ▸ q1.move s o2.symm (it.dg _), ?_, fun p w => q3 p (o2 ▸ w), ?_⟩, fun p => ?_⟩
    · show (Stmt.Fits o.xs[j]!.cut.norm ∧ Stmt.K o.xs[j]!.cut = _) ∧ chk0 _ o.xs[j]!.cut.norm _ _ _ _
      rw [← it.st]
      refine ⟨⟨⟨fo.1.1, ?_, fo.1.2.2⟩, p2⟩, q2⟩
      have := fo.1.2.1
      simp only [List.map_cons, List.map_nil, List.cons.injEq] at this
      simp only [Stmt.norm, List.map_cons, List.map_nil, this, zero_len]
    · rw [it.st] at q4
      exact ⟨fun j w => (q4.1 j w).imp_left (s _), fun t j w => (q4.2 t j w).imp_left (s _), q4.3.imp_left (s _), q4.4.imp_left (s _)⟩
    · have e : t.pair := by rw [Item.pair, it.st]; exact decide_eq_true p
      obtain ⟨a, x, w⟩ := it.ac e
      obtain ⟨a', rfl, d1, d2, d3, d4⟩ := ap a p x
      have := (q5 e).mono s
      rw [it.st, ← w] at this
      exact ⟨a', ⟨d1, d2, d3 ▸ List.mem_map_of_mem (am _ p x), d4⟩, this⟩
  · have rel : ∀ (Kn K1 : Str → Prop) (App : Str → Str → Prop), (∀ o ∈ os, ∀ j < o.xs.length, ∃ c1 rt, leaf0.Tied K1 o.xs[j]! c1 ∧ leaf0.Has (κ o) Kn (leaf0.nm o.xs[j]!) c1 rt ∧
        (o.xs[j]!.g < o.xs[j]!.R → App o.xs[j]!.m (pcOf c1 rt))) → ∀ y ∈ ks.flatMap (·.ys), ∀ x ∈ y.st, ∃ q pc w s, Tie K1 x q ∧ RelSeat c Kn (fun k Y pc => pc = lk f.b0.k.hm k Y) x q pc w s ∧
        (x.g < x.R → App x.m pc) := fun Kn K1 App q y m x w => by
      obtain ⟨o, m, w'⟩ := a3 y m x w
      obtain ⟨_, _, -, -, -, ex⟩ := bd o m x w'
      obtain ⟨j, l, rfl⟩ := List.getElem_of_mem w'
      obtain ⟨c1, rt, t, r, a⟩ := q o m j l
      obtain ⟨-, b, e1, le⟩ := k1 o m
      have ts := (ok e1).2 _ le
      simp only [Files.tests, Bool.and_eq_true, on_ap] at ts
      obtain ⟨v, s, r⟩ := r f.b0.k.hm (by
        rw [← k2 o m, Nets.of, kit_eq e1, ← show b.files.x.ap.hm = f.b0.k.hm from (lib_eq _).1.trans (hm_eq ck e1)]; exact ts.1.1.1.2)
      rw [getElem!_pos o.xs j l] at t r a
      rw [show (leaf0.nm o.xs[j]).pid = c.pid from congrArg Stmt.pid ex] at r
      exact ⟨_, _, v, s, t, ⟨⟨r.1.1, r.1.2, r.1.3, r.1.4, r.1.5, r.1.6, r.1.7, r.1.8⟩, r.2, r.3, r.4, r.5, r.6, r.7, r.8, r.9, r.10, r.11⟩, a⟩
    refine ⟨fun N Kn K1 App p q pb n1 n2 => ?_, fun N Kn K0 K1 App p q u pb n1 n2 C x => ?_⟩
    swap
    · obtain ⟨_, af, -⟩ := Option.map_eq_some_iff.1 e0
      obtain ⟨-, -, l, el, f1, -⟩ := ClearSideFacts.own colsI bs af pa
      obtain ⟨-, _, pa', -, J, -⟩ := ExecLedger.all_ok t
      cases pa.symm.trans pa'
      obtain ⟨a, am, z, zm, hd, D2, h1, h2, h3, h4, h5⟩ := ClearSideFacts.rob (ExecLedger.no_of n2) cok p (ExecLedger.fresh (ExecLedger.no_of n2) _ J.purse.1.choose_spec.1 J.mv.2
        fun z m s v => (pb s (.inr (.chain (.inl (.move m v))))).2).1 el f1 (fun s y => (pb s (.inl y)).2) x
      obtain ⟨_, k, Y, _, a, b, d, -, e⟩ := ringI c ch _ N Kn K1 _ (fun m _ => App m) cok va p (rel Kn K1 App fun o m j l => (q _ (List.mem_map_of_mem m) j l).imp fun _ => .imp fun _ =>
        .imp_left fun t => ⟨fun j w => (t.1 j w).imp_left (u _), fun a j w => (t.2 a j w).imp_left (u _), t.3.imp_left (u _), t.4.imp_left (u _)⟩) (fun s y => pb s (.inr y)) n1 n2
        a am z zm hd D2 C h1 h2 (pb _ (.inl (h3 _ (.head _)))).1 (pb _ (.inl (h3 _ (.tail _ (.head _))))).1 (pb _ (.inl (h3 _ (.tail _ (.tail _ (.head _)))))).2 h4 h5
      exact ⟨_, k, Y, a, d, e ▸ b⟩
    replace rel := rel Kn K1 App fun o m => q _ (List.mem_map_of_mem m)
    obtain ⟨l1, l2⟩ := ledger c ch _ N.notes Kn K1 cok va p.1 (fun y m x w => let ⟨_, _, _, _, t, r, _⟩ := rel y m x w; ⟨_, _, t, r.1⟩) (fun s x => pb s (.chain (.inl x))) n1 n2
    obtain ⟨l3, l4⟩ := ledgerSeat c ch _ N Kn K1 _ (fun m _ => App m) cok va p rel pb n1 n2
    exact ⟨fun x => x.elim l1 (·.elim l2 l3), fun C x => let ⟨m, _, k, Y, _, a, b, d, _, e⟩ := l4 C x; ⟨m, k, Y, a, d, e ▸ b⟩⟩
def PartsI.via {W : Warden} {Y : Type} (f : Y → W.Files) (R : PartsI W) : PartsI (W.via f) :=
  ⟨R.toPartsZ.via f, fun c x => by rw [read_via]; exact R.glue2 c (f x)⟩
theorem evenU {c f r g bs} (h : theU.run c f r g bs ≠ none) : ∀ ch ∈ parse c bs, ch.Even := fun ch p => by
  obtain ⟨_, e⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨_, _, -, e, -⟩ := run_in e
  obtain ⟨_, e, -⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨-, -, _, -, -, x⟩ := ClearSideFacts.own colsI bs e p
  exact ClearSideFacts.even x
end ByteValidator
#print axioms ByteValidator.partsI
