import UnprovedHeights.Proofs.OtherGame
import UnprovedHeights.Proofs.AcceptingRun
import UnprovedHeights.Proofs.LedgerWitnesses
import Authority.AuthorityProofs.ValidatorParts
import Authority.AuthorityProofs.Plain
import Authority.AuthorityProofs.Link
import Authority.AuthorityProofs.Calls
import Validator.ValidatorProofs.Real
/-! PartsO, Few, Reals and the link for laxO. -/
open Classical
set_option linter.deprecated false
namespace ByteValidator
open SealFront SealLevels _root_.ByteValidator.Core
attribute [local irreducible] Tables.gw ApTab.words GW.w5 ApW.a5 Tables.keep Tables.pre Tables.okW Tables.ok Tables.census Tables.censusFacts Prog.wf PFile.agree
  CodeLoaders.tables Kit0.lib Kit0.tabB ApTab.can ApTab.test PFile.selfTest PFile.selfTestA
theorem RealCalls.laxO {g g' : Log} (A : ∀ p (j : Fin 512), RealCalls.Own g p → j < blocks p → (g p).map (· j) = (g' p).map (· j)) (c x r bs) : laxO c x r g bs = laxO c x r g' bs := by
  have a : octets g = octets g' := funext fun _ => congrArg (List.mapM · _) (funext fun _ => by simp only [octet, RealCalls.rnds_eq A])
  have b : ∀ fl : Files Lib, mkItem c fl g = mkItem c fl g' := fun _ => by funext; simp only [mkItem, RealCalls.ac_eq A]
  have b : ∀ fl : Files Lib, itemsOf c fl g = itemsOf c fl g' := fun _ => by funext; simp only [itemsOf, b]
  have d : ∀ fl, sealV theM fl g = sealV theM fl g' := fun _ => by funext; simp only [sealV, RealCalls.sid_eq A, XP.verify, RealCalls.run_eq A]
  have e : ∀ n ru, more c n ru g = more c n ru g' := fun _ _ => by funext; unfold more; rw [RealCalls.zid_eq A]
  have t : apx g = apx g' := by funext; simp only [apx, RealCalls.arnds_eq A]
  have f : ∀ nf, VS.either theM c nf g = VS.either theM c nf g' := fun _ => by funext; simp only [VS.either, VS.other, VS.step, proofs, a, b, d, e, t, (RealCalls.led_eq A _ _).1]
  simp only [ByteValidator.laxO, afterO, VS.init, f, RealCalls.check_eq A, (RealCalls.led_eq A _ ⟨[]⟩).2]
open Sq in
theorem Sq.laxO (c x r bs) : Tr (laxO c x r · bs) := bind (check' c _) fun _ => map _ (bind (ite (map _ (init' _)) (const _)) fun _ => (foldE (fun _ _ => by
  unfold VS.either; split
  exacts [bindE (constE _) fun _ => bindE (constE _) fun _ => bindE (orE' _ (step' _ _ _ _)) fun _ => bindE (more' _ _ _ _ _ _ _ _) fun _ => constE _,
    bindE (orE' _ (step' _ _ _ _)) fun _ => bindE (constE _) fun _ => bindE (more' _ _ _ _ _ _ _ _) fun _ => bindE (proofs' c _ _ _) fun _ => constE _]) _ _).1)
theorem realsO : Reals (theN.other laxO).1 := fun c x r bs => ⟨(Sq.laxO c x r bs).1, fun _ _ A => RealCalls.laxO (fun p j _ => A p j) ..⟩
theorem ownO (g g' : Log) (h : ∀ p, GhostCalls.Own g p → g p = g' p) (c x r bs) : laxO c x r g bs = laxO c x r g' bs := RealCalls.laxO (fun p _ o _ => by rw [h p o]) ..
theorem fewO : Few (theN.other laxO).1 := .same (V' := theU) rfl rfl rfl rfl fewU
variable (oi : OtherIn)
include oi
theorem linkO : Link (theN.other laxO) := link_of _ fun c x r g bs _ e =>
  let ⟨_, _, ⟨k, _⟩, _⟩ := oi _ _ _ _ _ _ e; let ⟨_, _, ⟨_, _, _, u, v, w⟩, _⟩ := check_ok k (i := 0) rfl; (congrArg (GhostCalls.Met g) w).mp (GhostCalls.met_of u (by decide) v)
theorem kitsO (c x) : let f := Raws.of x.2; Pr (fun r => (∃ g bs, laxO c x r g bs ≠ none) ∧ ¬ ∀ fl ∈ f.load.k0 :: f.load.ks, fl.Good) ≤ 1 / 2 ^ 110 := by
  intro f
  have k : ∀ r, (∃ g bs, laxO c x r g bs ≠ none) → f.load.ks.length < 2 ^ 12 ∧ ∀ fl ∈ f.load.k0 :: f.load.ks, theM.ok c fl r := fun r ⟨g, bs, e⟩ => by
    obtain ⟨_, e⟩ := Option.ne_none_iff_exists'.1 e
    obtain ⟨_, _, ⟨-, -, e, -⟩, -⟩ := oi _ _ _ _ _ _ e
    exact (Bool.and_eq_true_iff.1 e).imp (fun o => (of_decide_eq_true o).1) List.all_eq_true.1
  generalize f.load = nf at k ⊢
  refine (mean_eq _ inferInstance _).trans_le ?_
  by_cases n : nf.ks.length < 2 ^ 12
  · refine le_trans (TapeTheorems.Law.P_mono _ fun r e => by_contra fun x => e.2 fun fl m => by_contra fun y => x ⟨fl, List.mem_toFinset.2 m, (k r e.1).2 fl m, y⟩)
      ((TapeTheorems.Law.P_exists _ (nf.k0 :: nf.ks).toFinset _).trans ((Finset.sum_le_card_nsmul _ _ _ fun fl _ => (mean_eq _ _ _).symm.trans_le (good_few c fl)).trans ?_))
    have : ((nf.k0 :: nf.ks).toFinset.card : ℝ) ≤ 2 ^ 12 := by exact_mod_cast (List.toFinset_card_le _).trans n
    rw [nsmul_eq_mul]; linarith
  · exact ((TapeTheorems.Law.P_mono _ fun r e => n (k r e.1).1).trans (TapeTheorems.Law.P_false _).le).trans (by positivity)
theorem partsO : Nonempty (PartsO (theN.other laxO) fun c f N ch => N.Held c ch f.1) := by
  obtain ⟨I, i0, i1, i2, i3⟩ := SealLevels.frame (stepTuple (Kt := {k : Kit0 // k.Ok ∧ (k.files ⟨#[]⟩ []).Good}) (fun k => k.1.fdOf k.1.f0T) (·.1.aty)
    (fun k => (k.1.files ⟨#[]⟩ []).nco) fun {_ k k'} b e => Subtype.ext (kit_inj b k.2.1 k'.2.1 e))
    (fun x => theM.ver (x.1.1.files ⟨#[]⟩ []) x.2.1) fun x => proves x.1.2.2 x.2.1 x.2.2
  refine ⟨⟨{leaf0 with know := leaf0.know}, pcOf, achk, akeep, fun hm rt f => ?_, fun s => (ApprovalWords.places_ok s).imp_right And.right, I, i0, i1, i2,
    fun _ x => ∀ fl ∈ (Raws.of x.2).load.k0 :: (Raws.of x.2).load.ks, fl.Good, kitsO oi, fun c ⟨A, x⟩ r g bs R e => ?_⟩⟩
  · by_cases h : 112 ≤ rt.length ∧ (ApTab.can hm).test hm
    · exact ((apI h.2).know rt f h.1).mono fun _ _ x ck pk => x ck.2.2 (pk.trans_le (TapeTheorems.Law.P_mono _ fun _ y p m => y p m _))
    · exact safe_any (by unfold mA; positivity) (fun _ _ ck => absurd ⟨ck.1, ck.2.1⟩ h) _ _ _
  obtain ⟨D, R0, ⟨ck, rfl, ok, -⟩, bs', s, ks, t, pp, os, a1, a2, a3, a4, a5⟩ := oi _ _ _ _ _ _ e
  rw [read_same (V := (theN.other laxO).1) (V' := theU) rfl rfl rfl]
  dsimp only [theN, Warden.via, mkZ] at *
  generalize Raws.of x = f at *
  obtain ⟨n13, ok⟩ := Bool.and_eq_true_iff.1 ok
  have n13 : (f.bs.map (·.files)).length < 2 ^ 12 := (of_decide_eq_true n13).1
  rw [List.length_map] at n13
  replace ok := fun {i : ℕ} {b} (e : (f.b0 :: f.bs)[i]? = some b) => ok_on (List.all_eq_true.1 ok _ (List.mem_map_of_mem (f := (·.files)) (List.mem_of_getElem? e)))
  obtain ⟨⟨ch, pa, cok, va⟩, b2⟩ := ledgerV_ok c f.load.net g bs' s ks t
  have bd : ∀ o ∈ os, ∀ x ∈ o.xs, Bound c f.load.net g x := fun o m x w => by
    obtain ⟨y, u, w⟩ := (a2 o m).2.1 x w
    obtain ⟨k, u, v⟩ := List.mem_flatMap.1 (List.mem_of_mem_filter u)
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
  refine ⟨ch, os.map fun o => ⟨o, κ o, (D.getD (brOf o.xs) []).getD (stepOf o.xs + 1) [], o.ctx f.load⟩, ⟨pp _ pa, ?_⟩, ?_, fun p m => ?_,
    fun n g0 i u v sd S hS => List.forall_mem_map.2 fun o m j l => ?_, fun N Kn K1 App p q pb n1 n2 C h => mixed cok va p (fun y m x w => ?_) pb n1 n2 h⟩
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
  ·   obtain ⟨o, m, w'⟩ := a3 y m x w
      obtain ⟨_, _, -, -, -, ex⟩ := bd o m x w'
      obtain ⟨j, l, rfl⟩ := List.getElem_of_mem w'
      obtain ⟨c1, rt, t, r, a⟩ := q _ (List.mem_map_of_mem m) j l
      obtain ⟨-, b, e1, le⟩ := k1 o m
      have ts := (ok e1).2 _ le
      simp only [Files.tests, Bool.and_eq_true, on_ap] at ts
      obtain ⟨v, s, r⟩ := r f.b0.k.hm (by
        rw [← k2 o m, Nets.of, kit_eq e1, ← show b.files.x.ap.hm = f.b0.k.hm from (lib_eq _).1.trans (hm_eq ck e1)]; exact ts.1.1.1.2)
      rw [show (Oc0.toOc _).xs[j]! = o.xs[j] from getElem!_pos o.xs j l] at t r a
      rw [show (leaf0.nm o.xs[j]).pid = c.pid from congrArg Stmt.pid ex] at r
      exact ⟨_, _, v, s, t, ⟨⟨r.1.1, r.1.2, r.1.3, r.1.4, r.1.5, r.1.6, r.1.7, r.1.8⟩, r.2, r.3, r.4, r.5, r.6, r.7, r.8, r.9, r.10, r.11⟩, a⟩
/-- Other, from its first clause and Always. -/
theorem other_of (al : Always (theN.other laxO).1) (h : ∀ c A f r g bs, (theN.run c f r g bs ≠ none → laxO c (A, f) r g bs ≠ none) ∧
    (laxO c (A, f) r g bs ≠ none → (∀ us : List (List Str), us.Forall₂ (fun u' z => ∃ u ∈ cols z.1, u'.Forall₂ (·.length ≤ ·.length) u ∧
      ∀ j, A z.2 ∧ j ∈ [8, 9, 10] ∨ u'[j]? = u[j]?) bs.zipIdx → ∃ bs', bs'.map cols = us.map some ∧ laxO c (A, f) r g bs' ≠ none) ∧
      ∀ ch ∈ parse c bs, ch.Even ∧ ∀ N : Claims, N.Fits → (∀ a ∈ N.accts, a.t = 0) → N.Grab c bs ch ⊥ → Pair nmf fun s => N.Clear c bs s ∨ N.Pub c ch s)) :
    Other theN laxO := ⟨h, realsO, al, listed fewO al, (partsO oi).elim fun R => gameO theN laxO R ownO devOf_Z (linkO oi)⟩
end ByteValidator
#print axioms ByteValidator.other_of
#print axioms ByteValidator.partsO
#print axioms ByteValidator.realsO
#print axioms ByteValidator.linkO
