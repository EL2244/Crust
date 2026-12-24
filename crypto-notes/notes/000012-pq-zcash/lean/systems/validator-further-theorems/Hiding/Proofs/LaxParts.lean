import Authority.AuthorityProofs.ValidatorParts
import Authority.ApprovalTables.Plain
import Validator.ValidatorProofs.Real
import Validator.ValidatorProofs.Lists
import Hiding.Proofs.LaxLedger
import Hiding.Proofs.LaxInterface
/-! The lax validator: it takes what V takes; PartsL, less approvals; Reals, Listed. -/
open Classical
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ByteValidator
open SealFront SealLevels _root_.ByteValidator.Core
attribute [local irreducible] Tables.gw ApTab.words GW.w5 ApW.a5 Tables.keep Tables.pre Tables.okW Tables.ok Tables.census Tables.censusFacts Prog.wf PFile.agree
  CodeLoaders.tables Kit0.lib Kit0.tabB ApTab.can ApTab.test PFile.selfTest PFile.selfTestA
section
variable {X : Type} {M : Mods X} {c : Cfg} {nf : Nets X} {g : Log} {r : Coin} {bs : List Str}
theorem to_ok {α : Type} {x : Except String α} {a} : x.toOption = some a ↔ x = .ok a := by cases x <;> simp [Except.toOption]
theorem after_lax {v} (e : after M c nf g r bs = some v) : nf.ok M c r ∧ c.Ok ∧ v.R.Brief ∧ ∃ ch ys, parse c bs = some ch ∧ ExecLedger.Inv c g v.s ch ys ∧
    LaxLedger.Lax c nf.net g ch.txs ys ∧ Got M nf g ys v.R := by
  obtain ⟨v0, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  rw [VS.init] at e1
  split at e1 <;> [skip; cases e1]
  obtain ⟨s0, e3, rfl⟩ := Option.map_eq_some_iff.1 e1
  obtain ⟨ks, t, n, k⟩ := run_got (to_ok.1 e2)
  obtain ⟨ok, I⟩ := ExecLedger.init_ok e3
  obtain ⟨ch, x, y, z⟩ := LaxLedger.run_lax ok bs I ⟨nofun, nofun⟩ t
  exact ⟨‹_›, ok, n ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, ch, _, x, y, z, k [] ⟨[], rfl, nofun, nofun, nofun, nofun⟩⟩
theorem laxN_ok {R} (e : laxN M c nf g r bs = some R) : nf.ok M c r ∧ c.Ok ∧ R.Brief ∧ ∃ ch ys, parse c bs = some ch ∧ LaxLedger.Lax c nf.net g ch.txs ys ∧ Got M nf g ys R := by
  obtain ⟨v, a, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨o1, o2, n, ch, ys, p, I, L, G⟩ := after_lax a
  rcases bs.eq_nil_or_concat' with rfl | ⟨bs, b, rfl⟩
  · cases e; exact ⟨o1, o2, n, ch, ys, p, L, G⟩
  · simp only [List.getLast?_concat, Option.elim, to_ok, VS.lax, bind_ok, orE_ok, pure_ok, test_ok, List.dropLast_concat] at e p
    obtain ⟨k, x, q, y, -, z, rfl⟩ := e
    obtain ⟨ch', u, w⟩ := LaxLedger.lax_ok o2 I L x
    exact ⟨o1, o2, z, ch', _, by rw [parse, List.foldlM_append, ← parse, p]; simpa using u, w, G.app (proofs_ok y)⟩
theorem run_laxN {R} (e : (mkV M).run c nf r g bs = some R) : laxN M c nf g r bs = some R := by
  obtain ⟨v, a, rfl⟩ := Option.map_eq_some_iff.1 e
  rcases bs.eq_nil_or_concat' with rfl | ⟨bs, b, rfl⟩
  · exact Option.bind_eq_some_iff.2 ⟨v, a, rfl⟩
  · simp only [after_snoc, Option.bind_eq_some_iff, to_ok, VS.step, bind_ok, orE_ok, pure_ok] at a
    obtain ⟨u, x, k, y, -, -, -, -, p, z, _, w, rfl⟩ := a
    simp only [laxN, List.dropLast_concat, x, List.getLast?_concat, Option.bind_some, Option.elim, to_ok, VS.lax, bind_ok, orE_ok, pure_ok]
    exact ⟨_, LaxLedger.step_lax y, p, z, _, w, rfl⟩
variable {f : Raws}
theorem lax_in {R} (e : laxU c f r g bs = some R) : ∃ D R0, f.check c g = some D ∧ R = Report.wider D R0 ∧ f.load.ok theM c r ∧ c.Ok ∧ R0.Brief ∧
    ∃ ch ys, parse c bs = some ch ∧ LaxLedger.Lax c f.load.net g ch.txs ys ∧ Got theM f.load g ys R0 :=
  let ⟨D, a, b⟩ := Option.bind_eq_some_iff.1 e; let ⟨R0, x, y⟩ := Option.map_eq_some_iff.1 b; ⟨D, R0, a, y.symm, laxN_ok x⟩
theorem run_laxU {R} (e : theU.run c f r g bs = some R) : laxU c f r g bs = some R :=
  let ⟨D, _, a, b, x⟩ := run_in e; Option.bind_eq_some_iff.2 ⟨D, a, x ▸ congrArg _ (run_laxN b)⟩
end
theorem kits_few' (c) (f : Raws) : Pr (fun r => (∃ g bs, laxU c f r g bs ≠ none) ∧ ¬ ∀ fl ∈ f.load.k0 :: f.load.ks, fl.Good) ≤ 1 / 2 ^ 110 := by
  have k : ∀ r, (∃ g bs, laxU c f r g bs ≠ none) → f.load.ks.length < 2 ^ 12 ∧ ∀ fl ∈ f.load.k0 :: f.load.ks, theM.ok c fl r := fun r ⟨g, bs, e⟩ => by
    obtain ⟨_, e⟩ := Option.ne_none_iff_exists'.1 e
    obtain ⟨_, _, -, -, e, -⟩ := lax_in e
    exact (Bool.and_eq_true_iff.1 e).imp (fun o => (of_decide_eq_true o).1) List.all_eq_true.1
  generalize f.load = nf at k ⊢
  refine (mean_eq _ inferInstance _).trans_le ?_
  by_cases n : nf.ks.length < 2 ^ 12
  · refine le_trans (TapeTheorems.Law.P_mono _ fun r e => by_contra fun x => e.2 fun fl m => by_contra fun y => x ⟨fl, List.mem_toFinset.2 m, (k r e.1).2 fl m, y⟩)
      ((TapeTheorems.Law.P_exists _ (nf.k0 :: nf.ks).toFinset _).trans ((Finset.sum_le_card_nsmul _ _ _ fun fl _ => (mean_eq _ _ _).symm.trans_le (good_few c fl)).trans ?_))
    have : ((nf.k0 :: nf.ks).toFinset.card : ℝ) ≤ 2 ^ 12 := by exact_mod_cast (List.toFinset_card_le _).trans n
    rw [nsmul_eq_mul]; linarith
  · exact ((TapeTheorems.Law.P_mono _ fun r e => n (k r e.1).1).trans (TapeTheorems.Law.P_false _).le).trans (by positivity)
theorem partsU : Nonempty (PartsL {theU with run := laxU}) := by
  obtain ⟨I, i0, i1, i2, i3⟩ := SealLevels.frame (stepTuple (Kt := {k : Kit0 // k.Ok ∧ (k.files ⟨#[]⟩ []).Good}) (fun k => k.1.fdOf k.1.f0T) (·.1.aty)
    (fun k => (k.1.files ⟨#[]⟩ []).nco) fun {_ k k'} b e => Subtype.ext (kit_inj b k.2.1 k'.2.1 e))
    (fun x => theM.ver (x.1.1.files ⟨#[]⟩ []) x.2.1) fun x => proves x.1.2.2 x.2.1 x.2.2
  refine ⟨⟨{leaf0 with know := leaf0.know}, I, i0, i1, i2, fun _ (f : Raws) => ∀ fl ∈ f.load.k0 :: f.load.ks, fl.Good, kits_few', fun c (f : Raws) r g bs R e => ?_⟩⟩
  obtain ⟨D, R0, ck, rfl, ok, cok, -, ch, ys, pa, va, os, a1, a2, a3, a4, -⟩ := lax_in e
  obtain ⟨n13, ok⟩ := Bool.and_eq_true_iff.1 ok
  have n13 : (f.bs.map (·.files)).length < 2 ^ 12 := (of_decide_eq_true n13).1
  rw [List.length_map] at n13
  replace ok := fun {i : ℕ} {b} (e : (f.b0 :: f.bs)[i]? = some b) => ok_on (List.all_eq_true.1 ok _ (List.mem_map_of_mem (f := (·.files)) (List.mem_of_getElem? e)))
  have bd : ∀ o ∈ os, ∀ x ∈ o.xs, Bound c f.load.net g x := fun o m x w => let ⟨y, u, w⟩ := (a2 o m).2.1 x w; let ⟨_, v⟩ := va.1 y u; (v.2.2.2 x w).2.2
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
  refine ⟨ch, os.map fun o => ⟨o, κ o, (D.getD (brOf o.xs) []).getD (stepOf o.xs + 1) [], o.ctx f.load⟩, ⟨pa, ?_⟩, ?_,
    fun n g0 i u v sd S hS => List.forall_mem_map.2 fun o m j l => ?_, fun z hz Kn K1 d q u v n1 n2 => ?_⟩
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
  · obtain ⟨z, z1, -, t, it, fi⟩ := a4 o m j l
    obtain ⟨-, b, e1, -⟩ := k1 o m
    obtain ⟨⟨c1, -⟩, ⟨d, c2, c3⟩, -⟩ := check_ok ck e1
    have gd := sd _ (List.mem_map_of_mem (f := (·.files)) (List.mem_of_getElem? e1))
    have tb := k2 o m
    rw [Nets.of] at tb
    rw [kit_eq e1] at it fi tb
    obtain ⟨S', sh, s⟩ := fi _ (Fine.move (Q := fun S i => Shows (b.files.at i.st.step).tb b.files.x.ap.hm S i)
      ((i3 n g0 i).imp_right fun y x sid s r ev => y ⟨⟨_, c1, gd⟩, x⟩ sid s r ⟨d, gr_eq u ▸ c3, c2 ▸ ev⟩) u v)
    replace s : ∀ x, S' x → S x := fun x y => hS x fun a d => ⟨z, z1, (read_same (V := theV) (V' := {theU with run := laxU}) rfl rfl rfl ▸ s x y a d :)⟩
    obtain ⟨fo, p1, p2, p3⟩ := it.ok
    obtain ⟨o1, o2⟩ := it.co
    rw [p1] at sh
    rw [tb] at sh p2 o1 o2
    obtain ⟨y, ⟨q1, q2, q3, q4⟩, -⟩ := sh
    rw [o1] at q2 q3
    refine ⟨y, p3 ▸ q1.move s o2.symm (it.dg _), ?_, fun p w => q3 p (o2 ▸ w), ?_⟩
    · show (Stmt.Fits o.xs[j]!.cut.norm ∧ Stmt.K o.xs[j]!.cut = _) ∧ chk0 _ o.xs[j]!.cut.norm _ _ _ _
      rw [← it.st]
      refine ⟨⟨⟨fo.1.1, ?_, fo.1.2.2⟩, p2⟩, q2⟩
      have := fo.1.2.1
      simp only [List.map_cons, List.map_nil, List.cons.injEq] at this
      simp only [Stmt.norm, List.map_cons, List.map_nil, this, zero_len]
    · rw [it.st] at q4
      exact ⟨fun j w => (q4.1 j w).imp_left (s _), fun t j w => (q4.2 t j w).imp_left (s _), q4.3.imp_left (s _), q4.4.imp_left (s _)⟩
  · obtain ⟨y, m, ef, pre⟩ := va.2 z hz
    obtain ⟨_, F⟩ := va.1 y m
    refine ef ▸ LaxLedger.stray F (fun x w => ?_) u v (ExecLedger.no_of n1) (ExecLedger.no_of n2)
    obtain ⟨o, m, w'⟩ := a3 y m x w
    obtain ⟨j, l, rfl⟩ := List.getElem_of_mem w'
    have e : o.xs[j]! = o.xs[j] := getElem!_pos o.xs j l
    obtain ⟨c1, rt, t, r⟩ := q _ (List.mem_map_of_mem m) j l (show _ <+: o.xs[j]!.pre from e ▸ pre _ w)
    obtain ⟨-, b, e1, le⟩ := k1 o m
    have ts := (ok e1).2 _ le
    simp only [Files.tests, Bool.and_eq_true, on_ap] at ts
    obtain ⟨v, s, r⟩ := r b.files.x.ap.hm (by rw [← k2 o m, Nets.of, kit_eq e1]; exact ts.1.1.1.2)
    rw [show (Oc0.toOc _).xs[j]! = o.xs[j] from e] at t r
    erw [show o.xs[j].norm.pid = c.pid from (F.2.2.2 _ w).2.1.1] at r
    exact ⟨_, v, t, r.1.1, r.1.2, r.1.3, r.1.4, r.1.5, r.1.6, r.1.7, r.1.8⟩
theorem RealCalls.lax {g g' : Log} (A : ∀ p (j : Fin 512), RealCalls.Own g p → j < blocks p → (g p).map (· j) = (g' p).map (· j)) (c nf) :
    (proofs theM c · g) = (proofs theM c · g') ∧ after theM c nf g = after theM c nf g' := by
  have a : octets g = octets g' := funext fun _ => congrArg (List.mapM · _) (funext fun _ => by simp only [octet, RealCalls.rnds_eq A])
  have b : ∀ fl : Files Lib, mkItem c fl g = mkItem c fl g' := fun _ => by funext; simp only [mkItem, RealCalls.ac_eq A]
  have b : ∀ fl : Files Lib, itemsOf c fl g = itemsOf c fl g' := fun _ => by funext; simp only [itemsOf, b]
  have d : ∀ fl, sealV theM fl g = sealV theM fl g' := fun _ => by funext; simp only [sealV, RealCalls.sid_eq A, XP.verify, RealCalls.run_eq A]
  have e : ∀ ru, more c nf.net ru g = more c nf.net ru g' := fun _ => by funext; unfold more; rw [RealCalls.zid_eq A]
  have t : apx g = apx g' := by funext; simp only [apx, RealCalls.arnds_eq A]
  have f : VS.step theM c nf g = VS.step theM c nf g' := by funext; simp only [VS.step, proofs, a, b, d, e, t, (RealCalls.led_eq A _ _).1]
  exact ⟨by funext; simp only [proofs, a, b, d, t], by funext; simp only [after, VS.init, f, (RealCalls.led_eq A _ ⟨[]⟩).2]⟩
theorem RealCalls.laxU {g g' : Log} (A : ∀ p (j : Fin 512), RealCalls.Own g p → j < blocks p → (g p).map (· j) = (g' p).map (· j)) (c f r bs) : laxU c f r g bs = laxU c f r g' bs := by
  simp only [ByteValidator.laxU, laxN, VS.lax, LS.lax, RealCalls.check_eq A, (RealCalls.lax A c _).2, congrFun (RealCalls.lax A c f.load).1, RealCalls.mines_eq A]
open Sq in
theorem Sq.after' (c nf r bs) : Tr (after theM c nf · r bs) := bind (ite (map _ (init' _)) (const _)) fun _ => (foldE (fun _ _ =>
  bindE (orE' _ (step' _ _ _ _)) fun _ => bindE (constE _) fun _ => bindE (more' _ _ _ _ _ _ _ _) fun _ => bindE (proofs' c _ _ _) fun _ => constE _) _ _).1
open Sq in
theorem Sq.lax' (c net s b) : Tr (LS.lax c net · s b) := bind' (const _) fun _ => bind' (const _) fun _ => bind' (const _) fun _ => bind' (mines' _ _ _ _ _) fun _ => const _
open Sq in
theorem Sq.laxU (c f r bs) : Tr (laxU c f r · bs) := bind (check' c f) fun _ => map _ (bind (after' ..) fun _ => by
  cases bs.getLast?; exacts [const _, (bindE (orE' _ (lax' ..)) fun _ => bindE (proofs' c _ _ _) fun _ => constE _).1])
open ShortListsModel in
theorem listed' {V : Validator} (f : Few V) (al : ∀ c fl r g bs R, V.run c fl r g bs = some R → R.Brief) : Listed V := fun U T N P ω τ o R e ch h => by
  refine ⟨or_iff_not_imp_left.2 fun n => ?_, or_iff_not_imp_left.2 fun n => ?_⟩
  · obtain ⟨M, l, m⟩ := names_list o.c ch o.N
    refine (Set.encard_le_encard fun s x => ?_).trans ((Set.encard_union_le _ _).trans (add_le_add
      ((known_few f e (al _ _ _ _ _ R e.2).1 n fun _ => id).trans_eq (by rw [mul_comm])) ((mem_few M).trans (Nat.cast_le.2 l))))
    exact or_iff_not_imp_right.2 fun u => ⟨x.1, fun ⟨_, y, z⟩ => (m s (Option.some.inj (h.symm.trans y) ▸ z)).elim x.2 u⟩
  suffices h : _ from ⟨h, (spelled_few (by decide) n fun _ => .inr).trans h⟩
  refine (Set.encard_le_encard ?_).trans ((list_few (fun x => lt_few (at_few f (fun ⟨s, t, a, b, c⟩ => n ⟨s, t, .inl a, .inl b, c⟩) o.files x) 8) R.octets).trans
    ((mul_le_mul_left (Nat.cast_le.2 (al _ _ _ _ _ R e.2).2.1) _).trans_eq (by norm_num)))
  rintro a ⟨_, _, o, j, g, m, k, C, e', ⟨⟨_, _, e'', i⟩, -⟩, h, y, z, c, w⟩
  obtain ⟨rfl, rfl⟩ := ends_one e e'
  obtain ⟨rfl, rfl⟩ := ends_one e e''
  refine ⟨o, i, g % 8, Nat.mod_lt _ (by decide), j, m, k, C, ⟨h, by_contra fun n => ?_⟩, ?_⟩
  · have : P.reads ω τ false j = 0 := Nat.sInf_eq_zero.2 (.inl (.inl fun p h => (n h.2.1).elim))
    obtain ⟨_, -, _, ⟨_, _, _, -, -, -, l, -⟩, -⟩ := w
    obtain ⟨p, m⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt l)
    obtain ⟨k, l, -⟩ := ((@Finset.mem_filter _ _ (_) _ _).1 m).2.1
    omega
  · simp only [Octet.Msg, Octet.Col, Octet.Under, down3]; exact ⟨y, z, c, w⟩
/-- **The lax validator on bytes**: the first three clauses of Hides, and PartsL. -/
theorem lax_all {Y} (B : Prover (plainZ Y).Files) (h : B.lax = fun c x => laxU c (Raws.of x)) :
    ((∀ c fl r g bs, ∀ R ∈ (plainZ Y).run c fl r g bs, R ∈ B.lax c fl r g bs) ∧ Reals B.V ∧ Listed B.V) ∧ Nonempty (PartsL B.V) := by
  rw [Prover.V, h]
  refine ⟨⟨fun c x r g bs R => run_laxU, fun c x r bs => ⟨(Sq.laxU c _ r bs).1, fun _ _ A => RealCalls.laxU (fun p j _ => A p j) ..⟩,
    listed' (.same (V' := theU) rfl rfl rfl rfl fewU) fun c x r g bs R e => ?_⟩, partsU.map fun R => {R with
      L := {R.L with know := R.L.know}, Sound := fun c x => R.Sound c (Raws.of x), few := fun c x => R.few c (Raws.of x)
      glue := fun c x => by erw [read_same (V := {(plainZ Y).1 with run := fun c x => laxU c (Raws.of x)}) (V' := {theU with run := laxU}) rfl rfl rfl]; exact R.glue c (Raws.of x)}⟩
  obtain ⟨_, R, -, rfl, -, -, n, -⟩ := lax_in e
  simpa only [Report.Brief, Report.wider, List.length_map] using n
end ByteValidator
#print axioms ByteValidator.lax_all
