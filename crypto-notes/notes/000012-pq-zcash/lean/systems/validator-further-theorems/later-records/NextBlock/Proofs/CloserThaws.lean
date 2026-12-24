import NextBlock.Proofs.ThawsBridge
import NextBlock.Proofs.HostInterface
import NextBlock.Proofs.ListOrder
import Acceptance.AcceptanceProofs.Takes
import NextBlock.Proofs.MintPurse
/-! The closer, the next block, Thaws. -/
open Classical
set_option linter.deprecated false
set_option exponentiation.threshold 500
namespace ByteValidator
open TapeTheorems _root_.ByteValidator.Core
theorem ac_up {g h : Log} (l : g.Le h) {aty x ac} (e : acOf g aty x = some ac) : acOf h aty x = some ac := by
  rw [ac_apx] at e ⊢; exact (Sq.map _ (Sq.map _ (Sq.arnds' _ _ _))).mono l e
theorem acs_sure {B aty st g ms} : ∀ n, (∀ j < n, CallFormat.Wf aty (st j)) →
    (acs aty st n).Sure B (fun l h _ => l.length = n ∧ ∀ j < n, acOf h aty (st j) = some (l.getD j [])) (11 * n) g ms
  | 0, _ => .here ⟨rfl, nofun⟩
  | n + 1, w => (acs_sure n fun j l => w j (by omega)).bind (n' := 0 + 11 + 0) fun l h _ _ _ ⟨a, b⟩ =>
    (acQ_goes (e := .done) (Φ := fun y k _ => acOf k aty (st n) = some y) (w n (by omega)) fun _ _ _ e => .here e).toSure.bind fun y k _ u _ e => .here ⟨by simp [a], fun j v => by
      by_cases x : j < n
      · rw [List.getD_append _ _ _ _ (by omega)]; exact ac_up u (b j x)
      · rw [show j = n by omega, List.getD_append_right _ _ _ _ a.le, a, Nat.sub_self]; exact e⟩
variable {c : Cfg} {nf : Nets Lib} {g k : Log}
theorem after_up {r bs v} (l : g.Le k) : after theM c nf g r bs = some v → after theM c nf k r bs = some v :=
  (Sq.bind (Sq.ite (Sq.map _ (Sq.init' _)) (Sq.const _)) fun _ => (Sq.foldE (fun _ _ => Sq.bindE (Sq.orE' _ (Sq.step' _ _ _ _)) fun _ => Sq.bindE (Sq.constE _) fun _ =>
    Sq.bindE (Sq.more' _ _ _ _ _ _ _ _) fun _ => Sq.bindE (Sq.proofs' c theM _ _) fun _ => Sq.constE _) _ _).1 : Sq.Tr (after theM c nf · r bs)).mono l
theorem next_ok {M : Mods Lib} {v : VS} {b s q m l sl os w ap z} {its : List Item} (e : v.s.step c nf.net k b = some (s, q)) (br : q.br ≤ nf.ks.length)
    (x : more c nf.net (nf.kit q.br).rules k v.s s v.m b q = .ok m) (ys : q.ys.map (·.st) = [l]) (rl : (rlog q.cols).map (·.1) = some [(List.range its.length, sl)])
    (o1 : octets k l = some os) (o2 : os.mapM (itemsOf c (nf.kit q.br) k q.br) = some w) (o3 : w.flatMap (·.2) = its)
    (o4 : (l.filter fun x => x.g < x.R).mapM (apx k (nf.kit q.br).aty) = some ap) (sv : sealV M (nf.kit q.br) k its.toArray (List.range its.length, sl) = .ok z)
    (n : v.R.seals.length < 2 ^ 33 ∧ v.R.octets.length ≤ 2 ^ 40 ∧ v.R.apps.length ≤ 2 ^ 40) (u : w.length ≤ 512 ∧ l.length ≤ 512) :
    ∃ v', v.step M c nf k b = .ok v' ∧ v'.R.seals = z.1 :: v.R.seals := by
  obtain ⟨y, t, rfl⟩ := List.map_eq_singleton_iff.1 ys
  have a := (mapO o4).length_eq.ge.trans (List.length_filter_le _ _)
  have p : proofs M c (nf.kit q.br) k q = .ok (⟨[z.1], w.map (·.1), ap.map (·.tag q.br)⟩, [z.2]) := by
    simp only [proofs, bind_ok, orE_ok, pure_ok, test_ok, t, rl, Option.getD_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact ⟨[os], by simp [o1], w, by simpa using o2, (), by rw [o3]; exact List.mergeSort_of_pairwise (List.pairwise_lt_range.imp fun h => decide_eq_true h.le), [z],
      by simp only [o3, List.mapM_cons, List.mapM_nil, bind_ok, pure_ok]; exact ⟨_, sv, _, rfl, rfl⟩, ap, o4, rfl⟩
  simp only [VS.step, bind_ok, orE_ok, pure_ok, test_ok]
  exact ⟨_, ⟨_, e, (), br, m, x, _, p, (), by simp only [List.length_append, List.length_map, List.length_singleton]; omega, rfl⟩, rfl⟩
theorem parse_snoc {bs ch b} (h : parse c bs = some ch) : parse c (bs ++ [b]) = ch.add c b := by
  rw [parse, List.foldlM_append, ← parse, h]; simp
def Dead (g : Log) : Prop := Dry g ∨ DeadG g
theorem Dead.mono (g h : Log) (l : g.Le h) : Dead g → Dead h := Or.imp (Dry.mono l) (DeadG.mono g h l)
theorem dead_rare : Rare Dead fun T => (T + 1) / 2 ^ 200 := dry_pot.elim fun _ x => (x.1.rare.or deadG_rare).mono (fun _ => id) fun T => by
  have : (1 : ℝ) / 2 ^ 480 ≤ 1 / 2 ^ 200 := by gcongr <;> norm_num
  linarith [x.2]
attribute [local irreducible] shutP Held.lay Pg.Ends Pg.play Q.Sure press formQ deal hostAt sealV asOf Dry DeadG Files.coversBoth Tables.full Tables.blind limL Chain.add in
/-- **The next block.** -/
theorem thaw (ld : LedAny) (py : PayS) (sh : ShutS) {r v ch e} {bs} {w : Wish} {ks : List (Wd 32 × Wd 32)} (L ms) (a : after theM c nf g r bs = some v) (p : parse c bs = some ch) (li : limL c nf 172000 (c.br ch.len) = some e)
    (sn : c.Sane ∧ ch.len < c.stop ∧ (c.word ch.len).length ≤ 33) (gd : w.Gd c ch (ks.map (·.1)) {e with n := min e.n 1024}) (np : ¬ Pair nmf (w.Lists c ch)) {fl} (b : fl = nf.kit (c.no (c.br ch.len).bd)) (n : nf.ks.length < 2 ^ 16)
    (F : fl.fixedCan ∧ fl.coversBoth ∧ ∀ s < (nf.net.steps.getD (c.no (c.br ch.len).bd) []).length, s ≤ fl.x.two.toNat ∧ (fl.on s).Full ∧ (fl.at s).tb.full fl.x.ap.hm ∧ (fl.at s).tb.blind) (u)
    (eu : u = (hostQ c nf g bs w).bind fun x => (x.2.zip ks).foldr (fun (q, z, tn) e l => press fl.x.ap.dev 0 fl.x.ap.hm z tn (vk z) L q fun y => e (l ++ [y]))
      (fun l => .done (x.1, l)) []) : (u.bind HX.close).Sure Dead (fun y h _ => ∃ ch', w.Paid c ch ch' ∧ ∀ j, h.Le j → ch.add c y = some ch' ∧ ∃ v', v.step theM c nf j y = .ok v') (2 ^ 47) k ms := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := gd
  obtain ⟨⟨l1, br2⟩, go⟩ := ld theM c nf fl.x.ap.hm g r bs v ch w _ e _ k ms a p li sn ⟨g1, g2, g3, ⟨g4.1, g4.2.1, g4.2.2.1, g4.2.2.2.1,
    g4.2.2.2.2.1.trans (min_le_left _ _), g4.2.2.2.2.2⟩, g5⟩ np
  have kl : ks.length = w.a.t := (List.length_map _).symm.trans g1.2.2.2.1
  have n1 : w.parts.length ≤ 1024 := g4.2.2.2.2.1.trans (min_le_right _ _)
  have t0 := g1.2.1
  generalize c.no _ = br at b F l1 go
  have one : u.Sure Dead (fun z h _ => let d := z.1.d; z.1.fl = fl ∧ HX.Done c br (d.O.R c d.ch) z h ∧ (d.ch = ch ∧ 0 < d.O.C ∧ d.O.R c d.ch ≤ min d.O.C 16 ∧ d.O.C ≤ 512) ∧
      (∀ j < d.O.C, d.Has c nf fl.x.ap.hm br (ks.map (·.1)) j) ∧ ∃ ch', w.Paid c ch ch' ∧ ∀ k, h.Le k → d.Block c nf v br 172000 ch' k) (2 ^ 30 + 2 ^ 45) k ms := by
    rw [eu, hostQ, Q.bind_assoc]
    refine go.toSure.bind fun d h m _ _ ⟨⟨d1, d2, d3, d4, _⟩, hs, ch', pd, bl⟩ => ?_
    have c5 : d.O.C ≤ 512 := by rw [Ord.C, Ord.n, d2]; omega
    have f0 := (hs 0 (by omega)).fit
    rw [← d1] at d3 d4
    rw [f0.2.2.2.2.2.1, ← kl]
    subst b
    exact ((py c nf br d ks L h m (by omega) F.1 (F.2.2 _ f0.2.2.2.2.2.2.2.1) ⟨by omega, kl ▸ d3, d4, c5⟩ hs).wide fun _ => .inl).mono fun z j _ l _ ⟨x1, x2, x3⟩ => by
      subst x2; exact ⟨x1, x3, ⟨d1, by omega, d4, c5⟩, hs, ch', pd, fun i y => bl i (l.trans y)⟩
  refine (one.bind (n' := 11 * 16 + (0 + 2 ^ 45)) fun z h m _ _ ⟨z1, ⟨ln, ac, hd, dv⟩, ⟨d1, c0, d4, c5⟩, hs, ch', pd, bl⟩ => ?_).le (by norm_num)
  have R0 := (hs 0 c0).fit.2.2.2.1
  have ay := (of_decide_eq_true (Bool.and_eq_true_iff.1 F.1).1).1
  rw [← z1] at F ay
  refine ((acs_sure _ fun j l => ?_).le (by omega)).bind fun l h2 _ l2 _ ⟨e1, e2⟩ => ?_
  · obtain ⟨⟨-, s, -⟩, x, -⟩ := (hs j (by omega)).fit
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at s
    exact ⟨ay, s.2.1, (ln j (by omega)).2.2.trans (if_pos (by omega)), x.trans_lt (by omega)⟩
  have x : ∀ j < z.1.d.O.C, l.getD j [] = ac j := fun j y => by
    have := (hd j y).2
    split at this
    exacts [Option.some.inj ((e2 j (by omega)).symm.trans (this _ l2)), (List.getD_eq_default _ _ (by omega)).trans this.symm]
  have x : (List.range z.1.d.O.C).map (HX.it z (l.getD · [])) = (List.range z.1.d.O.C).map (HX.it z ac) :=
    List.map_congr_left fun j y => by rw [HX.it, x j (List.mem_range.1 y), HX.it]
  refine (congrArg (fun i => Q.Sure _ _ (HX.shut z i) _ _ _) x).mpr ((sh _ _ _ (HX.held z ·.st.g) (z.1.d.x 0).recs _ F.2.1 ay (by simpa using c5)
    (hs 0 c0).fit.2.2.2.2.2.2.2.2.2 fun j y => ?_).sure fun sl i l4 y => y.elim (fun d => .stop (.inr (.inr d.dead)) _ _) fun ⟨v1, zs, v2⟩ => .here ⟨ch', pd, fun j l5 => ?_⟩)
  · have y : j < z.1.d.O.C := by simpa using y
    rw [show ((List.range z.1.d.O.C).map (HX.it z ac)).toArray[j]! = HX.it z ac j by simp [y], show (HX.it z ac j).st.g = j from (hs j y).fit.2.1]
    exact ⟨(hs j y).same.2.1, (hd j y).1⟩
  have l3 := l2.trans (l4.trans l5)
  obtain ⟨b1, s, m', q, b2, rfl, b3, b4, b5⟩ := bl j l3 (fun g => (z.1.u g).1) (HX.as z) sl ln v1
  obtain ⟨⟨os, _, o1, o2, o3, o4⟩, ap, o5⟩ := dv j l3
  have v2 : (sealV theM _ j _ _).toOption = _ := (Sq.seal' theM _ _ _).1.mono l5 (congrArg Except.toOption v2)
  rw [z1, b] at o2 o5 v2
  exact ⟨d1 ▸ b1, (next_ok (M := theM) (z := zs) b2 l1 b3 b4 (by simpa using b5) o1 o2 o4 o5
    (by revert v2; cases sealV theM _ j _ _ <;> rintro ⟨⟩; rfl) br2 ⟨by omega, by simpa using c5⟩).imp fun _ => And.left⟩
theorem kit_ok {f : Raws} {D b} (ck : f.check c g = some D) (l : b ≤ f.load.ks.length) : f.load.kit b ∈ f.load.k0 :: f.load.ks ∧ (f.load.kit b).x.ap.hm = f.b0.k.hm ∧
    ∀ s < (f.load.net.steps.getD b []).length, s ≤ (f.load.kit b).x.two.toNat := by
  have e := List.getElem?_eq_getElem (l := f.b0 :: f.bs) (i := b) (by have : b ≤ (f.bs.map (·.files)).length := l; simpa [Nat.lt_succ_iff] using this)
  generalize (f.b0 :: f.bs)[b]'_ = x at e
  obtain ⟨⟨c1, c2, -⟩, -⟩ := check_ok ck e
  have := c1.1.2.1
  rw [kit_eq e]
  refine ⟨List.mem_map_of_mem (f := (·.files)) (List.mem_of_getElem? e), (lib_eq _).1.trans (hm_eq ck e), fun s u => ?_⟩
  simp only [Raws.load, List.getD_eq_getElem?_getD, List.getElem?_map, e, Option.map_some, Option.getD_some, Br0.steps, List.length_map, List.length_zipIdx] at u
  rw [Br0.files, Kit0.files, (lib_eq _).2]
  by_cases h : x.k.ns = 2 <;> simp only [h, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false] <;> omega
theorem goQ_bare {a n} : ∀ k i f r c p d o, (goQ a n k i f r c p d o).Bare
  | 0, _, _, _, _, _, _, _ => ⟨rfl, fun _ => trivial⟩
  | k + 1, _, _, _, _, _, _, _ => ⟨rfl, fun _ => goQ_bare k _ _ _ _ _ _ _⟩
theorem Q.Bare.map {α β : Type} {f : α → β} {t : Q α} (h : t.Bare) : (t.bind fun a => .done (f a)).Bare := h.bind fun _ => by exact trivial
theorem zc_bare {r p d} : (zcQ r p d).Bare := (goQ_bare ..).map
theorem fold_bare {α β : Type} {f : β → α → Q β} (h : ∀ b a, (f b a).Bare) : ∀ l b, (foldQ f l b).Bare
  | [], _ => trivial
  | _ :: l, _ => (h _ _).bind (fold_bare h l)
theorem zf_bare {f} : ∀ i w l, (zf2Q f i w l).Bare
  | _, _, _ :: _ :: l => zc_bare.bind fun _ => zf_bare _ _ l
  | _, _, [_] => zc_bare
  | _, _, [] => trivial
theorem next_bare {s ms fo} : (nextQ c s ms fo).Bare := (fold_bare (fun _ _ => zc_bare) _ _).map.bind fun _ => .bind (fun _ => zc_bare.map.map) (by
  split
  exacts [(zc_bare.bind fun _ => (zf_bare ..).bind fun _ => ((goQ_bare ..).bind fun _ => (goQ_bare ..).map).map).map, trivial])
theorem Q.Sure.map {α β : Type} {B Ψ t n ms} (f : α → β) (x : Q.Sure B (fun a => Ψ (f a)) t n g ms) : Q.Sure B Ψ (t.bind fun a => .done (f a)) n g ms :=
  x.bind (n' := 0) fun _ _ _ _ _ => .here
attribute [local irreducible] Tables.blind Files.testHonest hostQ nextQ HX.close press parse Raws.check Raws.of devOf Q.Sure Dead after Nets.ok in
theorem liveH (ld : LedAny) (qu : QuietAny) (py : PayS) (sh : ShutS) {L} {f : Raws} {r bs g0} {w : Ask} {ks : List (Wd 32 × Wd 32)} {ch ms}
    (F : ∀ fl ∈ f.load.k0 :: f.load.ks, ∀ s ≤ fl.x.two.toNat, (fl.on s).Full) (p : ch ∈ parse c bs) (a : theU.run c f r g0 bs ≠ none)
    (gd : Asks c ch (ks.map (·.1)) (limH c f.load (c.br ch.len)) w) (np : ∀ x ∈ w.getLeft?, ¬ Pair nmf (x.Lists c ch)) : ((payH c f.load g0 bs w).bind fun x => (x.2.zip ks).foldr
      (fun (q, z, tn) e l => press (devOf f.b0.k.hm) 0 f.b0.k.hm z tn (vk z) L q fun y => e (l ++ [y])) (closeH x.1) []).Sure Dead
      (fun b h _ => ∀ k, h.Le k → g0.Le k → ∃ R ∈ theU.run c f r k (bs ++ [b]), ∃ ch' ∈ parse c (bs ++ [b]), Done c ch ch' w) (2 ^ 47) g ms := by
  obtain ⟨_, a⟩ := Option.ne_none_iff_exists'.1 a
  obtain ⟨D, R0, ck, a0, rfl⟩ := run_in a
  obtain ⟨n, ok⟩ := Bool.and_eq_true_iff.1 ((Nets.ok.eq_1 ..).symm.trans (run_ok a0).1)
  obtain ⟨v, a1, rfl⟩ := Option.map_eq_some_iff.1 a0
  obtain ⟨-, ⟨-, sn, -⟩, li⟩ := roomy_ok ck
  have wl := LedgerBytes.word_len (fun z m => let ⟨_, l, _⟩ := li z (.tail _ m); (Option.ite_none_right_eq_some.1 l).1.2.1.2.1) ch.len
  obtain ⟨e, li, e1, e2, e3, e4⟩ := li _ (LedgerBytes.br_mem ch.len)
  have out : ∀ {k b v'}, g0.Le k → v.step theM c f.load k b = .ok v' → theU.run c f r k (bs ++ [b]) = some (v'.R.wider D) := fun {k _ v'} l y =>
    run_out ck (congrArg (Option.map _) (by rw [after_snoc, after_up l a1, Option.bind_some, y]; rfl : _ = some v')) l (.refl k)
  cases w with
  | inr w =>
    simp only [payH, Q.bind_assoc, Q.bind, closeH, List.zip_nil_left, List.foldr_nil]
    refine .map id (.mono (.le (qu theM c _ _ r bs v ch e _ g ms _ a1 p li e2 sn wl gd).toSure (by norm_num)) ?_)
    rintro b h _ - - ⟨⟨ch', y, u⟩, z⟩ k l1 l2
    exact ⟨_, out l2 (z k l1).choose_spec.1, ch', (parse_snoc p).trans y, u⟩
  | inl w =>
    obtain ⟨m, hm, two⟩ := kit_ok ck (Option.ite_none_right_eq_some.1 li).1.2.1.1
    have f2 := (ok_on (List.all_eq_true.1 ok _ m)).1
    obtain ⟨t0, t3⟩ := ok_armed (List.all_eq_true.1 ok _ m)
    obtain ⟨t1, t2⟩ := test3_ok t0
    have G : w.Guard _ _ _ _ := gd.2
    rw [limH, li, Option.elim_some, Wish.Guard, max_eq_right (le_min e1 (by decide)), max_eq_right e2, ← e3, ← e4] at G
    have go := thaw (k := g) ld py sh L ms a1 p li ⟨sn, (lt_min_iff.1 gd.1).2, wl⟩ G (np w rfl) rfl ((of_decide_eq_true n).1.trans (by norm_num))
      ⟨f2, t1, fun s l => ⟨two s l, F _ m s (two s l), t2 s (two s l), (t3 s (two s l)).1.1⟩⟩ _ rfl
    rw [← dev_eq f2, hm] at go
    simp only [payH, Q.bind_assoc, press_map, Q.bind] at go ⊢
    exact go.mono fun _ _ _ _ _ ⟨ch', pd, y⟩ k l1 l2 => ⟨_, out l2 (y k l1).2.choose_spec, ch', (parse_snoc p).trans (y k l1).1, pd⟩
attribute [local irreducible] Tables.blind Files.testHonest payH nextQ HX.close press parse Raws.check Raws.of devOf Q.Sure Dead after in
theorem thaws_of (ld : LedAny) (qu : QuietAny) (py : PayS) (sh : ShutS) : Thaws theN theH := by
  exact lives_gen theH dead_rare Dead.mono
    (fun _ f => ∀ fl ∈ (Raws.of f).load.k0 :: (Raws.of f).load.ks, ∀ s ≤ fl.x.two.toNat, (fl.on s).Full)
    (fun c f => le_trans (Pr_le fun r ⟨⟨_, _, ne⟩, n⟩ => have ok := (ok0 (f := Raws.of f) ne).2.1; ⟨ok, by_contra fun x => n fun fl m => by_contra fun y =>
      x ⟨fl, m, (ok_armed (List.all_eq_true.1 (Bool.and_eq_true_iff.1 ok).2 fl m)).1, y⟩⟩) (full_all c _)) (fun L c f ⟨_, _, w, _⟩ e => by
      cases w; cases e; simp only [Host.all, theH, payH, Q.bind_assoc]; exact next_bare.map.bind fun _ => by exact trivial)
    fun L c f r o ch g ms F p a gd np => liveH ld qu py sh F p a gd np
end ByteValidator
