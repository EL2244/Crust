import PlainWords.PlainEquivalence
import LedgerRules.RegistryClosedLinked
import LedgerRules.RegistryWideBlocks
/-! What the circuits of the registry mean. Apart from safeH (a round error of 2^-160) and hist (one ideal cipher on the history slice), no coin, no ideal hash. The premise on the files z is the test recOk (recWide for committed tables) at the parameters testCfg; z.d, z.e, ct are advice. -/
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace PlainRecursion
open LedgerRules.ChainCircuits Kit CompiledCircuits CompiledCircuits.DerivationTables CompiledCircuits.FrameRows LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.Safe List
open CompiledCircuits.Cfg (Asg)
def testInst : Inst := testCfg.instQ rfl testCfg.chid QuadByteHash.p12
theorem oe : testInst.o = testOps := congrArg (fun p => opsQuadK 1 p p QuadByteHash.p12) chid_eq
instance : Like testInst.o := oe ▸ inferInstance
/-- the node's record: key, header key, header words, rank of the leaves, bytes in the pool and in blocks (the 81 KB build), id of the seal -/
def rg (key : W4) : Rgy := ⟨encW key, kA, 175, 1, 80864, 59840, 65⟩
section
variable {o : LedgerRules.Ops W4} [Like o] (n : o.num = numW) {key a : W4} {p : Pack W4} {ev : List UInt8}
include n
attribute [local irreducible] H Kit.chid kA FrameRows.kh ByteBridge.hash digest dig
theorem opens_eq (h : ∀ y ∈ p, y.2.2 = a) : LedgerRules.RecursiveRows.opens o testCfg.P p = (p.map fun y => cells a y.1).map fun b => (opens b).map hv := by
  rw [map_map]; refine map_congr_left fun y m => ?_
  simp only [h y m, cells_eq n, opens, map_flatMap, map_cons, map_nil, LedgerRules.RecursiveRows.word, dC_eq, fC_eq, Function.comp, hv, show ∀ x, (dC x).1 = 25 from fun _ => rfl, show ∀ x, (fC x).1 = 26 from fun _ => rfl, hH (o := o) (t := 25) (by decide), hH (o := o) (t := 26) (by decide)]
theorem hdr_eq (h : ∀ y ∈ p, y.2.2 = a) (u : p.length ≤ 4095) : hdr o (rg key) true a (LedgerRules.RecursiveRows.opens o testCfg.P p) ev = head key (stamp (p.map fun y => cells a y.1) a).1 ev := funext fun i => by
  rw [hdr, tree1, top_eq _ (by rw [length_map, LedgerRules.RecursiveRows.opens, length_map]; exact u), opens_eq n h, hH (by decide)]; simp only [map_map, Function.comp_def, word_eq, head, stamp]; rfl
theorem dig_eq (h : ∀ y ∈ p, y.2.2 = a) (u : p.length ≤ 4095) : digest o (rg key) true a (LedgerRules.RecursiveRows.opens o testCfg.P p) ev = dig (head key (stamp (p.map fun y => cells a y.1) a).1 ev) := by
  rw [digest_eq, hdr_eq n h u]; unfold dig; rfl
omit n in
theorem anc_eq (h : ∀ y ∈ p, y.2.2 = a) (u : p ≠ []) : anc o p = a := by obtain _ | ⟨y, r⟩ := p; exacts [(u rfl).elim, h y (.head _)]
/-- the node's test of a stamp in a block is Check -/
theorem check_iff {Vf} : nodeR o testCfg.P (rg key) true ev Vf p = true ↔ Check key Vf p ev := by
  have l : ∀ b, ((opens b).map hv).length = 2 * b.length := fun b => by induction b <;> simp_all [opens]; omega
  have f : ∀ a, (∀ y ∈ p, y.2.2 = a) → (form o (rg key) true a (LedgerRules.RecursiveRows.opens o testCfg.P p) ev = true ↔ a ≠ .z ∧ p ≠ [] ∧ p.length ≤ 4095 ∧ (∀ y ∈ p, y.1.As ≠ []) ∧
      let ws := ((p.map fun y => cells a y.1).flatMap opens).map hv; ws.Nodup ∧ .z ∉ ws ∧ ev.length = 59840) := fun a h => by
    simp only [form, rg, opens_eq n h, zo, Bool.and_eq_true, Bool.not_eq_true', all_eq_true, forall_mem_map, l, isEmpty_eq_false_iff, ← length_pos_iff, cells, length_map, length_range, bne_iff_ne, decide_eq_true_eq, beq_iff_eq, if_true,
      contains_eq_mem, decide_eq_false_iff_not, ← flatMap_def, map_flatMap, Nat.mul_mod_right, and_true, Nat.mul_pos_iff_of_pos_left Nat.two_pos]
    tauto
  simp only [nodeR, Check, Bool.and_eq_true, all_eq_true, beq_iff_eq]
  refine ⟨fun ⟨⟨a, b⟩, c⟩ => ?_, fun ⟨a, b1, b2, b3, b4, b5, b6, b7, c⟩ => ?_⟩
  · obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := (f _ a).1 b; exact ⟨_, b1, b2, b3, fun y m => ⟨a y m, b4 y m⟩, b5, b6, b7, dig_eq n a b3 ▸ c⟩
  · have h := fun y m => (b4 y m).1
    cases anc_eq (o := o) h b2; exact ⟨⟨h, (f _ h).2 ⟨b1, b2, b3, fun y m => (b4 y m).2, b5, b6, b7⟩⟩, dig_eq n h b3 ▸ c⟩
end
/-- THE PLAIN WORDS ARE THE MODEL'S, at its byte instance: V, S at r = 16, lifts, facts of a body, the node's test, no collision -/
theorem model : (∀ Au x w, (R testOps testCfg.P (CachedHistory.outQuad testCfg.P true 13 8) Au (.v x) (.v [] w)).isSome ↔ VOut x w (H 27 [hv (dC x), x.anc]) ∧ Picks x w) ∧ (∀ Hs D sg x w, Signed testOps testCfg.P Hs sg 4 1 D 16 x w ↔ SAny D sg x w) ∧
    (∀ L a b, (∃ ls, ls ⊆ L ∧ unlift testOps testCfg.P a ls = some b) ↔ Lifted L a b) ∧ (∀ (b : Body W4) a, b.facts testOps testCfg.P a = (cells a b).flatMap fun c => [.v c.1, .s c.2]) ∧
    (∀ key Vf p ev, nodeR testOps testCfg.P (rg key) true ev Vf p = true ↔ Check key Vf p ev) ∧ ∀ D : List Call, (∀ a ∈ D, a.1 < 64 ∨ 68 < a.1) → (NC testOps.H (zero testOps) D ↔ Clean D) :=
  ⟨fun _ _ _ => v_iff, fun _ _ _ _ _ => s_iff, fun _ _ _ => lift_iff, cells_eq rfl, fun _ _ _ _ => check_iff rfl, fun _ => clean⟩
/-! Decoders: functions of a list l of (id, table). Words, numbers and bits are linear forms of a table; a signature is read off its rows. -/
variable (z : Fs) (l : List (ℕ × Asg))
def steps : List (StStep W4) := (DerivationTables.pool testCfg z testInst l).flatMap (·.2.2)
def decV (t : ℕ × Asg) : VIn W4 U Bool := if t.1 = 10 then vin testCfg z.e t.2 else pin testCfg z.d t.2
def decG : List (WordSigSet.Sig TowerField.K) := l.flatMap fun t => (sgs testCfg z.d t.1 t.2).map (WordSigSet.sigOf (.of realC (encW chid) WordSigSet.std) realC)
def cal : List Call := (steps z l).flatMap (·.calls testInst.o 4 1) ++ l.flatMap fun t => if t.1 = 10 then calC testCfg z.e testInst 0 10 t.2 else if t.1 = 5 then [] else calP testCfg z.d testInst.o 0 t.1 t.2
/-- tables meet the rows of their ids, and each child slot is shown by a later table -/
def Linked : Prop := (∀ t ∈ l, t.1 ∈ ids ∧ Rows z.b z.d.xb t.1 t.2) ∧ Links (l.map (ob testCfg z.b z.d.f true))
/-- V holds on a table of pay (5) or val (10) at an anchor that lifts to a; S holds on a leaf of rl -/
def Held (D : List Call) (a : W4) (c : Cell) : Prop := let us := (steps z l).flatMap (·.base)
  (∃ t ∈ l, (t.1 = 5 ∨ t.1 = 10) ∧ let (x, w) := decV z t; x = { c.1 with anc := x.anc } ∧ Lifted (lifts us) a x.anc ∧ VOut x w (H 27 [hv (dC x), x.anc]) ∧ Picks x w) ∧ ∃ w, .s c.2 w ∈ us ∧ SAny D (SgnChain (decG z l)) c.2 w
/-! The history proof inside pay. -/
noncomputable def decH (x : List TowerField.K) (W : ℕ → ℕ → TowerField.FF) : List Rd := (ChildWeights.tabOf 14 chid x W).rows.map rd
theorem holdsH {x W} (h : (ChildWeights.tabOf 14 chid x W).Holds) : Reads (decH x W) (ChildWeights.port x) := fun j l u => by
  let X := ChildWeights.port x; let r := fun j : ℕ => (⟨[w4 X (6 + 6 * j)], [X (10 + 6 * j)], [X (11 + 6 * j) == 1], []⟩ : Row W4 U Bool)
  have z : ∀ y ∈ ((range 8).map r).zipIdx, y.2 < 8 ∧ y.1 = r y.2 := fun y m => by
    have := mem_zipIdx_iff_getElem?.1 m; rw [getElem?_map, Option.map_eq_some_iff] at this
    obtain ⟨i, p, q⟩ := this; obtain ⟨v, rfl⟩ := List.getElem?_eq_some_iff.1 p; exact ⟨length_range (n := 8) ▸ v, by rw [← q, getElem_range]⟩
  have := ChildWeights.child_inner (o := testOps) (ports := (range 8).map r) okP wi h fun y m => by rw [(z y m).2]; exact ⟨(z y m).1, rfl, rfl, id⟩
  exact h_plain this (r j, j) (mem_zipIdx_iff_getElem?.2 (by rw [getElem?_map, getElem?_range l]; rfl)) (beq_iff_eq.2 u)
/-- HISTORY: bits that meet the rows of the history proof decode to chains of reads -/
theorem rowsH {x W} (b : ∀ n i, TowerProofs.Bit (W n i)) (e : ∀ j < 8, ChildWeights.port x (11 + 6 * j) = 0 ∨ ChildWeights.port x (11 + 6 * j) = 1) (h : (HiddenChild.RH chid).Rows x W) : Reads (decH x W) (ChildWeights.port x) := holdsH (ChildWeights.holds HiddenChild.gen b e h)
abbrev tx := HiddenChild.text (HiddenChild.SP chid)
noncomputable abbrev pH := MaskedVerifierText.go tx (HiddenChild.Ar (HiddenChild.SP chid)) tx.sp 0 []
/-- the words s extend the run a, with a short mask and true arithmetic -/
def Ext (a : HiddenVerifierText.Bd) (s : Asg) : Prop := HiddenVerifierText.On s a ∧ s tx.mc &&& .ofNat 64 (2 ^ 64 - 2 ^ tx.jm) = 0#64 ∧ HiddenChild.Ar (HiddenChild.SP chid) s
def stm (s : Asg) : List TowerField.K := (HiddenChild.pc tx).map s
/-- bit i of line n of a table f of 32-bit symbols -/
noncomputable def unpack (f : ℕ → TowerField.FF) (n i : ℕ) : TowerField.FF := TowerProofs.HiddenFolds.cd (f (TowerProofs.OracleLayers.gath (ChildWeights.kap 12 2) (i / 2 ^ 5 + 2 ^ 10 * n))) (i % 2 ^ 5)
/-- the true BLAKE3 calls (length 64, flags 27) on the inputs of the blocks of w -/
def own (w : Asg) (c : TowerProofs.Rows.In × TowerProofs.Rows.Out) : Prop := MaskedVerifierText.RB c ∧ ∃ b < 3904, c.1 = MaskedVerifierText.zin w b
theorem lims (p : W4) : (encW p).l.map (·.toNat) = HiddenChild.chid p := rfl
theorem child_eq : testCfg.child = HiddenChild.SP chid := congrArg HiddenChild.pinned ((lims _).trans (congrArg HiddenChild.chid chid_eq))
theorem S_eq : testCfg.Sb = .of realC (encW chid) WordSigSet.std := congrArg (fun p => WordSigSet.Set.of realC (encW p) WordSigSet.std) chid_eq
theorem drop4 : ∀ {l : List TowerField.K} {y q}, (CompiledCircuits.grp l).map decW = y :: q → q = (CompiledCircuits.grp (l.drop 4)).map decW
  | _ :: _ :: _ :: _ :: _, _, _, h => (cons.inj h).2.symm
  | [], _, _, h | [_], _, _, h | [_, _], _, _, h | [_, _, _], _, _, h => nomatch h
theorem shows {w : VWit W4 U Bool} {s : ℕ → TowerField.K} {X : ℕ → U} (l : w.hist.length = 12) (t : wordsQuad (val testInst.o) w.hr (w.hist.take 8) = (CompiledCircuits.grp (HiddenChild.shown (HiddenChild.SP chid) s)).map decW) (x : ∀ i < 55, X i = ⟨s (193 + i)⟩) : Shows w X := by
  unfold Kit.Shows Kit.port; generalize w.hist = h, w.hr = r at l t
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ : ∃ a b c d e f g i z, h = a :: b :: c :: d :: e :: f :: g :: i :: z := match h, l with | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  simp only [CompiledCircuits.wordsQuad, on2, obits, rw_eq, Row.n, Row.b, ocN, ocB, HiddenChild.shown, HiddenChild.SP, HiddenChild.pinned, SignatureRow.R, take_succ_cons, take_zero, flatMap_cons, flatMap_nil, cons_append, nil_append, append_nil, range, range.loop,
    map_cons, map_nil, flatten_cons, flatten_nil, CompiledCircuits.grp, decW, cons.injEq, W4.mk.injEq, Nat.reduceMul, Nat.reduceAdd, Nat.mul_zero, Nat.add_zero, show ((0 : U) = ⟨0⟩) = True from eq_true rfl, and_true] at t
  refine ⟨by simp only [Kit.w4, x, Nat.reduceAdd, Nat.reduceLT, Nat.zero_add, Nat.add_zero, t], fun j l => ?_⟩
  interval_cases j <;> simp only [Kit.w4, x, Nat.reduceAdd, Nat.reduceMul, Nat.reduceLT, Nat.mul_zero, Nat.add_zero, getD_cons_succ, getD_cons_zero, t]
theorem rb_fn (z y y') (a : MaskedVerifierText.RB (z, y)) (b : MaskedVerifierText.RB (z, y')) : y = y' := by
  obtain ⟨u, ⟨⟩, ⟨⟩, ⟨⟩, lo, hi, r, e⟩ := a; obtain ⟨u', ⟨⟩, ⟨⟩, ⟨⟩, lo', hi', r', e'⟩ := b
  cases e; cases e'; rw [r.1.trans r'.1.symm, r.2.trans r'.2.symm]
abbrev Tg (D : List Call) : Prop := ∀ a ∈ D, (a.1 < 64 ∨ 68 < a.1) ∧ a.1 < 1044
theorem tg_pairs : ∀ l, Tg (pairs l).2
  | _ :: _ :: r => forall_mem_cons.2 ⟨by simp, tg_pairs r⟩ | [] | [_] => nofun
theorem tg_join : ∀ n l, Tg (join n l).2
  | n + 1, _ :: _ :: _ => forall_mem_append.2 ⟨tg_pairs _, tg_join n _⟩ | 0, _ | _ + 1, [] | _ + 1, [_] => by simp [join]
theorem tg_chain : ∀ l y, Tg (chain y l).2
  | [], _ => nofun | _ :: r, _ => forall_mem_cons.2 ⟨by simp, tg_chain r _⟩
theorem tg_stamp (s a) : Tg (stamp s a).2 := forall_mem_cons.2 ⟨by simp, forall_mem_append.2 ⟨by unfold top; split; exacts [nofun, tg_chain _ _],
  forall_mem_flatMap.2 fun _ _ => forall_mem_append.2 ⟨tg_join _ _, forall_mem_flatMap.2 fun _ _ => by simp [dC, fC]⟩⟩⟩
theorem tg_ev {o} : ∀ p x, Tg (evL o x p)
  | [], _ => nofun | s :: p, _ => forall_mem_cons.2 ⟨by unfold CachedHistory.st; split <;> simp [CachedHistory.ca], tg_ev p _⟩
theorem tg_val {o P v} : Tg (valL o P v) := forall_mem_cons.2 ⟨by simp [CachedHistory.cr], forall_mem_cons.2 ⟨by simp, forall_mem_append.2
  ⟨forall_mem_flatMap.2 fun _ _ => forall_mem_cons.2 ⟨by simp [LedgerRules.ChainCircuits.ancC, DomainTagNumber.an], forall_mem_map.2 fun _ _ => by simp [DomainTagNumber.sp]⟩, forall_mem_flatMap.2 fun _ _ => forall_mem_cons.2 ⟨by simp [CachedHistory.Un.c], tg_ev _ _⟩⟩⟩⟩
attribute [local irreducible] valL in
theorem tg_10 (w) : Tg (calC testCfg z.e testInst 0 10 w) := forall_mem_cons.2 ⟨by simp [opnL, tagC], forall_mem_cons.2 ⟨by simp [oL], forall_mem_cons.2 ⟨by simp [oL], forall_mem_append.2 ⟨tg_val, tg_val⟩⟩⟩⟩
theorem tg_P {i} (n : i ≠ 5) (w) : Tg (calP testCfg z.d testInst.o 0 i w) := by
  unfold calP; rw [if_neg n, append_nil]; exact forall_mem_append.2 ⟨forall_mem_map.2 fun _ _ => by simp, forall_mem_map.2 fun _ _ => by simp⟩
theorem ncx {D} (t : Tg D) (h : NC testInst.o.H (zero testInst.o) D) : NC testInst.x.o.H (zero testInst.x.o) D :=
  ⟨fun a p b q e => h.inj a p b q (by rwa [x_other _ (t a p).2.ne, x_other _ (t b q).2.ne] at e), fun a p e => h.nz a p (by rwa [x_other _ (t a p).2.ne] at e)⟩
/-- not Clean is a break of BLAKE3: the listed calls have distinct inputs -/
theorem inputs (s a) : let D := (stamp s a).2 ++ cal z l; ∀ x ∈ D, ∀ y ∈ D, tagBlock 1 chid 0 x.1 ++ x.2 = tagBlock 1 chid 0 y.1 ++ y.2 → x = y := by
  have t : ∀ x ∈ (stamp s a).2 ++ cal z l, x.1 < 2000 := forall_mem_append.2 ⟨fun x m => by have := tg_stamp _ _ x m; omega, forall_mem_append.2 ⟨forall_mem_flatMap.2 fun v _ x m => by have := st_t2 v x m; omega,
    forall_mem_flatMap.2 fun v _ x m => by split_ifs at m with i j; exacts [by have := tg_10 z _ x m; omega, (nomatch m), by have := tg_P z j _ x m; omega]⟩⟩
  refine fun x p y q e => Prod.ext ?_ (cons.inj (cons.inj e).2).2
  have := congrArg (·.c.toNat) (cons.inj e).1; have u := t x p; have v := t y q; simp only [UInt64.toNat_ofNat'] at this; omega
variable {z l} {key : W4} (t : recOk testCfg z key = true)
include t
attribute [local irreducible] shOk txOk frOk cacOk rowsOk HiddenChild.text HiddenChild.checkAsk HiddenChild.okAll OmPolyForm.omOk CompiledPolyTest.omOk Rel.checkCL MaskedVerifierText.go MaskedVerifierText.check HiddenChild.zs H Kit.chid QuadByteHash.p12 ByteBridge.hash Cfg.H Par.chid glueC tableC
theorem pay_tests : let q := z.d.q; let T := tableC (z.b 5); cut.R.checkCL testInst.cv [testCfg.H] (z.b 5) 3904 z.d.j false q.p.1 q.p.2 [q.gh] = true ∧ (pc q.p).take 4 = (pc (z.d.f 5)).take 4 ∧
    HiddenChild.checkAsk (HiddenChild.SP chid) T 3904 (index T).find ((pc q.p).drop 4) q.hm q.he.1 q.he.2 = true ∧ HiddenChild.okAll (HiddenChild.chid chid) = true ∧ OmPolyForm.omOk (HiddenChild.SP chid) = true := by
  have a := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 ((parts t).2.2 5 (by decide))).2).2).1
  have k := a.1; simp only [okQ, Cfg.checkQ, Bool.and_eq_true, child_eq] at k
  exact ⟨k.1.1.1.1.2, of_decide_eq_true a.2, k.1.1.1.2, k.1.2, (CompiledPolyTest.omOk_eq _).symm.trans k.2⟩
attribute [local irreducible] testInst in
/-- PAY, with the history slice read in any function B and other calls real: V holds, and the history verifier accepts on calls in B a statement that shows V's ports -/
theorem payB {B} (fn : ∀ z y y', B (z, y) → B (z, y') → y = y') {w} (s : (ob testCfg z.b z.d.f true (5, w)).Sat (MaskedVerifierText.Hy B)) : let (x, u) := decV z (5, w); (VOut x u (H 27 [hv (dC x), x.anc]) ∧ Picks x u) ∧
    ∃ b, TowerProofs.ChildLayoutSteps.Ex B (MaskedVerifierText.hf tx) pH (MaskedVerifierText.hf tx).fd [] [] b ∧ Ext b (w ∘ z.d.q.hm.c) ∧ Shows u (ChildWeights.port (stm (w ∘ z.d.q.hm.c))) := by
  obtain ⟨k, -, k3, o1, om⟩ := pay_tests t
  obtain ⟨f', r1, r2⟩ := MaskedVerifierText.hy_fun fn
  have ec : cmpC realC = cmpC f' := by funext a b d e g; exact congrArg Prod.fst (real_graph _ _ _ _ _ _ _ (r2 _ _ _ _ _ fun s => absurd s.2 (by decide)))
  have r := testInst.real
  obtain ⟨_, _, ⟨b1, -, rfl⟩, b3, -⟩ := leaf_rows r1 ⟨r.de, r.ed, ec ▸ r.H, ec ▸ r.M, r.num, r.lt⟩ s.1 s.2.1 s.2.2 (cutQuad_ok (o := testInst.o) testCfg.vt_nat).natural k
  have v := (v_iff (o := testInst.o) (Au := box)).1 (Option.isSome_iff_exists.2 ⟨_, (R_v testCfg.P _).trans (if_pos (Bool.and_eq_true_iff.2 ⟨(VIn.shape_iff testCfg.P _ _).2 (Tr.vin.unit_ofVars _ _), (live_ok testCfg.P).1 b1⟩))⟩)
  have c := HiddenChild.checkAsk_sound k3; have h := tableC_holds s.2.2
  have e := c.2.2 w s.1 h
  obtain ⟨b, u, y⟩ := MaskedVerifierText.rows_ex (B := B) (fun _ _ _ _ _ _ y z => (if_pos ⟨rfl, by omega⟩).mp y) c.1 s.1 s.2.1 h fun _ => e.1
  refine ⟨v, b, y, u, shows ?_ ((drop4 b3).trans (congrArg (fun l => (CompiledCircuits.grp l).map decW) (map_drop.symm.trans e.2))) fun i l => congrArg UInt64.ofBitVec ((HiddenChild.fol o1 om e.1).1 i l).symm⟩
  have := congrArg length v.2.shape.2; rw [length_map] at this; exact this
/-- PAY under real BLAKE3 -/
theorem pay {w} (r : Rows z.b z.d.xb 5 w) : let (x, u) := decV z (5, w); (VOut x u (H 27 [hv (dC x), x.anc]) ∧ Picks x u) ∧
    ∃ b, TowerProofs.ChildLayoutSteps.Ex (own w) (MaskedVerifierText.hf tx) pH (MaskedVerifierText.hf tx).fd [] [] b ∧ Ext b (w ∘ z.d.q.hm.c) ∧ Shows u (ChildWeights.port (stm (w ∘ z.d.q.hm.c))) :=
  payB t (fun _ _ _ a b => rb_fn _ _ _ a.1 b.1) ⟨r.1, fun b c => ⟨fun x => ((r.2.1 b c).1 x).imp fun _ z => ⟨by unfold MaskedVerifierText.Hy; split; exacts [⟨⟨_, _, _, _, _, _, ‹MaskedVerifierText.Slice _ _›.1 ▸ z.1, rfl⟩, b, c, rfl⟩, z.1], z.2⟩, (r.2.1 b c).2⟩, r.2.2⟩
/-- the history verifier is sound round by round at 2^-160, for ONE table, decoded by erasures from the last message up -/
theorem safeH : pH.Safe (1 / 2 ^ 160) (fun T b => ∀ s, Ext b s → ∃ f, (∀ g, HiddenChild.DecW chid s T g ↔ g = f) ∧ let x := stm s
    (∀ j < 8, ChildWeights.port x (11 + 6 * j) = 0 ∨ ChildWeights.port x (11 + 6 * j) = 1) → Reads (decH x (unpack f)) (ChildWeights.port x)) [] := by
  obtain ⟨-, -, -, o1, om⟩ := pay_tests t
  exact TowerProofs.IOP.Safe.mono le_rfl (fun _ _ _ h s y => (h s y).imp fun _ ⟨a, b⟩ => ⟨fun _ => ⟨(·.one a), (· ▸ a)⟩, fun be => rowsH (fun _ _ => TowerProofs.HiddenFolds.cd_ex.choose_spec.1 _ _) be b⟩) (HiddenChild.know_sound o1 om)
attribute [local irreducible] HiddenChild.Got in
/-- the step below pay, ONE ideal cipher on the history slice with log G: off a rare event, each table of pay on G has its table f decoded from G, and each spend born before e has a chain of reads in it -/
theorem hist {Q : ℕ} (q : Q ≤ 2 ^ 131) : TowerProofs.ChildLayoutSteps.bun.ideal.Rare (fun G => ¬ ∀ w, (ob testCfg z.b z.d.f true (5, w)).Sat (MaskedVerifierText.Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ G))) → let (x, u) := decV z (5, w); let s := w ∘ z.d.q.hm.c
    ∃ f, HiddenChild.Got chid G s f ∧ ∀ y ∈ qs x u, y.1 → y.2.sp → birth y.2 < u.e → ∃ r, Run (decH (stm s) (unpack f)) u.hr (kaB 1 chid (mk y.2)) r ∧ r.lo ≤ birth y.2) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ 160) + 1 / 2 * Q ^ 2 / 2 ^ 256)) := by
  obtain ⟨-, -, k3, o1, om⟩ := pay_tests t
  refine TowerProofs.Ideal.rare _ (fun G => mt fun (g : Cfg.AllK chid G) w s => ?_) fun A b => (TowerProofs.Ideal.PrC_empty ..).trans_le (HiddenChild.child_know o1 om q A b)
  obtain ⟨v, -, -, -, h⟩ := payB t (g k3).1 s; obtain ⟨-, -, f, a, b⟩ := (g k3).2 w ⟨s.1, s.2.1, tableC_holds s.2.2⟩
  exact ⟨f, a, joined v.1 h (holdsH (b fun j l => by erw [(Prod.mk.inj (h.2 j l)).1]; cases (port _ j).1; exacts [.inl rfl, .inr rfl]))⟩
attribute [local irreducible] oneOk App2 FrameRows.Frm calC calP stP vin kA kT trap DerivationTables.Rows stamp StStep.calls LostP in
/-- STAMP. m = any header whose words 6..9 are the root of the bundles s under a, and whose digest a table of the pool shows. Then two headers collide or the trap is hit, or two listed calls collide or one gives 0, or every cell is held. -/
theorem stamp_held (r : Linked z l) {s a m y} (u : y ∈ l ∧ 4 < y.1) (e : dig m = Leaf.d4 y.2 169) (g : decW (Leaf.d4 m 6) = (stamp s a).1) : let D := (stamp s a).2 ++ cal z l
    LostP 1 chid (175, m) (DerivationTables.pool testCfg z testInst l) ∨ ¬ Clean D ∨ ∀ c ∈ s.flatten, c.1.g.length = 4 → Held z l D a c := by
  refine Classical.or_iff_not_imp_left.2 fun nl => Classical.or_iff_not_imp_left.2 fun nc c m g4 => ?_
  rw [not_not] at nc; obtain ⟨⟨-, g8⟩, -, k⟩ := parts t; obtain ⟨r, lk⟩ := r
  have n := fun x (m : x ∈ l) => nc.mono fun _ q => mem_append_right _ (mem_append_right _ (mem_flatMap.2 ⟨x, m, q⟩))
  have c5 : ∀ i ∈ ids, 4 < i → i ≠ 10 → i ∈ [5, 6, 7, 65, 8, 9, 11, 16, 17, 18, 19] := by decide
  have E : ∀ {Φ : O2 → Prop}, (∀ x ∈ l, 4 < x.1 → Φ (ob testCfg z.b z.d.f (x.1 != 10) x, kn x.1, DerivationTables.stp testCfg z testInst x)) → ∀ x ∈ DerivationTables.pool testCfg z testInst l, Φ x := fun h => forall_mem_map.2 fun x m => h x (mem_filter.1 m).1 (of_decide_eq_true (mem_filter.1 m).2)
  have G : ∀ x ∈ DerivationTables.pool testCfg z testInst l, GoodFrame testInst testCfg.P (CachedHistory.outQuad testCfg.P true 13 8) (SgnChain (decG z l)) (fun _ _ => false) (fun _ _ => false) 4 1 kA x := E fun ⟨i, w⟩ m p => by
    have j := r _ m; have f := fun b => (frame (p := b) (k _ j.1) j.2).2.1 p; have n := n _ m
    refine ⟨f _, ?_, rfl⟩
    by_cases q : i = 10
    · subst q; have n := (clean (o := testInst.o) fun a p => (tg_10 z w a p).1).2 n
      exact (valC rfl (by decide) (ncx (tg_10 z w) n) rfl n j.2 (f _) (cac t (by decide)) (Subset.refl _)).1
    rw [DerivationTables.stp, if_neg q, bne_iff_ne.2 q]; rw [if_neg q] at n
    by_cases q5 : i = 5
    · subst q5; unfold stP; exact (pay_app2 real_graph (j.2.sat rfl) (f _) testCfg.vt_nat (pay_tests t).1 (pay_tests t).2.1).1
    rw [if_neg q5] at n
    exact (appP (I := testInst) rfl ((clean (o := testInst.o) fun a p => (tg_P z q5 w a p).1).2 n) g8 rfl rfl (c5 _ j.1 p q) (k _ j.1) j.2 (Subset.refl _) fun σ v y h =>
      any_eq_true.2 ⟨_, mem_flatMap.2 ⟨_, m, mem_map_of_mem v⟩, S_eq ▸ h.2⟩).1
  have d := (derivedHeader (m := (175, _)) G (by rw [DerivationTables.pool, map_map]; exact links_cut k (Y := (4 < ·)) (q := (· != 10)) (by simp only [decide_eq_true_eq, bne_iff_ne]; omega) r lk)
    (mem_map_of_mem (mem_map_of_mem (mem_filter.2 ⟨u.1, decide_eq_true u.2⟩))) e).resolve_left fun x => nl (chid_eq ▸ Tied.lost tied rfl (by decide) x)
  have K : ∀ v ∈ steps z l, ∃ x ∈ l, v ∈ DerivationTables.stp testCfg z testInst x := fun v p => let ⟨x, a, b⟩ := mem_flatMap.1 p; E (Φ := fun x => v ∈ x.2.2 → _) (fun x m _ b => ⟨x, m, b⟩) x a b
  obtain ⟨⟨b, w, p, h⟩, w', p', h'⟩ := held (D := (stamp s a).2 ++ (steps z l).flatMap (·.calls testInst.o 4 1)) testInst.num ((clean (forall_mem_append.2 ⟨fun a p => (tg_stamp _ _ a p).1, forall_mem_flatMap.2 fun v _ a p => by have := st_t2 v a p; omega⟩)).2
    (nc.mono (append_subset.2 ⟨subset_append_left .., subset_append_of_subset_right _ (subset_append_left ..)⟩))) d.1 (fun v p _ q => mem_append_right _ (mem_flatMap.2 ⟨v, p, q⟩))
    (fun _ _ p => by obtain ⟨x, -, v⟩ := K _ p; unfold DerivationTables.stp at v; split at v; cases mem_singleton.1 v; exact stP_kind.1 _ _ v) (subset_append_left ..) (g ▸ d.2) c m g4
  refine ⟨?_, w', p', h'.mono (append_subset.2 ⟨subset_append_left .., subset_append_of_subset_right _ (subset_append_left ..)⟩)⟩
  obtain ⟨v, p, q⟩ := mem_flatMap.1 p; obtain ⟨x, i, j⟩ := K v p
  obtain ⟨i5, e⟩ : (x.1 = 5 ∨ x.1 = 10) ∧ decV z x = ({ c.1 with anc := b }, w) := by
    unfold DerivationTables.stp at j; unfold decV; split at j
    · next n => cases mem_singleton.1 j; have := Step.v.inj (mem_singleton.1 q); exact ⟨.inr n, (if_pos n).trans (Prod.ext this.1.symm this.2.symm)⟩
    · next n => have := stP_kind.2 _ _ (mem_flatMap.2 ⟨v, j, q⟩); exact ⟨.inl this.1, (if_neg n).trans this.2.symm⟩
  exact ⟨x, i, i5, by rw [e]; exact ⟨rfl, h⟩⟩
omit t in
/-- BLOCK, on committed tables (block matrices of the key, wide tables read as narrow ones): if Check passes and a seal shows each digest that Vf accepts, every cell of every body is held, or a break -/
theorem block {ct Vf p ev} (t : recWide testCfg z ct key = true) (r : ∀ x ∈ l, x.1 ∈ ids ∧ Real z.k z.b x.1 x.2) (k : Links (l.map (ob testCfg z.b z.d.f true))) (c : Check key Vf p ev) (e : ∀ y, Vf 65 3 y ev → ∃ w, (65, w) ∈ l ∧ y = Leaf.d4 w 169) :
    ∃ a, (∀ y ∈ p, y.2.2 = a) ∧ let s := p.map fun y => cells a y.1; let l := rdL z ct l; let D := (stamp s a).2 ++ cal z l
    LostP 1 chid (175, head key (stamp s a).1 ev) (DerivationTables.pool testCfg z testInst l) ∨ ¬ Clean D ∨ ∀ c ∈ s.flatten, Held z l D a c := by
  obtain ⟨a, -, -, -, h, -, -, -, v⟩ := c; obtain ⟨w, m, e⟩ := e _ v
  have ⟨t, o⟩ := Bool.and_eq_true_iff.1 t; have ⟨o, q⟩ := Bool.and_eq_true_iff.1 o
  refine ⟨a, fun y m => (h y m).1, (stamp_held (l := rdL z ct l) t ⟨forall_mem_map.2 fun x m => ⟨(r x m).1, (r x m).2.rows (parts t).2.1 o⟩, links_rd q k⟩ (y := (65, w)) ⟨mem_map.2 ⟨_, m, rfl⟩, (by decide : 4 < 65)⟩ e (testInst.real.de _)).imp_right
    (Or.imp_right fun f c m => f c m ?_)⟩
  obtain ⟨_, i, j⟩ := mem_flatten.1 m; obtain ⟨_, -, rfl⟩ := mem_map.1 i; obtain ⟨_, -, rfl⟩ := mem_map.1 j; rfl
#print axioms model
#print axioms inputs
#print axioms rowsH
#print axioms payB
#print axioms pay
#print axioms safeH
#print axioms hist
#print axioms stamp_held
#print axioms block
end PlainRecursion
