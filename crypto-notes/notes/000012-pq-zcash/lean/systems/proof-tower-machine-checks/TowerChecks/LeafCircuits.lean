import TowerChecks.PlainFromModel
import LedgerRules.ChildStepFree
import LedgerRules.ChildStepFromTests
import LedgerRules.NamedAssignment
import TowerBytes.ClaimLift
/-! What the two wallet (leaf) circuits mean, with no ideal hash. The one hypothesis on the circuit files is that they pass imageBase at the parameters c4; d, μ, g, a, f, aL, row are advice. The namespaces HiddenChild, HiddenVerifierText and HiddenFolds treat the history proof, which is hidden in the witness of V. -/
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace Kit
open LedgerRules.ChainCircuits CompiledCircuits CompiledCircuits.Cfg TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
/-! Decoders: each word, number and bit is a fixed linear form of the table w; a signature is read off its rows. -/
def shV : VIn E E E := (⟨(), (), (), (), (), (), (), .replicate 4 ((), (), ()), (), (), (), ()⟩, ⟨(), (), (), (), (), (), (), (), (), (), (), .replicate 4 ⟨(), (), (), (), (), (), (), (), (), blankP 57, .blank (0, 0, 0, 0)⟩,
  ⟨(), (), (), (), (), ()⟩, (), (), (), .replicate 8 (.blank (1, 1, 1, 0)) ++ .replicate 4 (.blank (0, 0, 8, 0))⟩)
def shS : SIn E E E := (⟨(), (), (), ()⟩, ⟨(), (), (), .replicate 4 (), (), (), [.blank (2, 1, 0, 0), .blank (2, 0, 0, 4), .blank (2, 0, 0, 4)]⟩)
def decV (d : AdTop) (w : Asg) : VIn W4 U Bool := Tr.vin.ofVars shV (wit d.L decW w)
def decS (d : AdTop) (w : Asg) : SIn W4 U Bool := Tr.sin.ofVars shS (wit d.L' decW w)
theorem decV_eq (d w) : decV d w = Tr.vin.ofVars (.blank c4.P cut.out) (wit d.L decW w) := congrArg (Tr.vin.ofVars · _) (rfl : shV = _)
theorem decS_eq (d w) : decS d w = Tr.sin.ofVars (.blank c4.P (quorum 2 4)) (wit d.L' decW w) := congrArg (Tr.sin.ofVars · _) (rfl : shS = _)
def decG (d : AdTop) (w : Asg) : List (ChainSigSet.Sig TowerField.K) := (sigs d.gs w).map (ChainSigSet.sigOf (.of realC (encW chid) ChainSigSet.std) realC)
noncomputable def decH (x : List TowerField.K) (W : ℕ → ℕ → TowerField.FF) : List Rd := (ChildWeights.tabOf 12 chid x W).rows.map rd
/-- HISTORY: a table of bits that meets the rows of the history proof decodes to runs of reads. No premise on the image. -/
theorem rowsH {x W} (b : ∀ n i, TowerProofs.Bit (W n i)) (e : ∀ j < 8, ChildWeights.port x (11 + 6 * j) = 0 ∨ ChildWeights.port x (11 + 6 * j) = 1) (h : (HiddenChild.RH chid).Rows x W) : Reads (decH x W) (ChildWeights.port x) := fun j l u => by
  let X := ChildWeights.port x; let r := fun j : ℕ => (⟨[w4 X (6 + 6 * j)], [X (10 + 6 * j)], [X (11 + 6 * j) == 1], []⟩ : Row W4 U Bool)
  have z : ∀ y ∈ ((List.range 8).map r).zipIdx, y.2 < 8 ∧ y.1 = r y.2 := fun y m => by
    have := List.mem_zipIdx_iff_getElem?.1 m; rw [List.getElem?_map, Option.map_eq_some_iff] at this
    obtain ⟨i, p, q⟩ := this; obtain ⟨v, rfl⟩ := List.getElem?_eq_some_iff.1 p; exact ⟨List.length_range (n := 8) ▸ v, by rw [← q, List.getElem_range]⟩
  have := ChildWeights.child_inner (o := oQ) (ports := (List.range 8).map r) okP wi (ChildWeights.holds HiddenChild.gen b e h) fun y m => by rw [(z y m).2]; exact ⟨(z y m).1, rfl, rfl, id⟩
  exact h_plain this (r j, j) (List.mem_zipIdx_iff_getElem?.2 (by rw [List.getElem?_map, List.getElem?_range l]; rfl)) (beq_iff_eq.2 u)
/-- the reference verifier of the history proof, its text of calls and its tree -/
noncomputable abbrev VH := MaskedVerifierText.VH (HiddenChild.RH chid) [TowerProofs.HiddenFolds.s1, TowerProofs.HiddenFolds.s2] TowerProofs.HiddenFolds.s0 64 6 54
abbrev tx := HiddenChild.text (HiddenChild.SP chid)
noncomputable abbrev tree := MaskedVerifierText.go tx (HiddenChild.Ar (HiddenChild.SP chid)) tx.sp 0 []
def Stm (a : HiddenVerifierText.Bd) (x : List TowerField.K) : Prop := ∃ s, (HiddenVerifierText.On s a ∧ s tx.mc &&& .ofNat 64 (2 ^ 64 - 2 ^ tx.jm) = 0#64 ∧ HiddenChild.Ar (HiddenChild.SP chid) s) ∧ x = (HiddenChild.pc tx).map s
/-- bit i of line n of a table f of 32-bit symbols; cd = coordinates (cd_ex) -/
noncomputable def unpack (f : ℕ → TowerField.FF) (n i : ℕ) : TowerField.FF := TowerProofs.HiddenFolds.cd (f (TowerProofs.OracleLayers.gath (ChildWeights.kap 10 2) (i / 2 ^ 5 + 2 ^ 10 * n))) (i % 2 ^ 5)
/-- one of the (at most 33: HiddenChild.list33) tables near the first tree decodes to the reads -/
def Near (T : List (TowerProofs.Tab (List TowerField.K))) (x : List TowerField.K) : Prop := ∃ u ∈ T[0]?, ∃ f, (MaskedVerifierText.L0 TowerProofs.HiddenFolds.s0 64 6 54 x).Cand TowerProofs.HiddenFolds.ptE 7 ((MaskedVerifierText.L0 TowerProofs.HiddenFolds.s0 64 6 54 x).orc [u] 0) f ∧
  ((∀ j < 8, ChildWeights.port x (11 + 6 * j) = 0 ∨ ChildWeights.port x (11 + 6 * j) = 1) → Reads (decH x (unpack f)) (ChildWeights.port x))
variable {σ τ ρ : Type} {m : ByteArray} {d : AdTop} {μ : HiddenVerifierText.Map} {g : Prog × Lay} {a : ListProofImage.Ad σ} {f : ℕ → AdF} {aL : ℕ → AdL τ ρ} {row : ℕ → ℕ} {pin : TowerProofs.Rows.D}
  (o : c4.imageBase m d μ g a f aL row pin = true)
theorem okc : c4.ok = true := by decide
def Ibase : Inst := c4.instQ rfl c4.chid QuadByteHash.p12
theorem F4 : c4.Fit Ibase := fitInst rfl okc _ _
theorem oe : Ibase.o = oQ := congrArg (fun p => opsQuadK 1 p p QuadByteHash.p12) chid_eq
instance : Like Ibase.o := oe ▸ inferInstance
theorem lims (p : W4) : (encW p).l.map (·.toNat) = HiddenChild.chid p := rfl
theorem child_eq : c4.child = HiddenChild.SP chid := congrArg HiddenChild.pinned ((lims _).trans (congrArg HiddenChild.chid chid_eq))
theorem G_eq : c4.G = ChainSigSet.stm (.of realC (encW chid) ChainSigSet.std) := (if_neg (by decide)).trans ((if_pos rfl).trans (congrArg (fun p => ChainSigSet.stm (.of realC (encW p) ChainSigSet.std)) chid_eq))
theorem depth_fits (c p) : (ChainSigSet.Set.of c p ChainSigSet.std).d < 2 ^ 64 := show 71 < 2 ^ 64 by decide
attribute [local irreducible] Cfg.check checkP baseTop sec HiddenChild.text HiddenChild.checkAsk HiddenChild.okAll OmPolyForm.omOk CompiledPolyTest.omOk opn Cel MaskedVerifierText.go MaskedVerifierText.check HiddenChild.zs H chid QuadByteHash.p12 ByteBridge.hash Ibase ChainSigSet.Set.of ChainSigSet.stm Cfg.G Cfg.H Par.chid
include o
theorem kS : c4.check .s (sec m 17) (sec m 18) d.p' d.L' d.gs d.x' = true := laneS (Bool.and_eq_true_iff.1 o).2
theorem kV : c4.checkP (sec m 6) (sec m 7) d.p d.L d.gh d.x = true ∧ HiddenChild.checkAsk (HiddenChild.SP chid) (table (parse (sec m 7)) 8192) (parse (sec m 7)).NB (index (table (parse (sec m 7)) 8192)).find (d.p.port.map (·.2)) μ g.1 g.2 = true ∧
    HiddenChild.okAll (HiddenChild.chid chid) = true ∧ OmPolyForm.omOk (HiddenChild.SP chid) = true := by
  have k := (Bool.and_eq_true_iff.1 o).1
  simp only [checkC, Bool.and_eq_true, child_eq] at k
  exact ⟨k.1.1.1.1, k.1.1.1.2, k.1.2, (CompiledPolyTest.omOk_eq _).symm.trans k.2⟩
/-- the port Cel is the table of rows parsed from section 7 (V, id 8) or 18 (S, id 10) -/
theorem cel_iff (y w) : (Cel (opn m) 0 y w ↔ OnTab (table (parse (sec m 7)) 8192) (parse (sec m 7)).NB 8 y w) ∧ (Cel (opn m) 1 y w ↔ OnTab (table (parse (sec m 18)) 8192) (parse (sec m 18)).NB 10 y w) := by
  have x : exact (aB m true).ex = true := (partsCheck o).2
  have z : exact (aB m false).ex = true := Rel.exact (Bool.and_eq_true_iff.1 (parts F4 (kS o)).2.2.1).1
  have h := (Bool.and_eq_true_iff.1 o).2
  unfold baseTop headTop at h; simp only [Bool.and_eq_true, decide_eq_true_eq, List.map_cons, List.map_nil, List.cons.injEq] at h
  have u : (shpLane m 0).getD 7 0 = 8 := h.1.1.1.1.1.2.2.1
  have v : (shpLane m 1).getD 7 0 = 10 := h.1.1.1.1.1.2.2.2.1
  exact ⟨u ▸ (congrFun₂ (cel_leaf m true x) y w).to_iff.trans (cell_bytes x), v ▸ (congrFun₂ (cel_leaf m false z) y w).to_iff.trans (cell_bytes z)⟩
/-- S: a table of the S circuit decodes to an opening of its item, a witness and passing signatures -/
theorem rowsS {y w} (t : Cel (opn m) 1 y w) : SOk (decW y) (decS d w).1 (decS d w).2 (Sgn (decG d w)) := by
  obtain ⟨e, l, r, s⟩ := s_ok (Hs := c4.Hs) c4.au_nat (parts F4 (kS o)).2.2.1 ((cel_iff o y w).2.1 t)
  rw [decS_eq]
  rw [G_eq] at s
  rw [← e]
  exact ((s_plain (o := Ibase.o) c4.Hs).1 ⟨r, fun z u => have ⟨_, p, q⟩ := s z u; ⟨_, List.mem_map_of_mem p, ChainSigSet.met_verify _ (depth_fits ..) q⟩⟩).1
omit o in
theorem shows {w : VWit W4 U Bool} {s : ℕ → TowerField.K} {X : ℕ → U} (l : w.hist.length = 12) (t : wordsQuad (val Ibase.o) w.hr (w.hist.take 8) = (CompiledCircuits.grp (HiddenChild.shown (HiddenChild.SP chid) s)).map decW) (x : ∀ i < 55, X i = ⟨s (193 + i)⟩) : Shows w X := by
  unfold Shows port; generalize w.hist = h, w.hr = r at l t
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ : ∃ a b c d e f g i z, h = a :: b :: c :: d :: e :: f :: g :: i :: z := match h, l with | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  simp only [wordsQuad, on2, obits, rw_eq, Row.n, Row.b, ocN, ocB, HiddenChild.shown, HiddenChild.SP, HiddenChild.pinned, SignatureRow.R, List.take_succ_cons, List.take_zero, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil, List.range, List.range.loop,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, CompiledCircuits.grp, decW, List.cons.injEq, W4.mk.injEq, Nat.reduceMul, Nat.reduceAdd, Nat.mul_zero, Nat.add_zero, show ((0 : U) = ⟨0⟩) = True from eq_true rfl, and_true] at t
  refine ⟨by simp only [w4, x, Nat.reduceAdd, Nat.reduceLT, Nat.zero_add, Nat.add_zero, t], fun j l => ?_⟩
  interval_cases j <;> simp only [w4, x, Nat.reduceAdd, Nat.reduceMul, Nat.reduceLT, Nat.mul_zero, Nat.add_zero, List.getD_cons_succ, List.getD_cons_zero, t]
/-- V, with the calls of the history slice read in any function B and all other calls real BLAKE3: the table decodes to an opening of its item and a witness of V's clauses and of the ports;
    the text of the history verifier accepts on calls in B a statement x that shows these ports, and the reference verifier VH walks along -/
theorem rowsB {B} (fn : ∀ z y y', B (z, y) → B (z, y') → y = y') {y w} (t : Fill B (sec m 7) y w) : VOut (decV d w).1 (decV d w).2 (decW y) ∧
    ∃ b x, TowerProofs.ChildLayoutSteps.Ex B (MaskedVerifierText.hf tx) tree (MaskedVerifierText.hf tx).fd [] [] b ∧ Stm b x ∧ Shows (decV d w).2 (ChildWeights.port x) ∧ MaskedVerifierText.Rn tx (w ∘ μ.c) (· = x) tx.sp 0 [] VH := by
  rw [decV_eq]
  obtain ⟨k, k3, o1, om⟩ := kV o
  obtain ⟨f', r1, r2⟩ := MaskedVerifierText.hy_fun fn
  have ec : cmpC realC = cmpC f' := by funext a b d e g; exact congrArg Prod.fst (real_graph _ _ _ _ _ _ _ (r2 _ _ _ _ _ fun s => absurd s.2 (by decide)))
  have r := Ibase.real
  obtain ⟨b1, b2, b3⟩ := rel_sound (cutQuad_ok (o := Ibase.o) c4.vt_nat).natural r1 ⟨r.de, r.ed, ec ▸ r.H, ec ▸ r.M, r.num, r.lt⟩ (Bool.and_eq_true_iff.1 (partsP F4 k).2.1).1 t.1.1 t.1.2.1 t.1.2.2
  have sh : VIn.shape c4.P cut.out (Tr.vin.ofVars (.blank c4.P cut.out) (wit d.L decW w)) = true := (VIn.shape_iff c4.P _ _).2 (Tr.vin.unit_ofVars _ _)
  have c := HiddenChild.checkAsk_sound k3
  have e := c.2.2 w t.1.1 t.1.2.2
  obtain ⟨b, u, z⟩ := MaskedVerifierText.rows_ex (B := B) (fun _ _ _ _ _ _ y z => (if_pos ⟨rfl, z⟩).mp y) c.1 t.1.1 t.1.2.1 t.1.2.2 fun _ => e.1
  refine ⟨?_, b, _, z, ⟨_, u, rfl⟩, shows ?_ (e.2 ▸ b3) fun i l => congrArg UInt64.ofBitVec ((HiddenChild.fol o1 om e.1).1 i l).symm, HiddenChild.h2 o1 om _ e.1 u.2.1⟩
  · exact (b2.trans (congrArg decW t.2)) ▸ v_plain (o := Ibase.o) sh ((live_ok c4.P).1 b1)
  · simp only [VIn.shape, VWit.shape, Bool.and_eq_true, beq_iff_eq] at sh
    have := congrArg List.length sh.2.2; rw [List.length_map] at this; exact this
omit o in
/-- THE CHILD of a table w of V: the true BLAKE3 calls of its first n blocks that have length 64 and flags 27 -/
def own (n : ℕ) (w : Asg) (c : TowerProofs.Rows.In × TowerProofs.Rows.Out) : Prop := MaskedVerifierText.RB c ∧ ∃ b < n, c.1 = MaskedVerifierText.zin w b
omit o in
theorem rb_fn (z y y') (a : MaskedVerifierText.RB (z, y)) (b : MaskedVerifierText.RB (z, y')) : y = y' := by
  obtain ⟨u, ⟨⟩, ⟨⟩, ⟨⟩, lo, hi, r, e⟩ := a; obtain ⟨u', ⟨⟩, ⟨⟩, ⟨⟩, lo', hi', r', e'⟩ := b
  cases e; cases e'; rw [r.1.trans r'.1.symm, r.2.trans r'.2.symm]
theorem fill_own {y w} (t : Cel (opn m) 0 y w) : Fill (own (parse (sec m 7)).NB w) (sec m 7) y w :=
  have t := (cel_iff o y w).1.1 t
  ⟨⟨t.one, fun b c => ⟨fun x => ((t.bk b c).1 x).imp fun _ z => ⟨by unfold MaskedVerifierText.Hy; split; exacts [⟨⟨_, _, _, _, _, _, ‹MaskedVerifierText.Slice _ _›.1 ▸ z.1, rfl⟩, b, c, rfl⟩, z.1], z.2⟩, (t.bk b c).2⟩, t.rows⟩, t.pub⟩
/-- V under real BLAKE3 -/
theorem rowsV {y w} (t : Cel (opn m) 0 y w) : VOut (decV d w).1 (decV d w).2 (decW y) ∧
    ∃ b x, TowerProofs.ChildLayoutSteps.Ex (own (parse (sec m 7)).NB w) (MaskedVerifierText.hf tx) tree (MaskedVerifierText.hf tx).fd [] [] b ∧ Stm b x ∧ Shows (decV d w).2 (ChildWeights.port x) ∧ MaskedVerifierText.Rn tx (w ∘ μ.c) (· = x) tx.sp 0 [] VH :=
  rowsB o (fun _ _ _ a b => rb_fn _ _ _ a.1 b.1) (fill_own o t)
/-- the hash of the top's even items is the item hash of V -/
theorem item_hash (D A : W4) : TowerProofs.BlakeCipher.cvD (hashW (ws (sec m 3) 1024 8 ++ (encW D).l ++ (encW A).l)) = encW (H 27 [D, A]) := by
  have k := tagLift_it F4 (Bool.and_eq_true_iff.1 o).2
  have e : (opn m).m = m := by unfold opn; rfl
  have := (hsh_hash (opn m) (encW D) (encW A) _).2 rfl
  rw [k.2, e] at this
  exact (hsh_it k.1 this).trans (congrArg encW (Like.h (by decide) _))
omit o in
/-- safeH from the two tests that read no file -/
theorem safeH_of (o1 : HiddenChild.okAll (HiddenChild.chid chid) = true) (om : OmPolyForm.omOk (HiddenChild.SP chid) = true) : tree.Safe (1 / 2 ^ 140) (fun T b => ∀ x, Stm b x → Near T x) [] :=
  MaskedVerifierText.link (by positivity) (HiddenChild.mi8 o1) (φ := fun s x => x = (HiddenChild.pc tx).map s) (Φ := MaskedVerifierText.Near (HiddenChild.RH chid) TowerProofs.HiddenFolds.s0 64 6 54)
    (fun _ _ x _ ⟨s, y, e⟩ => by obtain ⟨_, rfl, u, p, f, q, r⟩ := x s y.1 y.2; exact e ▸ ⟨u, p, f, q, fun be => rowsH (fun _ _ => TowerProofs.HiddenFolds.cd_ex.choose_spec.1 _ _) be r⟩) _ _ _ _ _ _
    fun s _ y => ⟨MaskedVerifierText.VH_safe 64 6 54 (ChildWeights.num HiddenChild.gen (.inl rfl)) ⟨rfl, rfl, (by decide : 12 ≤ 20)⟩ TowerProofs.HiddenFolds.hcChild TowerProofs.HiddenFolds.mca_hcChild, HiddenChild.h2 o1 om s y.2 y.1⟩
/-- the transaction statement and its history, with the history protocol left unnamed: some tagged format N and verifier p, sound round by round, accept on the calls of each table of the transaction statement -/
theorem leafV : ∃ (N : TowerProofs.ChildLayoutSteps.HF) (p : TowerProofs.IOP (List TowerField.K) TowerProofs.ChildLayoutSteps.Cell (List TowerField.K) HiddenVerifierText.Bd) (S : HiddenVerifierText.Bd → List TowerField.K → Prop), p.Safe (1 / 2 ^ 140) (fun T b => ∀ x, S b x → Near T x) [] ∧
    let C := fun B y w => VOut (decV d w).1 (decV d w).2 (decW y) ∧ ∃ b x, TowerProofs.ChildLayoutSteps.Ex B N p N.fd [] [] b ∧ S b x ∧ Shows (decV d w).2 (ChildWeights.port x)
    (∀ y w, Cel (opn m) 0 y w → C (own (parse (sec m 7)).NB w) y w) ∧ ∀ B, (∀ z y y', B (z, y) → B (z, y') → y = y') → ∀ y w, Fill B (sec m 7) y w → C B y w :=
  ⟨_, _, Stm, safeH_of (kV o).2.2.1 (kV o).2.2.2, fun _ _ t => (rowsV o t).imp_right fun ⟨b, x, u, v, z, _⟩ => ⟨b, x, u, v, z⟩, fun _ fn _ _ t => (rowsB o fn t).imp_right fun ⟨b, x, u, v, z, _⟩ => ⟨b, x, u, v, z⟩⟩
omit o in
/-- shown ports have flags that are bits -/
theorem Shows.bit {w X} (s : Shows w X) : ∀ j < 8, X (11 + 6 * j) = 0 ∨ X (11 + 6 * j) = 1 := fun j l => by
  rw [(Prod.mk.inj (s.2 j l)).1]; cases (port w j).1; exacts [.inl rfl, .inr rfl]
/-! Converses. The table is named: off the planes it is the program Rel.asg on the witness and on the signatures or the history proof. -/
omit o in
def encS (d : AdTop) (i : SIn W4 U Bool) (z : List Asg) : Asg := (c4.R .s).asg Ibase.o realC Ibase.cv decW encW d.p' ((d.gs.map (·.1)).map (c4.G, ·)) d.x' off0 ((Tr.sin.flat i).fn .z 0 false) z (itemS (val Ibase.o) i.1) fun j => if j = 173 then .ofNat 64 10 else 0
omit o in
def encV (d : AdTop) (i : VIn W4 U Bool) (z : Asg) : Asg := c4.cut.R.asg Ibase.o realC Ibase.cv decW encW d.p [(c4.H, d.gh.1)] d.x off0 ((Tr.vin.flat (i.1, cutW (c4.m + c4.P.C) i.2)).fn .z 0 false) [z] (itemV (val Ibase.o) i.1) fun j => if j = 173 then .ofNat 64 8 else 0
/-- z = the variables of signatures that pass the signer's text (named_g: those of an honest device do) -/
theorem fullS {x w z} (h : SOk (itemS (val Ibase.o) x) x w fun _ _ => True) (s : List.Forall₂ (fun y s => c4.G.Met realC ((encW y.1).l ++ (encW y.2).l) s) (SIn.ports (val Ibase.o) c4.P (quorum 2 4) (x, w)) z) :
    ∃ u, Cel (opn m) 1 (encW (itemS (val Ibase.o) x)) u ∧ Io u (encS d (x, w) z) :=
  (named_s F4 (kS o) ((s_plain (o := Ibase.o) c4.Hs).2 ⟨h, rfl⟩).1 s 10 fun _ => 0).imp fun _ z => ⟨(cel_iff o _ _).2.2 z.1.1, z.2⟩
/-- z = the variables of a history proof that passes the verifier's text H -/
theorem fullV {x w l z} (r : LedgerRules.ChainCircuits.R Ibase.o c4.P c4.Hs c4.Au (.v x) (.v [] w) = some l) (h : c4.H.Met realC (limbsW (wordsQuad (val Ibase.o) w.hr (w.hist.take 8))) z) :
    ∃ u, Cel (opn m) 0 (encW (itemV (val Ibase.o) x)) u ∧ Io u (encV d (x, w) z) := (named_h F4 (n := 4096) (kV o).1 r h 8 fun _ => 0).imp fun _ z => ⟨(cel_iff o _ _).1.2 z.1.1, z.2⟩
#print axioms cel_iff
#print axioms rowsS
#print axioms rowsV
#print axioms rowsB
#print axioms rowsH
#print axioms leafV
#print axioms item_hash
#print axioms joined
#print axioms fin_nf
#print axioms fullS
#print axioms fullV
end Kit
