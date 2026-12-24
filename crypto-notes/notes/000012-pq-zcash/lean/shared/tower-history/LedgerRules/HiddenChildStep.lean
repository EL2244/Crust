import LedgerRules.ClosedEndStatements
import LedgerRules.HiddenChildClosedTest
import LedgerRules.PinnedChildStep
import LedgerRules.OmCompiledEquiv
import TowerProofs.ChildMcaCertificate
/-! THE STEP BELOW StepK, for V's hidden child. Model: calls on the child's slice of BLAKE3 are answered by an ideal cipher with log D; all other calls are real. -/
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum TowerProofs.HiddenFolds CompiledCircuits.MaskedVerifierText
theorem holds_congr {R T X X' pk Kp} (e : ∀ i < 54, X i = X' i) (h : ChildWeights.Tab.Holds ⟨R, T, X, pk, Kp⟩) : ChildWeights.Tab.Holds ⟨R, T, X', pk, Kp⟩ := by
  have s : ∀ i t a q k, ChildWeights.Tab.sum ⟨R, T, X', pk, Kp⟩ i (ChildWeights.pl t a q k) = ChildWeights.Tab.sum ⟨R, T, X, pk, Kp⟩ i (ChildWeights.pl t a q k) := fun i _ _ _ _ => List.foldr_ext _ _ _ fun z m _ => by
    obtain ⟨y, n, rfl⟩ := List.mem_map.1 m
    have := (by decide +kernel : ∀ e ∈ ChildWeights.terms, e.2.src = 3 → e.2.w < 54) y (List.mem_filter.1 n).1
    have : ChildWeights.Tab.word ⟨R, T, X', pk, Kp⟩ i y.2.w y.2.src = ChildWeights.Tab.word ⟨R, T, X, pk, Kp⟩ i y.2.w y.2.src := by
      generalize y.2.src = s at this; rcases s with _ | _ | _ | _ | _ | _ | _ <;> first | rfl | exact (e _ (this rfl)).symm
    simp only [ChildWeights.Tab.term, this]
  have u : ∀ n, ChildWeights.Tab.stSum ⟨R, T, X', pk, Kp⟩ n = ChildWeights.Tab.stSum ⟨R, T, X, pk, Kp⟩ n := fun n => by induction n with | zero => rfl | succ n ih => exact congrArg _ ih
  refine ⟨fun i a b d q f k g => ?_, (u _).trans (h.sum.trans ?_), h.add, h.bor⟩
  · have := h.eqn i a b d q f k g; unfold ChildWeights.Tab.Eqn at this ⊢; rwa [s, s, s]
  · have b : ∀ j < 8, ChildWeights.Tab.be ⟨R, T, X, pk, Kp⟩ j = ChildWeights.Tab.be ⟨R, T, X', pk, Kp⟩ j := fun j l => congrArg (· == 1) (e _ (by omega))
    simp only [ChildWeights.Tab.beW]; rw [b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7] <;> omega
/-- mutual correlated agreement at the three levels of the child's commitment; proved as mca_hcChild -/
def Mca : Prop := ∀ u ∈ [s0, s1, s2], MCA ptE (u.t * 2 ^ u.d) u.k u.a u.B
example : Mca := mca_hcChild
variable (c : Cfg)
abbrev Lg := Finset (Rows.In × TowerProofs.ChildLayoutSteps.Cell)
/-- T is decoded from D: the bits of one of the (at most 33) words near the first tree of an accepted transcript, read under the mask μ -/
def DecC (D : Lg) (μ : TowerField.K) (T : ℕ → ℕ → UInt64) : Prop := let t := HiddenChild.text c.child; let l := HiddenFolds.lv s0 (dec0 64) (rpM 6 μ s0); ∃ tr a f, (hf t).fmt.Acc (· ∈ D) () (TowerProofs.ChildLayoutSteps.norm (go t (HiddenChild.Ar c.child) t.sp 0 []) default) [] tr a ∧
  (∃ u ∈ ((hf t).fmt.tabs (· ∈ D) () tr)[0]?, l.Cand ptE 7 (l.orc [u] 0) f) ∧ T = (ChildWeights.tabOf 12 c.chid [] ((HiddenChild.RH c.chid).W f)).T
/-- w fills the file ex and shows y; calls on the slice are read in B -/
def Fill (B : Rows.In × Rows.Out → Prop) (ex : ByteArray) (y : Leaf.Dg) (w : Asg) : Prop := Tb (Hy B) (table (parse ex) 8192) (parse ex).NB w ∧ Leaf.d4 w 169 = y
/-- what StepK leaves is evidence for this step, under the real function -/
theorem fill_real {v e a y w} (x : exact a.ex = true) (z : (leafOf v e a).Cell y w) : Fill RB a.ex y w := have t := (cell_bytes x).1 z; ⟨real_hy ⟨t.one, t.bk, t.rows⟩, t.pub⟩
variable {c} {c0 ex : ByteArray} {p p' : Prog} {L L' : Lay} {gh g : Prog × Lay} {gs : List (Prog × Lay)} {x x' : Adv} {m : HiddenVerifierText.Map} {D : Lg} (h : c.ts = 1)
theorem inn_of {Kp σ T q f} (n : c.ts = 1 ∧ c.dQuad = 13 ∧ c.m = 8 ∧ c.K = 4096) (o : c.ok = true) (t : c.H.Met f (limbsW q) σ)
    (u : (∀ j < 8, σ (204 + 6 * j) = 0 ∨ σ (204 + 6 * j) = 1) → (c.tab Kp σ T).Holds) : c.cut.inn (c.instQ h c.chid Kp).o q (c.tab Kp σ T).rows := by
  have t := t.2; unfold cut cutP
  simp only [cutQuad, n, BEq.rfl]
  refine ⟨ChildWeights.rows_shape, ?_⟩
  rintro hr ports l rfl
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ : ∃ a b c d e f g h, ports = [a, b, c, d, e, f, g, h] := match ports, l with | [_, _, _, _, _, _, _, _], _ => ⟨_, _, _, _, _, _, _, _, rfl⟩
  have b : ∀ {b : Bool} {z}, z = ((val (opsQuadK c.nt c.chid c.chid Kp)).bits [b]).toBitVec → b = true → ((⟨z⟩ : UInt64) == 1) = true := by rintro _ _ rfl rfl; rfl
  replace t : (List.range 68).map (fun i => if i < 4 then σ (193 + i) else if (i - 4) % 8 < 6 then σ (193 + (6 + 6 * ((i - 4) / 8) + (i - 4) % 8)) else 0) = _ := t
  simp only [limbsW, wordsQuad, instQ, n2_quad, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, encW, Leaf.D.l, List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq,
    Nat.reduceLT, Nat.reduceSub, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Nat.lt_irrefl] at t
  have d : ∀ b : Bool, ((val (opsQuadK c.nt c.chid c.chid Kp)).bits [b]).toBitVec = 0 ∨ ((val (opsQuadK c.nt c.chid c.chid Kp)).bits [b]).toBitVec = 1 := fun | false => .inl rfl | true => .inr rfl
  replace u := u fun j l => by interval_cases j <;> simp only [Nat.reduceMul, Nat.reduceAdd, Nat.mul_zero, Nat.add_zero, t] <;> exact d _
  have := ChildWeights.child_inner (o := opsQuadK c.nt c.chid c.chid Kp) (ports := [_, _, _, _, _, _, _, _]) (c.ok_P o) (opsQuad_wired ..) u (by
    simp only [List.zipIdx, List.forall_mem_cons, tab, ChildWeights.w4, ChildWeights.Tab.be, Nat.reduceAdd, Nat.reduceMul, Nat.reduceLT, true_and, t, Nat.zero_add]
    exact ⟨⟨rfl, rfl, b rfl⟩, ⟨rfl, rfl, b rfl⟩, ⟨rfl, rfl, b rfl⟩, ⟨rfl, rfl, b rfl⟩, ⟨rfl, rfl, b rfl⟩, ⟨rfl, rfl, b rfl⟩, ⟨rfl, rfl, b rfl⟩, ⟨rfl, rfl, b rfl⟩, nofun⟩)
  rwa [show ChildWeights.w4 (c.tab Kp σ T).X 0 = hr by simp only [tab, ChildWeights.w4, Nat.reduceAdd, t]] at this
variable (ex L gh D) in
/-- every assignment that fills V's file has a decoded table, and with its rows it is a true V fact -/
def DownC : Prop := ∀ y w, Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ D)) ex (encW y) w → let σ := fun i => ev w (gh.2.var i); ∃ T, c.DecC D (σ 247) T ∧
  ((∀ j < 8, σ (204 + 6 * j) = 0 ∨ σ (204 + 6 * j) = 1) → (c.tab QuadByteHash.p12 σ T).Holds) ∧ VOk (c.instQ h c.chid QuadByteHash.p12) c.P c.Hs c.Au y (unitP c.cut L (fun _ => (c.tab QuadByteHash.p12 σ T).rows) w)
attribute [local irreducible] HiddenChild.text HiddenChild.checkAsk HiddenChild.okAll OmPolyForm.omOk CompiledPolyTest.omOk checkP
theorem okP (k : c.checkP c0 ex p L gh x = true) : c.ok = true := by unfold checkP at k; simp only [Bool.and_eq_true] at k; exact k.1.1.1.1
/-- THE STEP -/
theorem stepKid (k : c.checkC c0 ex p L gh x m g = true) (mca : Mca) {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (A : OP _ (Rows.In × TowerProofs.ChildLayoutSteps.Cell) γ)
    (hQ : ∀ ω, (A.calls (TowerProofs.ChildLayoutSteps.bun.ideal.ans ω)).length ≤ Q) : TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => ¬ DownC ex L gh (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅) h) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 140) + 1 / 2 * Q ^ 2 / 2 ^ 256) := by
  simp only [checkC, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at k
  obtain ⟨⟨⟨⟨k, k3⟩, sv⟩, o1⟩, om⟩ := k
  refine (Ideal.Pr_mono _ fun ω => mt fun d y w z => ?_).trans (HiddenChild.child_step (pk := c.chid) o1 ((CompiledPolyTest.omOk_eq _).symm.trans om) mca k3 q A hQ)
  obtain ⟨-, tr, a, x, f, ac, -, ab, ca, H⟩ := d.2 w z.1
  obtain ⟨f', r1, r2⟩ := hy_fun d.1
  have o := okP k; obtain ⟨n, k, -⟩ := partsP (fitInst h o c.chid QuadByteHash.p12) k
  simp only [List.cons.injEq, and_true] at n
  have ec : cmpC realC = cmpC f' := by funext a b d e g; exact congrArg Prod.fst (real_graph _ _ _ _ _ _ _ (r2 _ _ _ _ _ fun s => absurd s.2 (by decide)))
  have r := (c.instQ h c.chid QuadByteHash.p12).real
  obtain ⟨_, ⟨b1, b2, rfl⟩, b3, b4⟩ := relL_sound (cutQuad_ok (o := (c.instQ h c.chid QuadByteHash.p12).o) c.vt_nat).natural r1 ⟨r.de, r.ed, ec ▸ r.H, ec ▸ r.M, r.num, r.lt⟩ k z.1.1 z.1.2.1 z.1.2.2
  rw [List.take_of_length_le (List.drop_eq_nil_iff.1 b4)] at b3
  have px : ∀ i < 55, ChildWeights.port x i = ⟨ev w (gh.2.var (193 + i))⟩ := fun i l => by rw [sv i l, ev_vr, ab i l]; rfl
  replace H := fun b : ∀ j < 8, ev w (gh.2.var (204 + 6 * j)) = 0 ∨ ev w (gh.2.var (204 + 6 * j)) = 1 => holds_congr (fun i l => px i (by omega)) (H fun j l => by
    rw [px _ (by omega), show 193 + (11 + 6 * j) = 204 + 6 * j by omega]; exact (b j l).imp (congrArg _) (congrArg _))
  refine ⟨_, ⟨tr, a, f, ac, by rwa [MaskedVerifierText.L0, UInt64.ofBitVec.inj (px 54 (by omega))] at ca, rfl⟩, H, _, _, rfl, b2.trans (congrArg decW z.2), ?_⟩
  rw [show c.Hs = _ from if_neg (by omega)]
  exact (cutQuad_ok c.vt_nat).join _ _ _ ((VIn.shape_iff c.P _ _).2 (Tr.vin.unit_ofVars _ _)) ((live_ok c.P).1 b1) (inn_of h n o b3 H)
variable {h} {v e : Bool → ByteArray} {a : Bool → AdF} {W : List (Bool × Asg)} (d : DownC (a true).ex L gh D h)
include d
/-- The hypothesis hand says that the assignments that StepK decoded pass on logged calls (fill_real is the same under the real function) -/
theorem kids (hand : ∀ w, (true, w) ∈ W → ∀ y, (leafOf (v true) (e true) (a true)).Cell y w → Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ D)) (a true).ex y w) :
    ∃ tb, (∀ w, (true, w) ∈ W → ∀ y, (leafOf (v true) (e true) (a true)).Cell y w → c.DecC D (ev w (gh.2.var 247)) (tb w)) ∧ c.Kids gh v e a W QuadByteHash.p12 tb := by
  choose! T t using fun w (z : ∃ y, Fill _ _ y w) => d (decW z.choose) w z.choose_spec
  exact ⟨T, fun w m y z => (t w ⟨y, hand w m y z⟩).1, fun w m y _ z _ => (t w ⟨y, hand w m y z⟩).2.1⟩
variable (F : c.Fit (c.instQ h c.chid QuadByteHash.p12)) (ks : c.check .s (e false) (a false).ex p' L' gs x' = true)
variable (v L gh D) in
/-- each chain whose V items have assignments that pass on logged calls, and whose S items fill their file, is witnessed with tables decoded from the log -/
def EndC : Prop := ∀ Ln ch s W,
  (Led (c.instQ h c.chid QuadByteHash.p12) c.P c.Hs Ln ch s true fun y => ∃ w ∈ W, if w.1 then Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ D)) (a true).ex y w.2 else (leafOf (v false) (e false) (a false)).Cell y w.2) →
    ∃ X ⊆ W, ∃ tb : Asg → ℕ → ℕ → UInt64, (∀ w, (true, w) ∈ X → c.DecC D (ev w (gh.2.var 247)) (tb w)) ∧ End F ch (parts F ks).1 true (.inr ∘ unit2 c.P c.Au L' (unitP c.cut L fun w => (c.tab QuadByteHash.p12 (fun i => ev w (gh.2.var i)) (tb w)).rows)) (sigs gs ·.2) [] X
/-- From assignments that pass on logged calls to a witnessed chain, with no hypothesis that ties the log to real BLAKE3 -/
theorem floorC : EndC L gh D v F ks := fun _ _ _ W z => by
  classical
  choose! T t using fun w (z : Fill _ _ (Leaf.d4 w 169) w) => d (decW (Leaf.d4 w 169)) w z
  refine ⟨W.filter fun w => w.1 → Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ D)) (a true).ex (Leaf.d4 w.2 169) w.2, List.filter_sublist.subset, T, fun w m => (t w (of_decide_eq_true (List.mem_filter.1 m).2 rfl)).1,
    floor _ _ (gives (parts F ks).1) ?_ (z.mono fun y ⟨w, m, u⟩ => ⟨w, List.mem_filter.2 ⟨m, decide_eq_true fun b => have u := (if_pos b).mp u; u.2 ▸ u⟩, u⟩)⟩
  rintro ⟨_ | _, w⟩ - y u
  · exact unit2_ok (v := v) (c := e) (c.ok_P (parts F ks).1) c.au_nat (parts F ks).2.2.1 u nofun
  · obtain ⟨_, _, b, i, f⟩ := (t w (u.2 ▸ u)).2.2
    show UOk _ _ _ _ _ _ _ (.inr (unitP c.cut L (fun _ => (c.tab QuadByteHash.p12 (fun i => ev w (gh.2.var i)) (T w)).rows) w)) _
    rw [b]; exact ⟨rfl, i.trans (congrArg decW u.2), ⟨Option.isSome_of_eq_some f, nofun⟩, nofun⟩
omit d
theorem kid_end (k : c.checkC (e true) (a true).ex p L gh x m g = true) (mca : Mca) {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (A : OP _ (Rows.In × TowerProofs.ChildLayoutSteps.Cell) γ)
    (hQ : ∀ ω, (A.calls (TowerProofs.ChildLayoutSteps.bun.ideal.ans ω)).length ≤ Q) : TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => ¬ EndC L gh (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅) v F ks) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 140) + 1 / 2 * Q ^ 2 / 2 ^ 256) :=
  (Ideal.Pr_mono _ fun _ => mt (floorC · F ks)).trans (stepKid h k mca q A hQ)
#print axioms kid_end
#print axioms stepKid
#print axioms kids
#print axioms floorC
end CompiledCircuits.Cfg
