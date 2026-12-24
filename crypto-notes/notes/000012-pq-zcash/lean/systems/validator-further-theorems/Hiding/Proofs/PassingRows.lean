import Hiding.Proofs.BodyTests
import Acceptance.AcceptanceProofs.DevicePress
/-! Bodies and wires that pass give calls on which all rows vanish. -/
open Finset
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 4000
namespace ByteValidator
open SealFront ReferenceRows LaidStringsModel
attribute [local irreducible] Tables.gw ApTab.words GW.w5 ApW.a5 Tables.pre Tables.ok Prog.wf segs GP.alg GP.hints GP.tie Opn.ok ApprovalWords.expand apPlaces H tab placesOf upTo
theorem testG_ok {T : Tables} {x co s} (h : testG T x co s) : let pl := placesOf 40 (co.drop T.n6); let b := GP.of pl (segs 624 (GP.wid T) s); let G := T.gw T.pre ⟨x, co, []⟩
    (x.Fits ∧ co.length = T.nco ∧ T.okW ⟨x, co, []⟩) ∧ GOk b x T (pl[·]!) ∧ b.alg x T G.w ∧ (b.hints x T G).all (·.toNat % 2 ^ 16 = 0) := by
  simp only [testG, sized, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨-, w⟩, f, c⟩, ow⟩, ⟨⟨⟨⟨⟨-, z⟩, ok⟩, d⟩, t⟩, al⟩, hn⟩ := h
  have low := Tables.low ow
  have v : ∀ q < 40, ∀ j < 14, (segs 624 (GP.wid T) s)[40 + 14 * q + j]!.length = [16, 2 * T.ns, 128 * T.NB - 16 - 2 * T.ns, 16].getD j 64 := fun q l j m => by
    rw [w _ (by omega), GP.wid, if_neg (by omega), if_neg (by omega), if_pos (by omega), show (40 + 14 * q + j - 40) % 14 = j by omega]
  refine ⟨⟨f, c, ow⟩, ⟨⟨⟨w 0 (by decide), w 1 (by decide), w 2 (by decide)⟩, fun i l h m => (w _ (by omega)).trans (by rw [GP.wid, if_neg (by omega), if_neg (by omega), if_neg (by omega)]),
    fun i l => (val_lt _).trans_eq (by rw [w _ (by omega), GP.wid, if_neg (by omega), if_pos (by omega)]; rfl)⟩, fun q l => ⟨?_, (z q l).2⟩, fun i l => ?_, t, d, ?_, fun q l => ⟨fun j m => ?_, ?_⟩⟩, al, hn⟩
  · have a := v q l 0 (by decide); have b := v q l 3 (by decide); have c := v q l 1 (by decide)
    simp only [GP.of, Opn.of, List.length_append, Nat.add_zero, List.getD_cons_succ, List.getD_cons_zero] at a b c ⊢; omega
  · interval_cases i
    exacts [w 3 (by decide), w 4 (by decide), w 5 (by decide), w 6 (by decide), List.length_append.trans ((congrArg₂ _ (w 7 (by decide)) (w 9 (by decide))).trans
      (show 25984 + 16 * T.DL = 16 * (1624 + T.DL) by omega)), w 10 (by decide)]
  · unfold Opn.ok at ok; exact (of_decide_eq_true ok).1
  · exact (v q l _ (by omega)).trans (List.getD_eq_default _ _ (by simp))
  · simp only [GP.of] at ok ⊢
    exact Opn.top_of ok (l.trans_eq (placesOf_len _ _).symm) (by have := (low.pl q l).1; simp only [Item.pl, List.getElem!_toArray] at this; omega)
theorem testA_ok {A : ApTab} {x : Stmt} {pc ac s} (h : testA A x.m x.g pc x.as ac s) (la : ac.length = 1454) : let e := AP.of A pc ac (segs 251 AP.wid s); let W := A.words x.as x.m x.g ac
    x.as.length = 180 ∧ AOk e pc x ((apPlaces (ac.drop 1232))[·]!) ∧ ApAlg (W.a2[·]!) W.p5 (e.o.rt pc) (msS 1 x.m (e.m 1)) (msS 2 x.m (e.m 2)) fun q => frame 28 0 (e.o.col q) := by
  simp only [testA, sized, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, List.map_cons, List.cons.injEq] at h
  obtain ⟨⟨⟨-, w⟩, ⟨l1, l2, l3, -⟩, -⟩, ok, d⟩ := h
  have p := ApprovalWords.places_ok (ac.drop 1232)
  have v : ∀ q < 37, ∀ j < 6, (segs 251 AP.wid s)[2 + 6 * q + j]!.length = [32, 286].getD j 64 := fun q l j m => by
    rw [w _ (by omega), AP.wid, if_neg (by omega), if_neg (by omega), if_pos (by omega), show (2 + 6 * q + j - 2) % 6 = j by omega]
  have y : ∀ c1 c2 t, let y := ApprovalWords.expand A pc c1 c2 (apPlaces (ac.drop 1232)) t
      y.1.length = 6016 ∧ y.2.1.length = 1616 ∧ sl y.1 3588 12 = zero 12 ∧ ∀ q < 37, y.2.2[q]!.length = 354 := fun c1 c2 t => by
    unfold ApprovalWords.expand
    refine ⟨by simp only [ApprovalWords.msg2, List.length_append, ApprovalWords.ubs_len, ApprovalWords.wbs_len, zero_len], ApprovalWords.wbs_len _ _, ?_, fun q l => ?_⟩
    · simp only [ApprovalWords.msg2, List.append_assoc]; rw [sl, List.drop_left' (show _ = 3588 from ApprovalWords.ubs_len 1794 _), List.take_left' (zero_len _)]
    · rw [getElem!_pos _ q (by simpa [p.1] using l), List.getElem_map]; exact ApprovalWords.ubs_len _ _
  have c : ∀ q < 37, ((AP.of A pc ac (segs 251 AP.wid s)).o.col q).length = 386 := fun q l => List.length_append.trans (congrArg₂ _ (v q l 0 (by decide)) ((y ..).2.2.2 q l))
  refine ⟨l3, ⟨⟨⟨w 0 (by decide), (y ..).1, (y ..).2.1⟩, c, (y ..).2.2.1⟩, d, ?_, fun q l => ⟨fun j m => (v q l _ (by omega)).trans (List.getD_eq_default _ _ (by simp)), ?_⟩⟩, ?_⟩
  · unfold Opn.ok at ok; exact (of_decide_eq_true ok).1
  · simp only [AP.of] at ok ⊢
    refine Opn.top_of ok (l.trans_eq p.1.symm) ?_
    have := p.2.2 _ (List.getElem_mem (l.trans_eq p.1.symm)); rw [getElem!_pos (apPlaces _) q (l.trans_eq p.1.symm)]; omega
  · have e : ac.take 416 ++ sl ac 416 816 ++ ac.drop 1232 = ac := by
      rw [sl, show 1232 = 416 + 816 from rfl, ← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]
    have fr : ∀ t i (u v : Str), frame t i (u ++ v) = u ++ (v ++ (zero ((264 - (u ++ v).length % 136) % 136) ++ le 7 (i + 2 ^ 51 * t))) := fun t i u v => by
      rw [frame, List.append_assoc, List.append_assoc]
    simp only [AP.of, Opn.rt, msS, if_true, Nat.reduceEqDiff, if_false] at c ⊢
    generalize et : _ ++ List.flatMap _ (List.range 37) = t at c ⊢
    have := fun z0 z1 z2 => ApprovalWords.expand_alg A (pc := pc) (as := x.as) (m := x.m) (c1 := ac.take 416) (c2 := sl ac 416 816) (c3 := ac.drop 1232) x.g t
      (salt := fun q => if q < 37 then (segs 251 AP.wid s)[2 + 6 * q]! else zero 32) (fun i => if i = 0 then z0 else if i = 1 then z1 else if i = 2 then z2 else zero 14 ++ le 7 (2 ^ 51 * 28))
      (by simp [sl, *]) fun q => by split; exacts [v q ‹_› 0 (by decide), zero_len _]
    simp only [e, if_true, Nat.reduceEqDiff, if_false] at this
    rw [fr, fr, fr]
    refine SealProver.alg_congr (fun q l => ?_) (this _ _ _)
    rw [if_pos l, frame, c q l, List.append_assoc]
    exact (List.append_assoc ..).symm
/-- Check and chap pass on y, at the coins of i. -/
def Passed (fl : Files Lib) (i : Item) (y : Str × Str) : Prop := testG fl.tb i.st i.co y.1 ∧
  (i.pair → i.ac.length = 1454 ∧ testA fl.x.ap i.st.m i.st.g ((y.1.drop 1728).take 112) i.st.as i.ac y.2)
theorem passed_laid {fl : Files Lib} (ok : fl.Full) {i y} (h : Passed fl i y) : ∃ b e, LaidWords fl i b e ∧ callsP fl.tb fl.x.ap i y = layOf fl.tb i b e := by
  obtain ⟨⟨f, -, ow⟩, o, al, co⟩ := testG_ok h.1
  have x := ok.2.1.1
  simp only [PFile.fixedOk, Bool.and_eq_true, decide_eq_true_eq] at x
  rw [show fl.tb.gw fl.tb.pre ⟨i.st, i.co, []⟩ = fl.tb.gw fl.tb.pre i by unfold Tables.gw; rfl] at al co
  refine ⟨_, _, ⟨⟨f, ow⟩, by simpa only [Item.pl, List.getElem!_toArray] using o, (GP.alg_iff _ _ _ _ x.1.1.1.1.1.2).1 al, (GP.hints_iff ..).1 co, fun p => ?_⟩, rfl⟩
  have := testA_ok (h.2 p).2 (h.2 p).1
  rw [← pc_at fl.tb] at this
  rw [if_pos p]
  exact ⟨⟨this.1, (h.2 p).1⟩, this.2⟩
end ByteValidator
#print axioms ByteValidator.passed_laid
