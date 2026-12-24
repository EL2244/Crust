import NextBlock.Proofs.ListCalls
/-! Strings with all columns give strings with paths. -/
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option maxRecDepth 4000
namespace ByteValidator
open LaidStringsModel LaidStrings SealProver
attribute [local irreducible] H frame two zero le tab tn name apPlaces placesOf msS ColOk ApTab.words Tables.gw Tables.okW List.range
theorem full_rt {D lv lf col} {pl : List ℕ} (pc) (d : 0 < D) (h : ∀ p < 64 * 2 ^ D, lv p = H (lf p)) : (Opn.full D lv col pl).rt pc = rtS pc (H ∘ lf) D ∧
    (∀ t < 64, ((Opn.full D lv col pl).top t).length = 64) ∧ ∀ q, pl[q]! < 64 * 2 ^ D → lf pl[q]! = frame 28 0 (col q) → LaidOpenings.At (.full D lv col pl) D q pl[q]! := by
  have := full_ok (col := col) (pl := pl) d fun p l => (congrArg _ (h p l)).trans (H_len _)
  refine ⟨congrArg (frame _ _ <| pc ++ ·) (List.flatMap_congr fun t m => ?_), fun t l => (this.1 t l).1 ▸ (this.1 t l).2, fun q l e => this.2 q l ((h _ l).trans (congrArg H e))⟩
  rw [List.mem_range] at m
  exact (this.1 t m).1.trans (tn_congr D t fun p l => h p (l.trans_le (mul_comm 64 _ ▸ Nat.mul_le_mul_left _ m)))
theorem pick_rise {n} {o : List ℕ} (s : o.Pairwise (· < ·)) (l : ∀ p ∈ o, p < n) : (List.range n).filter (· ∈ o) = o :=
  ((List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (s.imp ne_of_lt)).2 fun a => by simpa using l a).eq_of_pairwise (fun _ _ _ _ a b => absurd a b.not_gt)
    (List.pairwise_lt_range.filter _) s
theorem MadeByStrings.laid {fl i b e y} (h : MadeByStrings fl i b e) (hy : i.pair → y = e.reply (apPlaces (i.ac.drop 1232))) :
    LaidWords fl i (b.gp (placesOf 40 (i.co.drop fl.tb.n6))) (shownA y.toArray (apPlaces (i.ac.drop 1232))) := by
  obtain ⟨⟨ow, io, lt⟩, o, al, co, ap⟩ := h
  have pq : ∀ q : ℕ, (i.pl fl.tb)[q]! = (placesOf 40 (i.co.drop fl.tb.n6))[q]! := fun q => List.getElem!_toArray
  simp only [LaidWords, pq] at lt co ⊢
  generalize placesOf 40 _ = pl at *
  obtain ⟨rt, tp, pt⟩ := full_rt (D := 10) (lv := ((tab 65536 (H ∘ b.cs))[·]!)) (col := ((tab 40 (b.col pl[·]!))[·]!)) (pl := pl) b.pc (by decide) fun p l => tab_get _ l
  replace rt : (b.gp pl).o.rt (b.gp pl).pc = b.rt := rt
  have cl : ∀ q < 40, (b.gp pl).o.col q = b.col pl[q]! := fun q l => tab_get _ l
  have ms : ∀ j < 7, (b.gp pl).ms i.st j = b.ms i.st j := fun j l => congrArg _ (tab_get _ l)
  have c : ∀ j < 7, (b.gp pl).c i.st j = b.c i.st j := fun j l => by
    induction j with
    | zero => rw [GP.c, GP.c1d, rt]; rfl
    | succ j ih => rw [GP.c, GS.c, ih (by omega), ms _ l]
  have sh : ∀ j < 7, ∀ h, (b.gp pl).sh i.st j h = b.sh i.st j h := fun j l h => by
    induction h with
    | zero => exact c j l
    | succ h ih => rw [GP.sh, GS.sh, ih]; rfl
  have ln := o.len.1
  simp only [List.map, List.cons.injEq, and_true] at ln
  have w : ∀ t, t + 64 ≤ 1696 → name (sl (b.c i.st 0) (64 + t) 64) = name (sl b.po t 64) := fun t l => by
    have nx : i.st.nx.length = 32 := congrArg (·[7]!) io.1.2.1
    rw [GS.c, sl_frame (by simp [ln, nx]; omega), ← sl_drop, ← List.append_assoc, List.drop_left' (by simp [ln, nx]), sl, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp; omega), sl]
  refine ⟨⟨io.1, ow⟩, ⟨⟨ln, fun j _ h _ => o.len.2.1 j h, fun j _ => o.len.2.2 j⟩, fun q l => cl q l ▸ ⟨(o.col _).1, fun j u v => (o.col _).2 j u (by omega)⟩,
    fun j l => (congrArg _ (tab_get _ (by omega))).trans (o.m j l), decide_eq_true ⟨⟨(o.tie.n0 0 (by decide)).2.trans (w 0 (by decide)), (o.tie.n0 1 (by decide)).2.trans (w 64 (by decide)),
      o.tie.a.2.trans (w 256 (by decide)), o.tie.a'.2.trans (w 320 (by decide))⟩, ?_⟩, fun j l => sh j l 3 ▸ o.d j l, tp, fun q l => pt q (lt q l) (congrArg _ (cl q l).symm)⟩,
    ?_, fun q l => by rw [ms 1 (by decide), ms 6 (by decide), cl q l]; exact co q l, fun p => ?_⟩
  · split
    exacts [⟨(o.tie.n1 ‹_› 0 (by decide)).2.trans (w 128 (by decide)), (o.tie.n1 ‹_› 1 (by decide)).2.trans (w 192 (by decide))⟩, o.y1 ‹_›]
  · rw [rt, c 0 (by decide)]
    constructor <;> simp (disch := decide) only [ms]
    exacts [al.c1, al.c2a, al.c2b, al.c3, al.c4]
  obtain ⟨k, a⟩ := ap p
  obtain ⟨n, -, l⟩ := ApprovalWords.places_ok (i.ac.drop 1232)
  rw [hy p, AS.reply, pick_rise ((ApprovalWords.rise _).imp fun _ => by omega) l]
  generalize apPlaces _ = pa at *
  generalize hY : List.toArray _ = Y
  have y0 : Y[0]! = e.key ∧ Y[1]! = e.m 1 ∧ Y[2]! = e.m 2 := hY ▸ ⟨List.getElem!_toArray, List.getElem!_toArray, List.getElem!_toArray⟩
  have yc : ∀ q < 37, (shownA Y pa).o.col q = e.col pa[q]! := fun q u => by
    show Y[1027 + q]! = _
    rw [← hY, List.getElem!_toArray, getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by simp), getElem!_pos pa q (by omega)]
    simp [show 1027 + q - 1027 = q by omega]
  obtain ⟨rt, tp, pt⟩ := full_rt (D := 4) (lv := (Y[3 + ·]!)) (lf := e.cs) (col := (Y[1027 + ·]!)) (pl := pa) b.pc (by decide) fun p u => by
    rw [← hY, List.getElem!_toArray, Nat.add_comm]; exact map_get _ _ u
  replace rt : (shownA Y pa).o.rt b.pc = e.rt b.pc := rt
  have ln := k.len.1
  simp only [List.map, List.cons.injEq, and_true, ← y0.1, ← y0.2.1, ← y0.2.2] at ln
  refine ⟨⟨io.2.2.2.1.trans (if_pos p), io.2.2.2.2.trans (if_pos p)⟩, ⟨⟨ln, fun q u => yc q u ▸ k.len.2.1 _, (congrArg (sl · _ _) y0.2.1).trans k.len.2.2⟩, fun j u => (k.d j u).trans ?_, tp,
    fun q u => pt q (l _ (getElem!_pos pa q (by omega) ▸ List.getElem_mem _)) (congrArg _ (yc q u).symm)⟩, ?_⟩
  · interval_cases j <;> simp only [AP.c, AS.c, AS.ms, show (b.gp pl).pc = b.pc from rfl, rt] <;> simp only [shownA, Nat.reduceAdd, y0]
  · rw [show (b.gp pl).pc = b.pc from rfl, rt, show (shownA Y pa).m 1 = _ from y0.2.1, show (shownA Y pa).m 2 = _ from y0.2.2]
    exact alg_congr (fun q u => congrArg _ (yc q u).symm) a
end ByteValidator
#print axioms ByteValidator.MadeByStrings.laid
