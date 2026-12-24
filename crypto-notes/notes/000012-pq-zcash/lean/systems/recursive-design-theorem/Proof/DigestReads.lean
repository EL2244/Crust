import Proof.AcceptanceForm
/-! The digest above the first tree is read; rows of a table; acc under another compression. -/
set_option linter.deprecated false
namespace ReadStatement.NodeTexts
open CompiledCircuits TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren RecursiveVerifier.ProductDecider RecursiveGate RecursiveGate.RootCheck GenericNodeText Cn TowerProofs RecursiveVerifier.WholeMessageStep
open DerivationTables (ids)
open CompiledCircuits.FrameRows (v4)
variable {V : Validator} {fl : List ByteArray} {Y : Fl} {A : Adv} {κ : W} {i : ℕ} {x : ByteArray} {y : Item} {v : Table} {f g : ReadStatement.Cf} {z : Shown} {ρ : Env} {C : NodeText.Cu → Prop} {G : RecursiveGate.Rg}
attribute [local irreducible] Wp in
theorem inv_u {P : Hp} {B Ms w} (O : P.Ok ρ B Ms) (o : Shw.okU w) (z : SzU w) (d l ky a) :
    Wp ρ B (verUL (qU w) w.s.gf (NodeText.sp w.s d) (lq w.l0) (w.ls.map lq) P l ky a) fun u => ∀ y ∈ u.2, (O.cl y.2.2 0).lo = D4 ρ y.2.1 := by
  have lv := lvu (Ω := O.whole (z0 := fun m => [FrameRows.xr (gk m 5) (gk a 5)]) ⟨Unit, fun _ => (), default, fun _ j => (l.getD j default).1, fun _ j => (l.getD j default).2, fun _ l => route (((w.l0 :: w.ls).map (·.d)).getD l 0),
    fun _ l => ((NodeText.sp w.s d).w0 :: w.ls.map fun n : RecursiveVerifier.Ln => 3 * 2 ^ n.R).getD l 0⟩ () fun _ _ _ _ => rfl) _ _ 0 _ o.1 fun j _ => by rw [zero_add]; exact ⟨rfl, rfl⟩
  rw [verUL, verUH]; unfold SzU at z; refine .ite (fun c : w.s.k0 = 7 => ?_) fun c : ¬ w.s.k0 = 7 => ?_
  · unfold verUW; rw [if_pos c] at z; have zk : w.s.zk = false := by have := o.2.2; rw [if_pos c] at this; exact this.1
    wp wp_verWU (fun _ _ => []) a o ky ⟨c, z.1, z.2.1⟩ (by omega) ((show (NodeText.sp w.s d).w0 = w.s.R by simp [Sp.w0, NodeText.sp, zk, z.2.2.1]) ▸ lv) with ⟨f, rw, v2, v⟩, ⟨⟨-, i⟩, -⟩
    wp wp_any _ with _, -; wp wp_any _ with -, -; wp wp_any _ with _, -; wp wp_any _ with _, -; wp wp_any _ with -, -
    exact (wp_end i ..).mono fun _ e => e.1 ▸ fun y m => (i.2 y m).2
  · unfold verUN; rw [if_neg c] at z
    wp wp_verU (fun _ _ => []) a o ky z lv with ⟨f, rw, v2, v⟩, ⟨⟨-, i⟩, -⟩
    wp wp_any _ with _, -; wp wp_any _ with -, -; wp wp_any _ with _, -; wp wp_any _ with -, -
    exact (wp_end i ..).mono fun _ e => e.1 ▸ fun y m => (i.2 y m).2
theorem walk_rd {N : WholeMessageStep.Lay} {B u s} (en) (w : N.Walk B u s) : let Rd := fun d => ∃ e, B e ∧ WholeMessageStep.w4 (ms e.1) 0 = d
    (∀ y ∈ (view en u).1, Rd (y.2 0).lo ∨ (y.2 0).lo = s) ∧ ∀ y ∈ (view en u).1.dropLast, Rd (y.2 0).lo := by
  induction w with
  | nil => exact ⟨nofun, nofun⟩
  | cons _ m i =>
    have k := fun y n => (i.1 y n).elim id fun e => ⟨_, m, e.symm⟩; rw [view]; dsimp only; split
    · exact ⟨forall_mem_append.2 ⟨fun y n => .inl (k y n), forall_mem_singleton.2 (.inr rfl)⟩, by rw [dropLast_concat]; exact k⟩
    · exact ⟨fun y n => .inl (k y n), i.2⟩
theorem chn_bk (c k m a) : ∀ j, bk m a k ∈ (chn c k m a j).1 :: (chn c k m a j).2 | 0 => .head _ | j + 1 => .tail _ (chn_bk c k m a j)
theorem tr_bk (c k m) : ∀ h a n f, bk m (16 * a) k ∈ (tr c k m h a n f).1 :: (tr c k m h a n f).2
  | 0, _, _, _ => chn_bk ..
  | h + 1, a, n, f => by
    rw [RecursiveGate.tr]; split; exact tr_bk ..
    exact (mem_cons.1 (tr_bk c k m h a (2 ^ h) false)).elim (fun e => .tail _ (e ▸ .head _)) fun e => .tail _ (.tail _ (.tail _ (mem_append_left _ e)))
attribute [local irreducible] verUL in
theorem ver_rd {w d j n t} {m : Nm} (u : Sx.un (G.sh m.id) = some w) (o : Sx.Ok (G.sh m.id)) (z : Sz (G.sh m.id)) (a : G.key.l = vk ρ (v4 2).l) (b : vk ρ (xs j n) = m.x) : let r := ver x w d j n
    Sat ρ (fun _ => C) r.2 → 2 < r.1.2.length → ∀ e ∈ (shown i (r.1.2.map fun u => (vk ρ u.1, ofD (NodeText.V4 ρ u.2.1))) t).ds.head?, ∃ u, C u ∧ e = (ofCu u).p := by
  intro r s l e k; obtain ⟨_, p, -, q⟩ := (ver_ok u o z a b s).1.1; rw [Sx.Ok, u] at o; rw [Sz, u] at z
  obtain ⟨t, c, h⟩ := (walk_rd _ p).2 _ (by rw [q]; exact mem_of_getElem? (i := 1) (by rw [getElem?_dropLast, if_pos (by rw [length_map]; exact Nat.lt_sub_of_add_lt l), getElem?_map, getElem?_eq_getElem (Nat.lt_of_succ_lt l)]; rfl))
  refine ⟨_, c.2 _ (tr_bk ..), ?_⟩; replace h := h.trans (inv_u (hpO j _) o.1 z _ _ _ _ _ s _ (getElem_mem _))
  rw [shown] at k; dsimp only at k; rw [range_succ_eq_map] at k; simp only [map_cons, head?_cons, rootAt, getD_eq_getElem?_getD, getElem?_map, getElem?_eq_getElem (Nat.lt_of_succ_lt l), Option.mem_def, Option.some.injEq] at k
  exact k.symm.trans (congrArg (fun x => ofD (RecursiveGate.uD x)) h).symm
/-! Rows -/
theorem okN_sp (h : okN Y A = true) : ok Y = true ∧ (LedgerRules.BackendDecider.blkEq Y.k = true ∧ LedgerRules.BackendDecider.CarryBlocks.wideEq Y.k = true) ∧ ∀ i ∈ ids, one Y A i = true := by
  simpa only [okN, okA, par_eq, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, Array.forall_mem_map, mem_toArray, id, and_assoc] using h
attribute [local irreducible] LedgerRules.BackendDecider.CarryBlocks.wideOk LedgerRules.BackendDecider.CarryBlocks.wideEq LedgerRules.BackendDecider.blkEq tableC glueC LedgerRules.BackendDecider.CarryBlocks.rdW shOf chkC txt in
theorem rows_of (h : okN Y A = true) (m : i ∈ ids) {a w} : let G := Y.rg κ; RowsW (G.s i) (G.kl i) (Gm (G.C i)) (stm a) w → DerivationTables.Rows (S := shpR) Y.b A.d.xb i (nar A i w) ∧ ∀ j < 8, nar A i w (168 + j) = (stm a).getD j 0 := by
  intro G r; obtain ⟨h, b, c⟩ := okN_sp h; obtain ⟨⟨-, -, p1, p2, u, -⟩, -⟩ := ok_id h κ .empty m; have o := ok_rg h κ; have k := (o.2.2 _ m).2.2.1; obtain ⟨-, -, q1, q2, -⟩ := (lits_id i m).1
  have d := c i m; simp only [one, Bool.and_eq_true] at d; replace d := d.1.1.2; have l : capR i + (G.s i).zb ≤ 2 ^ (G.s i).nb := by rw [p1, p2, capR]; omega
  rw [(rg_sh m).2] at k r; unfold Rg.kl at r; simp only [nar, DerivationTables.Rows]; cases e : G.sh i <;> rw [e] at r u <;> simp only [← u, Sum.isRight, Bool.false_eq_true, if_true, if_false] at d ⊢
  · have := rows_end b.1 k r; exact ⟨⟨r.1 0 (by omega), fun j x => this.2.1 j ((Nat.add_lt_add_right x _).trans_le l), this.2.2⟩, r.1⟩
  · exact open_wide b.2 o.2.1 k d l r rfl
theorem calls_blk (n : Noded V) {k : Fin 512} (m : k.1 < 66) (l : 256 * capR k ≤ v.length) (u) (h : GenericNodeText.On (RecursiveGate.Blk (capR k) (nar A k (tabA k (v.getD · 0)))) u) : ofCu u ∈ V.calls fl ⟨y, k, v⟩ := by
  obtain ⟨_, _, -, j, a, b, c⟩ := h; refine mem_filterMap.2 ⟨j, mem_range.2 (by dsimp only; omega), ?_⟩
  have e : ∀ q < 14, (v.drop (256 * j + 166)).getD q 0 = ⟨RowChecker.blk (tabA k (v.getD · 0)) j (166 + q)⟩ := fun q s => by simp only [RowChecker.blk, tabA, getD_eq_getElem?_getD, getElem?_drop, ← add_assoc]; rw [if_pos (by omega)]
  generalize tabA _ _ = w at *
  have t : (∀ q < 14, q ≠ 1 → RowChecker.blk (nar A k w) j (166 + q) = RowChecker.blk w j (166 + q)) ∧ (RowChecker.blk w j 167).getLsbD 56 = true ∧ RowChecker.blk (nar A k w) j 167 &&& 0xff000000ff = RowChecker.blk w j 167 &&& 0xff000000ff := by
    unfold nar at b ⊢; split_ifs at b ⊢; swap; exact ⟨fun _ _ _ => rfl, b, rfl⟩
    refine ⟨fun q s r => LedgerRules.BackendDecider.CarryBlocks.rdW_same (by omega), ?_⟩
    simp only [RowChecker.blk, LedgerRules.BackendDecider.CarryBlocks.rdW, LedgerRules.BackendDecider.CarryBlocks.rdB, show (256 * j + 167) % 256 = 167 by omega, show (256 * j + 167) / 256 = j by omega, if_true] at b ⊢
    split_ifs at b ⊢; cases b; exact ⟨by rwa [BitVec.getLsbD_xor, show BitVec.getLsbD (2 ^ 63 : K) 56 = false by decide +kernel, Bool.xor_false] at b, BitVec.eq_of_getLsbD_eq fun q s => by
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, Bool.and_xor_distrib_right, (by decide +kernel : ∀ q < 64, ((2 ^ 63 : K).getLsbD q && (0xff000000ff : K).getLsbD q) = false) q s, Bool.xor_false]⟩; exact ⟨b, rfl⟩
  have g : ∀ (l : List U) q, l[q]! = l.getD q 0 := fun l q => by simp [getElem!_def]; cases l[q]? <;> rfl
  dsimp only; rw [g, g, if_pos ⟨n.2.2.1 _ _ _ m a, by rw [e 1 (by omega)]; exact t.2.1⟩, show u = _ from c, t.2.2]
  simp only [ReadStatement.w4, e, Nat.reduceAdd, Nat.reduceLT, ofCu, Leaf.d4, t.1 0, t.1 2, t.1 3, t.1 4, t.1 5, t.1 6, t.1 7, t.1 8, t.1 9, t.1 10, t.1 11, t.1 12, t.1 13, ne_eq, Nat.reduceEqDiff, not_false_eq_true]; rfl
/-! Another compression -/
variable {e e' : Tm → K}
theorem logged_cg {s : S} (k : ∀ t ∈ s.c.flatMap (·.2.a), e' t = e t) : logged e' s = logged e s := map_congr_left fun c m => by rw [map_congr_left fun t u => k t (mem_flatMap.2 ⟨c, m, u⟩)]
theorem proof_cg {T : Vt} (k : ∀ t ∈ outs (num y 8) (num y 7) T, e' t = e t) (s : ∀ t ∈ T.2.z, e' t = 0) (c : ∀ u ∈ logged e T.2, g u = f u) (a : proof Y f κ y T e = some z) : proof Y g κ y T e' = some z := by
  simp only [outs, forall_mem_append (l₂ := flatMap _ _), forall_mem_append (l₂ := blk _ _)] at k; obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := k; obtain ⟨b, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 a
  rw [proof, map_congr_left k1, map_congr_left k2, logged_cg k4, said_cg c, if_pos ⟨b.1, all_eq_true.2 fun t m => decide_eq_true (s t m), b.2.2⟩, map_congr_left fun u m => ?_]
  have := forall_mem_append.1 (forall_mem_flatMap.1 k3 u m); simp only [Leaf.D.l, forall_mem_cons] at this; simp only [mapD, map_congr_left this.1, this.2]
theorem step_sub {c X} (s : Fi) (q) : s.c ⊆ (step c X s q).c := by unfold step; split <;> first | exact Subset.refl _ | exact subset_append_right ..
theorem fill_cg {c c' X} : ∀ (l : List Ev) s, s.c ⊆ (l.foldl (step c X) s).c ∧ ((∀ u ∈ (l.foldl (step c X) s).c, ap5 c' u = ap5 c u) → l.foldl (step c' X) s = l.foldl (step c X) s)
  | [], _ => ⟨Subset.refl _, fun _ => rfl⟩
  | q :: l, s => have ⟨a, b⟩ := fill_cg (c' := c') l (step c X s q); ⟨fun _ m => a (step_sub s q m), fun k => by
    rw [foldl_cons, foldl_cons, ← b k]; congr 1; replace k := fun u m => k u (a m); unfold step at k ⊢; split at k <;> first | rfl | simp only [ev_cs fun u m => k u (mem_append_left _ m)]⟩
end ReadStatement.NodeTexts
