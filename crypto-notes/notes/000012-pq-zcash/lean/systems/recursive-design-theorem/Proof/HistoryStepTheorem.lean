import Proof.HistoryCheck
/-! The history proof: Step. -/
set_option linter.deprecated false
set_option maxRecDepth 8000
open Classical Finset
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace ReadStatement.HistoryProof
open ReadStatement.InnerProofs CompiledCircuits CompiledCircuits.MaskedVerifierText CompiledCircuits.HiddenChild TowerField TowerProofs TowerProofs.ChildLayoutSteps LedgerRules.ChainCircuits.ChildWeights
variable {pk : LedgerRules.ChainCircuits.W4} {C : Set Call} {V : Validator}
theorem seen {E D} (s : Sees bun E C D) : let f := cmp (E ·); (∀ z c c', (z, c) ∈ D → (z, c') ∈ D → c = c') ∧ Sub (Lq f C) (prim (· ∈ D)) ∧ ∀ z y c, Is z c → Kd c → (fst (· ∈ D) (z, y) ↔ ∃ u ∈ C, z = zc u ∧ y = eO (f u)) := by
  obtain ⟨ω, rfl, z1, z2, z3⟩ := s; generalize hf : (cmp fun x1 => ⇑(res ω x1)) = f; intro _
  have ce : ∀ u, BlakeCipher.outp (zc u).cv (bun.cell ω (own (zc u)).1 (own (zc u)).2) = eO (f u) := fun u => by rw [cell_own, ← hf]; rfl
  have pr : ∀ u ∈ C, prim (· ∈ D) (zc u, eO (f u)) := fun u x => have ⟨c, e⟩ := z2 u x; ⟨c, e, (congrArg (fun c : Cell => BlakeCipher.outp _ (c _)) (z1 _ e)).symm.trans (ce u)⟩
  have fn : ∀ z c c', (z, c) ∈ D → (z, c') ∈ D → c = c' := fun _ _ _ a b => (z1 _ a).symm.trans (z1 _ b)
  have hL : Sub (Lq f C) (prim (· ∈ D)) := by rintro u k p q _ _ ⟨⟨⟩, x⟩ -; exact pr _ x
  have br : ∀ z y c, Is z c → Kd c → (fst (· ∈ D) (z, y) ↔ ∃ u ∈ C, z = zc u ∧ y = eO (f u)) := fun z y c i d => ⟨fun ⟨e, x, w⟩ => by
      obtain ⟨u, rfl⟩ : ∃ u, zc u = z := ⟨⟨⟨c⟩, 0x1b00000040, eW.symm z.cv, eW.symm z.m0, eW.symm z.m1⟩, congrArg (Rows.In.mk _ · _ _) i.1.symm⟩
      have d := d.2; rw [← i.c] at d; obtain ⟨r, p, q⟩ := z3 _ x; replace p : zc u = (own r).1 := p
      have : u ∈ C := q u (by
        unfold TowerProofs.ChildLayoutSteps.own at p; split at p; swap; exact p
        rw [show TowerProofs.ChildLayoutSteps.kd (zc u).ct.c = 1 from (congrArg (TowerProofs.ChildLayoutSteps.kd ·.ct.c) p).trans (ix_tq (by unfold ix TowerProofs.ChildLayoutSteps.tx; omega)).2.2] at d; omega)
      obtain ⟨e', x', w'⟩ := ent _ _ (by omega) (pr u this); cases fn _ _ _ x x'; exact ⟨u, this, rfl, w.symm.trans w'⟩,
    by rintro ⟨u, x, rfl, rfl⟩; exact ent _ _ (by have := d.2; rw [i.c]; omega) (pr u x)⟩
  exact ⟨fn, hL, br⟩
/-- the model's decode of the trees under σ's steps is Reads -/
theorem decode_reads {t : MaskedVerifierText.Text} {f σ μ F x y} {D : Log _ Cell} {s : Shown} {c : List (List ℕ)} {cm : List ℕ} (one : σ 168 = 1#64) (w : Wk t σ (fun b => Leaf.BK (Lq f C) (RowChecker.blk σ b)) t.sp [] []) (tf : t.dp = t0.dp ∧ t.nc = t0.nc ∧ t.nw = t0.nw)
    (n : ¬ (hf t).sig.Col D) (br : ∀ z y c, Is z c → Kd c → (fst D (z, y) ↔ ∃ u ∈ C, z = zc u ∧ y = eO (f u))) (inj : C.InjOn (f · |>.1)) (c1 : c.map List.length = [21, 12, 12]) (c2 : 3 * (sh 2).k ≤ cm.length) (c3 : ∀ c ∈ cl, c.2 + 1 < t.sp.length)
    (cx : s.ctx = (c.flatten ++ cm).map (⟨σ ·⟩) ++ y) (mu : x.getD 54 0 = .ofNat 64 μ) (v1 : V.code s.kind = code (lv μ)) (v2 : V.pass s = pass (lv μ) s)
    (d : DecU [TowerProofs.HiddenFolds.s1, TowerProofs.HiddenFolds.s2] TowerProofs.HiddenFolds.s0 64 8 54 (((cl.map fun c => (List.range c.1).map fun i => (t.sp.map (·.b)).getD (c.2 + 1 - c.1 + i) 0).map (·.map (zin σ))).mapIdx ((hf t).fmt.tab D ())) (x, c.map fun c => t3 (c.map σ), cm.map σ) F) :
    ∃ v, Reads V f C s ((cl.map fun x => (t.sp.map (·.b)).getD x.2 0).map fun b => ofD (Leaf.d4 σ (256 * b + 184))) 0 v ∧ Reps (lv μ 0) 0 v F := by
  obtain ⟨a0, a1, a2, rfl⟩ := List.length_eq_three.1 ((List.length_map _).symm.trans (congrArg List.length c1))
  simp only [List.map, List.cons.injEq, and_true] at c1
  have gc : ∀ i < 45 + cm.length, (s.ctx.getD i 0).toBitVec = ((a0 ++ (a1 ++ (a2 ++ cm))).map σ).getD i 0 := fun i u => by
    rw [cx, List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_map]; simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  simp only [DecU, lvK, MaskedVerifierText.L0, List.map, TowerProofs.HiddenFolds.Dec, List.tail_cons, List.headD_cons, mu] at d; obtain ⟨g1, ⟨g2, b2, b1⟩, b0⟩ := d
  generalize hU : List.mapIdx _ _ = U at *
  exact reads v1 v2 (fun l u => ((lv_ok μ).1 l u).1) (lv_ok μ).2 (d := fun l => ofD (Leaf.d4 σ (256 * (t.sp.map (·.b)).getD (cl.getD l (0, 0)).2 0 + 184))) (T := fun l q => U[l]?.bind fun u => u (rpM 8 (.ofNat 64 μ) (sh l) q))
    (fun l u => by
      have z : let c := cl.getD l (0, 0); c ∈ cl ∧ cl[l]? = some c ∧ c.1 ≤ c.2 + 1 := by interval_cases l <;> simp [cl]
      have y := c3 _ z.1; have st := fun n => steps one w (n := n)
      have := opens (L := lv μ l) (N := MaskedVerifierText.hf t) (show MaskedVerifierText.sl t0 = MaskedVerifierText.sl t by unfold MaskedVerifierText.sl; rw [tf.1]) br inj (e := (cl.getD l (0, 0)).2 + 1 - (lv μ l).cm) (l := l) (p := rpM 8 (.ofNat 64 μ) (sh l)) (T := fun q => U[l]?.bind fun u => u (rpM 8 (.ofNat 64 μ) (sh l) q))
        (fun n x => (st n (by dsimp only [lv] at x; omega)).1) (fun i x => have := (st _ (by dsimp only [lv] at x ⊢; omega)).2.2.2; ⟨this.1.c, (congrArg TowerProofs.ChildLayoutSteps.kd this.1.c).symm.trans this.eq.2⟩)
        (fun q x => by dsimp only; rw [tf.1, tf.2.1, tf.2.2]; exact ⟨rfl, rfl, lv_sh μ u x⟩) fun q c => by
          rw [← hU, List.getElem?_mapIdx, List.getElem?_map, List.getElem?_map, z.2.1, List.map_congr_left fun i x => (st _ (by have := List.mem_range.1 x; dsimp only [lv] at this ⊢; omega)).2.2.1]
          simp only [Option.map_some, Option.bind_some, List.map_map]; exact Fmt.tab_iff _ n
      rw [show _ + _ - 1 = (cl.getD l (0, 0)).2 by dsimp only [lv]; omega, (st _ y).2.1] at this
      exact ⟨_, ⟨[_], .cons ⟨(st _ y).1.1, (st _ y).2.1⟩ .nil, rfl⟩, this⟩) (G := ([F, g1, g2, trunc (sh 2).k (dE (cm.map σ))].getD · 0))
    (fun i (u : i < (sh 2).k) => Eq.trans (congrArg iF (by
      have := fun j (x : j < 3) => (gc (3 * (15 + i) + j) (by omega)).trans (show _ = (cm.map σ).getD (3 * i + j) 0 by simp [List.getElem?_append_right, c1, show 3 * (15 + i) + j - 21 - 12 - 12 = 3 * i + j by omega, show 21 ≤ 3 * (15 + i) + j by omega, show 12 ≤ 3 * (15 + i) + j - 21 by omega, show 12 ≤ 3 * (15 + i) + j - 21 - 12 by omega])
      exact congr (congr (congrArg _ (this 0 (by omega))) (this 1 (by omega))) (this 2 (by omega)))) (if_pos u).symm) fun l u => by
      rw [← ((lv_ok μ).1 l u).2]; interval_cases l
      · rw [t3_eq (s.ctx.getD · 0) 7 0 (a0.map σ) (by simp [c1]) (fun i u => (gc _ (by omega)).trans (by simp [List.getElem?_append_left, c1, u]))] at b0; exact back (l := 0) (fun _ => rfl) b0
      · rw [t3_eq (s.ctx.getD · 0) 4 7 (a1.map σ) (by simp [c1]) (fun i u => (gc _ (by omega)).trans (by simp [List.getElem?_append_left, List.getElem?_append_right, c1, u]))] at b1; exact back (l := 1) (dcl_s μ 0) b1
      · rw [t3_eq (s.ctx.getD · 0) 4 11 (a2.map σ) (by simp [c1]) (fun i u => (gc _ (by omega)).trans (by simp [List.getElem?_append_left, List.getElem?_append_right, c1, u, show 33 + i - 21 = 12 + i by omega, show 21 ≤ 33 + i by omega]))] at b2; exact back (l := 2) (dcl_s μ 1) b2
theorem fin (k : KecEq) {σ : ℕ → K} {x : List K} {y w : List U} {μ F} (pt : ∀ {j}, j < 55 → σ (193 + j) = (y.getD (43 + j) 0).toBitVec) (fo : ∀ j < 55, σ (193 + j) = x.getD j 0) (h : ∀ j < 8, σ (204 + 6 * j) = 0 ∨ σ (204 + 6 * j) = 1)
    (q : Reps (lv μ 0) 0 w F) (r : (RH pk).Rows x ((RH pk).W F)) : ∀ r ∈ rows pk, r (asg y w (ins pk w)) = 0 := by
  have px : ∀ j < 55, port x j = y.getD (43 + j) 0 := fun j u => congrArg UInt64.ofBitVec ((fo j u).symm.trans (pt u))
  have be : ∀ j < 8, port x (11 + 6 * j) = 0 ∨ port x (11 + 6 * j) = 1 := fun j u => by
    rw [port, ← fo _ (by omega), ← Nat.add_assoc]; exact (h j u).imp (congrArg _) (congrArg _)
  refine ((sat_iff k y w).2 ⟨fun j u => ?_, holds_cg (fun j u => px j (by omega)) (tab_eq q ▸ holds HiddenChild.gen (fun _ _ => TowerProofs.HiddenFolds.cd_ex.choose_spec.1 _ _) be r)⟩)
  have := be j u; rw [px _ (by omega), ← Nat.add_assoc] at this; obtain e | e := this <;> rw [e] <;> decide
theorem out_f (X : Tx) (f σ) : (X.out f σ).ctx = X.cx.map (⟨σ ·⟩) ++ said f (X.calls σ) ∧ (X.out f σ).ds = X.ds.map (fun b => ofD (Leaf.d4 σ (256 * b + 184))) ∧ (X.out f σ).kind = ReadStatement.kd (X.kind + (σ 247).toNat) := ⟨rfl, rfl, rfl⟩
attribute [local irreducible] text zs MaskedVerifierText.go okS checkAsk ChildOpening.okH OmPolyForm.omOk CompiledPolyTest.omOk walk tx in
theorem step (v : Fits pk V) (k : KecEq) (w : World) : Le (fun fl _ E C => C.InjOn (cmp (E ·) · |>.1) ∧ ∃ y z, On (cmp (E ·)) C ((tx pk).acc · y = some z) ∧ ¬ Gives V (cmp (E ·)) C fl y z) (1 / 2 ^ 123) (1 / 2 ^ 244) := by
  refine (bad_le w (text (SP pk)) (Ar (SP pk)) fun σ U => ∃ f, DecW pk σ U f ∧ (RH pk).Rows ((pc (text (SP pk))).map σ) ((RH pk).W f)).mono (fun fl _ E C ⟨i, y, z, a, g⟩ D s => by_contra fun n => g ?_) le_rfl le_rfl
  obtain ⟨a, m⟩ := on_iff.1 a; obtain ⟨h, e⟩ := acc_iff.1 a; obtain ⟨fn, l, br⟩ := seen s; obtain ⟨⟨k1, k2⟩, -, rt, c1, c2, c3⟩ := ok_sp h.1
  have ar := ar_iff.1 h.2.2.2.2.1; have fo := (fol k1 k2 ar).1; have o := out_f (tx pk) (cmp (E ·)) (sig (y.getD · 0)); rw [← e, tx_sp.2.1, tx_sp.2.2.2.2.2.1, tx_sp.2.2.2.2.2.2] at o
  obtain ⟨F, d, r⟩ := known h.2.1 (wk h m) fn l ar (know_sound k1 k2) n; rw [DecW, rec_eq, rt] at d
  obtain ⟨v1, v2, v3⟩ := v _ (mask h m) z o.2.2
  obtain ⟨u, x, q⟩ := decode_reads h.2.1 (wk h m) ⟨tx_f.2.2.1, tx_f.2.2.2.1, tx_f.2.2.2.2.1⟩ (fun x => n (.inl x)) br i c1 c2 c3 o.1 ((fo 54 (by omega)).symm.trans (by simp)) v1 v2 d
  exact ⟨u, o.2.1 ▸ x, (v3 ..).2 (fin k (sig_pt y) fo h.2.2.2.2.2 q r)⟩
end ReadStatement.HistoryProof
