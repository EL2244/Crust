import Join.FourTypeBuilt
/-! Contents exist: a pair (all-zero words, coins chosen) passes Check and phi in format, so four pairs solve a node. And 'in
format' spelt out: shape, pinned nonces, zeros, widths of opened columns. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame ApprovalProof ApprovalProof.Plan WitnessLedger WitnessLedger.Real
namespace Frame.LeafFmt
variable {B K : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [IsScalarTower F2 B K]
  {p : St B K (Fin 68) (Fin 4) → St B K (Fin 68) (Fin 4)} {sy : Byte × Byte ≃ B} {C : Car} {D : Std C} {R : Kit (bytes C)}
  (hR : R.h = hB sy p) {id} (N : LeafFmt sy D R id)
theorem zero (tp : ∀ q o, (N.top q o).1.1 % 32 = o) (hd) (nv : C.Sl → C.NV) (s : (bytes C).Step) : ∃ x b d ys, x.id = id ∧ x.hd = hd ∧ (∀ i, (x.st i).ρ = s.ρ) ∧
    (∀ i k, (i, k) ≠ (0, 0) → d ∘ N.ex i k = 0) ∧ (N.lay hR).Range x ∧ (N.lay hR).Shows x (Sum.elim d 0) ys b ∧
    ((framed R D.w).sys.Accepts x b b.col → (framed R D.w).sys.Check x b) := by
  let L := N.lay hR
  let a : ℕ → Wd 64 := Nat.rec (R.h (D.w.encLeaf id (L.leaf 0))) fun k y => R.h (D.w.encNode id k (y, y))
  have cl : ∀ n k q, climbH R.h (D.w.encNode id) k (a k) q ((List.range' k n).map a) = a (k + n) := fun n => by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro k q
      rw [List.range'_succ, List.map_cons, climbH, kids, ite_self]
      exact (ih (k + 1) _).trans (congrArg a (Nat.add_right_comm k 1 n))
  let d : N.X → B := fun x => if (x.1.1.1, x.1.2.1) = (0, 0) then rdS sy (a (R.depth id)).1 (x.2.1 % 32) else 0
  let r : R.sys.Rec := ⟨id, hd, fun _ => s, nv⟩
  let ys := List.replicate (D.dep id) (0 : Fin 32 → B)
  let b : R.sys.Body := ⟨L.port r d, L.root r d ys, fun i => L.msg r d i ys, fun _ => (L.leaf 0).2, fun _ => (L.leaf 0).1,
    fun _ => (List.range' 0 (R.depth id)).map a⟩
  let x : R.sys.Rec := ⟨id, hd, fun i => {s with d := D.w.D R.h id (b.τ i)}, nv⟩
  have g : L.Range x := fun i _ => by simp [x, Wire.D, Std.w, Wire.std, Wire.hb, N.node]
  refine ⟨x, b, d, fun _ => ys, rfl, rfl, fun _ => rfl, fun i k n => funext fun _ => if_neg n, g,
    ⟨fun _ _ => List.length_replicate, rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩, fun c => ⟨fun _ _ => rfl, fun q m => ⟨by simp [b]; rfl, ?_⟩, c⟩⟩
  obtain ⟨q, rfl⟩ := (N.en_pos x q rfl).mp m
  refine (cl _ 0 _).trans ((hshB sy).injective ((L.top_eq x d ys q rfl g List.length_replicate).trans (funext fun o => ?_)).symm)
  rw [zero_add]
  exact congrArg (rdS sy (a (R.depth id)).1) (tp (N.en x q) o)
theorem seg_rd {n z} {s : Str} (l : s.length = 2 * n) (x : ∀ m, z m → rdS sy s m = 0) : byts sy (seg 0 fun m : Dat n z => rdS sy s m.1) = s := by
  refine (byts_rd sy (n := n) (by simp)).symm.trans (Eq.trans (congrArg _ (congrArg _ (funext fun m => ?_))) (byts_rd sy l))
  refine (congrFun (rd_seg sy (fun m : Dat n z => rdS sy s m.1) _root_.id) _).trans ?_
  by_cases y : z m
  exacts [(segL_zero _ _ y).trans (x _ y).symm, by rw [segL, LinearMap.pi_apply, dif_pos ⟨m.2, y⟩]; rfl]
def part (b : (bytes C).Body) : ℕ → ℕ → Str
  | 0, 0 => b.rt.2.1 | i + 1, 0 => (b.m (i + 1)).1.1.drop 32
  | 0, 1 => b.rt.1.1.take 32 | 0, 2 => b.y.1 | 0, 3 => b.y.2.1
  | i, k + 4 => le 4 (((D.w.place (b.τ i)).2.map (·.2)).getD k 0)
  | _, _ => []
theorem shows {r : R.sys.Rec} {b : R.sys.Body} (sh : ∀ i ≤ R.sys.last id, D.w.Shape id r.hd (some (R.pick id r.nv)) (b.τ i))
    (nu : b.rt.1.2.2 = 0 ∧ ∀ i < R.sys.last id, (b.m (i + 1)).1.2 = 0) (z : ∀ i k m, N.z i k m → rdS sy (part (D := D) b i k) m = 0)
    (col : ∀ q, (b.col (N.en r q)).length = D.lS id ∧ ∀ m, N.zc m → rdS sy (b.col (N.en r q)) m = 0) : ∃ u ys, (N.lay hR).Shows r u ys b := by
  let d : N.X → B := fun x => rdS sy (part (D := D) b x.1.1 x.1.2) x.2.1
  have e : ∀ i ≤ R.sys.last id, ∀ k < D.dep id + 4, (part (D := D) b i k).length = 2 * N.n i k → N.by' d i k = part (D := D) b i k :=
    fun i x k y l => seg_rd l fun m w => z _ _ _ (w ⟨by omega, y⟩)
  have at' : ∀ i ≤ R.sys.last id, D.w.At id (some (R.pick id r.nv)) (D.w.place (b.τ i)) := fun i x => by
    cases i; exacts [(sh 0 x).2.2.2.2.1, (sh _ x).2.2.1]
  have pl : ∀ i ≤ R.sys.last id, D.w.place (b.τ i) = N.pl r d i ((D.w.place (b.τ i)).2.map (hshB sy ·.1)) := fun i x => by
    obtain ⟨a, c⟩ := at' i x N.node.1
    refine Prod.ext c (List.ext_getElem (by simp [LeafFmt.pl]) fun k l _ => Prod.ext (by simp [LeafFmt.pl]) (Fin.ext ?_))
    have f := e i x (k + 4) (by have : k < D.dep id := l.trans_eq a; omega) (by cases i <;> simp [part, n])
    simp only [LeafFmt.pl, List.getElem_map, List.getElem_zipIdx, LeafFmt.nu, zero_add, f]
    have v : part (D := D) b i (k + 4) = le 4 (D.w.place (b.τ i)).2[k].2 := by cases i <;> simp [part, List.getElem?_eq_getElem l]
    rw [v]
    exact le_inj (k := 4) (Fin.is_lt _) ((val_lt _).trans_eq (by rw [le_len])) (le_val (le 4 _)).symm
  obtain ⟨y1, y2, y3, y4, -, y⟩ := sh 0 (Nat.zero_le _)
  rw [show D.w.node id = false from N.node.1] at y
  obtain ⟨-, e1, e2, e3, e4, e5⟩ := N.eqs
  have e0 := fun k x => e 0 (Nat.zero_le _) k (Nat.lt_add_left _ x)
  refine ⟨Sum.elim d fun x => x.2.elim (fun m : Fin 16 => rdS sy (b.salt (N.en r x.1)).1 m) fun m : Dat _ _ => rdS sy (b.col (N.en r x.1)) m.1,
    fun i => (D.w.place (b.τ i)).2.map fun x : Wd 64 × Nu => hshB sy x.1,
    fun i x => (List.length_map _).trans (at' i x N.node.1).1, Prod.ext (e0 2 (by decide) (y2.trans e1)).symm (Prod.ext (e0 3 (by decide) (y3.trans e2)).symm y1),
    Prod.ext (Prod.ext ((List.take_append_drop 32 _).symm.trans (congrArg₂ _ (e0 1 (by decide) (List.length_take_of_le (y.1.ge.trans' (by decide)))).symm
      y.2.1)) (Prod.ext y.2.2 nu.1)) (Prod.ext (e0 0 (by decide) (y4.trans e4)).symm (pl 0 (Nat.zero_le _))), fun i x => ?_,
    fun q => Prod.ext (Subtype.ext (byts_rd sy (n := 16) (wd_len _)).symm) (seg_rd ((col q).1.trans e3) (col q).2).symm⟩
  obtain ⟨-, a, -, c⟩ := sh (i + 1) x
  rw [show D.w.node id = false from N.node.1] at c
  rw [round_τ (S := R.sys) b i] at a
  exact Prod.ext (Prod.ext ((List.take_append_drop 32 _).symm.trans (congrArg₂ _ c (e _ x 0 (Nat.succ_pos _) (List.length_drop.trans
    ((congrArg (· - 32) (a.trans (e5 i))).trans (Nat.add_sub_cancel_left ..)))).symm)) (nu.2 i x)) (pl _ x)
end Frame.LeafFmt
theorem Frame.segL_nil {B V : Type} [Field B] {n z} (e : Dat n z → V) {u : V → B} (h : u ∘ e = 0) : segL e u = 0 := by
  funext i; rw [segL, LinearMap.pi_apply]; split_ifs; exacts [congrFun h _, rfl]
theorem free_of {B K : Type} [Field B] [Field K] [Algebra B K] {f : K[X]} {x : B} (h : f.eval (algebraMap B K x) ≠ 0) :
    ClaimLayer.Free (AdjoinRoot.root f) x := by
  obtain ⟨g, e⟩ := X_sub_C_dvd_sub_C_eval (p := f) (a := algebraMap B K x)
  have := congrArg (AdjoinRoot.mk f) e
  simp only [map_sub, map_mul, AdjoinRoot.mk_self, AdjoinRoot.mk_C, AdjoinRoot.mk_X, zero_sub] at this
  have u := (isUnit_of_mul_isUnit_left (this ▸ (h.isUnit.map (AdjoinRoot.of f)).neg :)).neg
  rwa [neg_sub] at u
section
variable {C : Car} {B V Gk Gm : Type} [Field B] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [IsScalarTower F2 B C.K] [Fintype B]
  [Fintype V] [Fintype Gm] {ga : Gm → (Gk → C.K) → C.K} {r : C.Rec} {s : V → B}
theorem Seven.Enc.pass_zero {Z : Seven C F2 B C.K} {Q Ve : Type} [Fintype Q] [Fintype Ve] (e : Z.Enc ga V Q Ve) (f : e.Free r) (a : e.η s = 0)
    (b : e.v s = 0) (c : e.v₀ s = 0) (d : ∀ i, e.P i s = 0) (g : e.z s = 0) (h : ∀ q i, s (e.col q i) = 0) (y : ∀ i, (e.y r.hd i).ev s = 0)
    (z : ∀ l x, (Z.n r.hd default).fin l x 0 0 = 0) : e.Free r ∧ e.Four r s ∧ ∀ q, Z.τ (e.k5 r q s) = 0 :=
  ⟨f, by simp [Seven.Enc.Four, b, c, d, g, y, z], fun q => by simp [Seven.Enc.k5, a, g, h]⟩
theorem zero_tests {H D U I S J Je G0 Gp Wc Qc G Hn : Type} {m d n3 : ℕ} [Fintype H] [Fintype D] [Fintype U] [Fintype I] [Fintype S] [Fintype J]
    [Fintype Je] [Fintype G0] [Fintype Gp] [Fintype Wc] [Fintype Qc] [Fintype G] [Fintype Hn] [Nonempty (G0 ⊕ Gp)]
    (Y : ApprovalProof.Lay B C.K D I S J Je G0 Gp Wc Qc m) (ρ) (ν : Hn ↪ C.K) (ι : S ↪ Hn) (c k kq cq) (κ : Basis U B C.K) (x)
    (Γ : G → (Rw D U → B) →ₗ[B] (H → B)) (g) : let b := toMsgs (0 : M2 B C.K H (Cl Je J × S) S Hn d) (0 : Fin n3 → C.K)
    (Y.T1 ι c ρ 0 b ∧ ApprovalProof.Lay.T2 (J := J) (Je := Je) ν ι 0 b ∧ Y.T3 k kq cq ρ 0 b) ∧ ∀ a, Y.T4 κ x Γ k d g ρ 0 b a 0 := by
  simp [ApprovalProof.Lay.T1, ApprovalProof.Lay.T2, ApprovalProof.Lay.T3, ApprovalProof.Lay.T4, ApprovalProof.Lay.vrest, ApprovalProof.Lay.dl, dstruct, toMsgs, pad]
theorem AEnc.pass_zero {E Gc Gs Cs Sp A : Type} [Field E] [Algebra E B] [Algebra E C.K] [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc]
    [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup A] [Fintype A] {p : Plan E B C.K Gc Gs Cs Sp A rowP}
    {Q : p.Reading 4096 7 C.Hd C.Port C.Msg C.Sym C.Chal} (e : AEnc V Q) (a : Q.w2 (r.st 1).ρ = 0) (b : e.m2 s = 0) (c : e.m3 s = 0)
    (d : ∀ q, e.col q s = 0) : e.Pass r s := by
  simp only [AEnc.Pass, a, b, c, d]
  exact (zero_tests ..).imp_right fun h _ => h _
end
namespace NarrowNodeRig.Full
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg]
  (T : Full B K' K1 K ι E Gc Gs Cs Sp Tg) (r : NRow)
theorem pair : ∃ l, T.Good r .pair l := by
  let ρ0 : T.Cg' := (default : T.Cg)
  let s : (bytes T.car).Step := ⟨default, 0, default, (ρ0.1, ((Pi.single 0 (-T.τ), 0), ρ0.2.1.2), ρ0.2.2.1, 0, ρ0.2.2.2.2)⟩
  have tp : ∀ (w : ℕ) (o : Fin 32), (32 * w + o) % 32 = o := fun _ _ => by omega
  obtain ⟨x, b, d, ys, x1, x2, x3, x4, x5, x6, x7⟩ := (T.G r).zero rfl (fun _ => tp _) T.r0.hd 0 s
  obtain ⟨y, c, f, zs, y1, -, y3, y4, y5, y6, y7⟩ := (T.Ap r).zero rfl (fun _ => tp _) T.r0.hd 0 s
  refine ⟨[x, y], by rw [List.map_cons, x1, List.map_singleton, y1]; rfl, ![b, c], ?_, fun
    | ⟨0, _⟩, _, rfl => ⟨x5, x7 (((T.G r).ver.acc _ _ _ _ x1 x5 x6).mp ?_), _, _, x6⟩
    | ⟨1, _⟩, _, rfl => ⟨y5, y7 (((T.Ap r).ver.acc _ _ _ _ y1 y5 y6).mp ?_), _, _, y6⟩⟩
  · have k : ∀ {z} {g : Dat 56 z → B}, g = 0 → byts T.sy (seg 0 g) = byts T.sy (List.ofFn fun _ : Fin 56 => 0) := fun e =>
      (byts_rd T.sy (n := 56) (by simp)).symm.trans (congrArg _ (congrArg _ (funext fun _ => congrFun ((rd_seg _ _ id).trans (segL_nil _ e)) _)))
    exact ((congrArg (·.2.1) x6.y).trans (k (x4 0 3 (by decide)))).trans ((congrArg (·.2.1) y6.y).trans (k (y4 0 3 (by decide)))).symm
  · have g : ∀ i, Rig.gx (T.isG r _ _) (i + 1) (opt _ (Sum.elim d 0)) = 0 := fun i => segL_nil _ (x4 _ _ (by simp))
    refine (T.G r).e.pass_zero (fun q => free_of fun e => T.τ_out (algebraMap B K' ((T.G r).e.at x q ^ 640)) ?_) ((comp_eq (g 0).symm).symm.trans (map_zero _))
      ((comp_eq (g 4).symm).symm.trans (map_zero _)) ((comp_eq (g 4).symm).symm.trans (map_zero _))
      (fun i => (comp_eq (g (i + 1)).symm).symm.trans (map_zero _)) ((comp_eq (g 5).symm).symm.trans (map_zero _)) (fun _ _ => rfl)
      (fun _ => (zero_add _).trans (congrArg (·.2.2.2) x2)) fun _ _ => mul_zero _
    rw [x3] at e
    change eval _ (ClaimLayer.Mod (Pi.single (0 : Fin 640) (-T.τ))) = 0 at e
    rw [ClaimLayer.Mod, ClaimLayer.pol, Fintype.sum_eq_single (0 : Fin 640) fun _ n => by rw [Pi.single_eq_of_ne n, C_0, zero_mul]] at e
    rw [← IsScalarTower.algebraMap_apply, map_pow]
    simpa [add_neg_eq_zero] using e
  · have g : ∀ i k, (i, k) ≠ (0, 0) → segL (fun m => Sum.inl ((T.Ap r).ex i k m)) (Sum.elim f (0 : Fin 37 × (Fin 16 ⊕ Dat 177 ⊥) → B)) = 0 :=
      fun i k n => segL_nil _ (y4 _ _ n)
    exact (T.Ap r).e.pass_zero ((congrArg _ (y3 1)).trans (congrFun (Prod.mk.inj (Prod.mk.inj T.exQ.choose_spec.2.2.1).2).1 _))
      ((comp_eq (g 1 0 (by decide)).symm).symm.trans (map_zero _)) ((comp_eq (g 2 0 (by decide)).symm).symm.trans (map_zero _)) fun q =>
      (comp_eq ((comp_eq (segL_nil (u := Sum.elim f (0 : Fin 37 × (Fin 16 ⊕ Dat 177 ⊥) → B)) (fun x => .inr (q, .inr x)) rfl).symm).symm.trans (map_zero _)).symm).symm.trans (map_zero _)
end NarrowNodeRig.Full
end LoggedLedger
