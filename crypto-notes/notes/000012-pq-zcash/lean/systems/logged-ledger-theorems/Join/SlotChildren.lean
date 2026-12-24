import Join.GroupPairSlots
import Join.PressWorld
/-! A group (a one-bit relation) and the device's approval, as children of a slot. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame ApprovalProof ApprovalProof.Plan
namespace Frame
variable {B α β ι : Type} [Field B] [Algebra F2 B] [AddCommGroup α] [Module B α] [AddCommGroup β] [Module B β] (sy : Byte × Byte ≃ B) {a b n m : ℕ}
/-- e writes what rd reads from n symbols with zeros at z. -/
def Sp (e : α ↪ Wd a) (n : ℕ) (rd : (ℕ → B) →ₗ[B] α) (z : ℕ → Prop) : Prop :=
  ∀ u, (∀ i, z i → u i = 0) → (e (rd u)).1 = byts sy ((List.range n).map u)
def sft (n : ℕ) : (ℕ → B) →ₗ[B] ℕ → B := LinearMap.funLeft B B (n + ·)
variable {sy} {e : α ↪ Wd a} {f : β ↪ Wd b} {r : (ℕ → B) →ₗ[B] α} {r' : (ℕ → B) →ₗ[B] β} {z : ℕ → Prop}
theorem Sp.cat (h : Sp sy e n r z) (h' : Sp sy f m r' ⊥) : Sp sy (cat e f) (n + m) (r.prod (r' ∘ₗ sft n)) z := fun u x => by
  rw [List.range_add, List.map_append, byts_app, ← h u x, List.map_map]
  exact congrArg (_ ++ ·) (h' (sft n u) nofun)
def repL {k} (o : Fin k ≃ ι) (n : ℕ) (r : (ℕ → B) →ₗ[B] α) : (ℕ → B) →ₗ[B] ι → α := LinearMap.pi fun i => r ∘ₗ sft (o.symm i * n)
theorem Sp.rep {k} (o : Fin k ≃ ι) (h : Sp sy e n r ⊥) : Sp sy (rep o e) (k * n) (repL o n r) ⊥ := fun u _ => by
  have : ∀ k, (List.ofFn fun i : Fin k => byts sy ((List.range n).map (sft (i * n) u))).flatten = byts sy ((List.range (k * n)).map u) :=
    fun k => by
    induction k with
    | zero => simp [byts]
    | succ k ih => rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, Nat.succ_mul, List.range_add, List.map_append, byts_app,
        ← ih, List.flatten_singleton, List.map_map]; rfl
  rw [← this]
  exact congrArg _ (List.map_ofFn.trans (congrArg _ (funext fun i => by
    simp only [Function.comp, repL, LinearMap.pi_apply, Equiv.symm_apply_apply]; exact h _ nofun)))
theorem Sp.gap (s0 : sy (0, 0) = 0) (h : Sp sy e n r ⊥) : Sp sy (gapz e 12) (n + 6) r fun i => n ≤ i ∧ i < n + 6 := fun u x => by
  rw [List.range_add, List.map_append, byts_app, ← h u nofun, List.map_map,
    List.map_congr_left (f := u ∘ (n + ·)) (g := fun _ => sy (0, 0)) fun i l => (x (n + i) (by have := List.mem_range.mp l; omega)).trans s0.symm]
  exact congrArg (_ ++ ·) (byts_syms sy (zero 12) rfl).symm
theorem Sp.parse (h : Sp sy e n r z) {s : Str} (l : s.length = 2 * n) (x : ∀ i, z i → rdS sy s i = 0) : parse e s = r (rdS sy s) := by
  conv_lhs => rw [← byts_rd sy l, List.ofFn_eq_map, ← Function.comp_def (rdS sy s), ← List.map_map, List.map_coe_finRange_eq_range,
    ← h _ x, parse_eq]
def Sp.rd (_ : Sp sy e n r z) := r
theorem comp_eq {γ : Type} [AddCommGroup γ] [Module B γ] {f : β →ₗ[B] γ} {g : α →ₗ[B] β} {s x} (h : x = g s) : f x = (f ∘ₗ g) s := congrArg f h
noncomputable irreducible_def pI {E : Type} [Field E] [Algebra B E] (κ : Fin a → E) (o n : ℕ) : (ℕ → B) →ₗ[B] E[X] := NarrowNodeRig.po κ o n
theorem pI_le {E : Type} [Fintype B] [Field E] [Algebra B E] {κ : Fin a → E} {u : ℕ → B} : (pI κ b (n + 1) u).natDegree ≤ n :=
  pI_def (B := B) κ _ _ ▸ NarrowNodeRig.po_deg _ _ _ _
theorem po_lt {E : Type} [Fintype B] [Field E] [Algebra B E] {κ : Fin a → E} {g : α →ₗ[B] ℕ → B} (h : n < m) (s) :
    ((pI κ b (n + 1) ∘ₗ g) s).degree < m := (ClaimLayer.deg_lt_iff _ _).mpr (.inr (pI_le.trans_lt h))
theorem segL_zero {V : Type} (e : Dat n z → V) (u : V → B) {i} (h : z i) : segL e u i = 0 := by
  rw [segL, LinearMap.pi_apply, dif_neg fun y => y.2 h]; rfl
end Frame
noncomputable def plain {K Gk Gm V : Type} [Field K] [Fintype Gm] (ga : Gm → (Gk → K) → K) {fin} (a : (V → K) → K[X] →ₗ[K] K)
    (h : ∀ l r v v₀, fin l r v v₀ = a l v) : Gated ga fin Unit := ⟨fun l _ => a l, 0, 0, 0, 0, by simp [h]⟩
namespace NarrowNodeRig.Rig
variable {B K' ι : Type} {C : Car} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K']
  [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] [Fintype ι] (T : Rig B K' C.K ι)
  (D : Std C) (R : Kit (bytes C)) (id : C.Ty)
def capL (w : ℕ) (rt : (bytes C).Root) (q : ℕ) : Wd 64 := (hshB T.sy).symm fun o => rdS T.sy rt.2.1 (32 * (q / w % 64) + o)
/-- What a leaf type of R shares with its format. -/
structure IsLeaf (Z : Lf (bytes C)) (w nO nS : ℕ) (nt : ℕ → ℕ) : Prop where
  h : R.h = hB T.sy T.P.p
  kind : R.kind id = .inl Z
  cap : R.cap id = T.capL w
  fmt : ∀ hd τ l cl nv ρ, R.fmt id hd τ l cl nv ρ
  eqs : D.node id = false ∧ D.fill 128 = 0 ∧ D.lO id = 2 * nO ∧ D.lI id = 2 * 56 ∧ D.lS id = 2 * nS ∧ D.lC id = 2 * 2048 ∧
    ∀ i, D.lM id i = 32 + 2 * nt i
variable {T D R id} in
noncomputable abbrev IsLeaf.lf {Z w nO nS nt} (h : T.IsLeaf D R id Z w nO nS nt) (z : ℕ → ℕ → Prop) {t} [NeZero t] (en : C.Chal → Fin t → ℕ)
    (inj : ∀ ρ, Function.Injective (en ρ)) (pos : ∀ ρ p, p ∈ Z.pos ρ ↔ ∃ q, en ρ q = p) : LeafFmt T.sy D R id where
  nt := Nat.rec 2048 fun i _ => nt i
  nO := nO
  nI := 56
  nS := nS
  z i b m := i ≠ 0 ∧ b = 0 ∧ z i m
  zc := ⊥
  node := ⟨h.eqs.1, by simp [Kit.leaf, h.kind]⟩
  eqs := h.eqs.2
  Q := Fin t
  en r := en (r.st Z.last).ρ
  en_inj _ _ := inj _
  en_pos r p e := by subst e; simp only [Sys.rpos, h.kind, Sum.elim_inl, pos]
  top q o := ⟨⟨32 * (q / w % 64) + o, show _ < 2048 by omega⟩, fun x => x.1 rfl⟩
  cap rt r q o := by rw [h.cap]; exact rd_byts _ _ _
variable {T D R id} in
theorem IsLeaf.acc {Z w nO nS nt} (h : T.IsLeaf D R id Z w nO nS nt) {z t} [NeZero t] {en inj pos r u ys b} (e : r.id = id)
    (s : ((h.lf z (t := t) en inj pos).lay h.h).Shows r u ys b) : let N := h.lf z en inj pos
    ((framed R D.w).sys.Accepts r b b.col ↔ Z.acc r.hd b.col (b.τ Z.last) (r.past Z.last) (r.st Z.last).ρ) ∧
    (∀ i < Z.last, (b.m (i + 1)).1.1.drop 32 = N.by' (u ∘ .inl) (i + 1) 0) ∧
    ∀ q, b.col (en (r.st Z.last).ρ q) = byts T.sy (seg 0 (u ∘ fun x => .inr (q, .inr x))) := by
  intro N
  have l : R.sys.last id = Z.last := by simp only [h.kind, Sum.elim_inl]
  refine ⟨?_, fun i x => (congrArg (fun m : (bytes C).Msg => m.1.1.drop 32) (s.m i (x.trans_eq l.symm))).trans (List.drop_left' (wd_len _)),
    fun q => congrArg Prod.snd (s.col q)⟩
  have := N.shape s.len s.y s.rt s.m _ l.ge
  subst e
  simp only [Sys.Accepts, Rec.pre, h.kind, Sum.elim_inl, if_pos N.node.2, this, h.fmt, true_and]
variable {T D R} in
theorem IsLeaf.same {Z w nO nS nt R'} {x : (bytes C).Rec} {b} (h : T.IsLeaf D R x.id Z w nO nS nt) (h' : T.IsLeaf D R' x.id Z w nO nS nt)
    (p : R.pick = R'.pick) : (framed R D.w).sys.Accepts x b b.col → (framed R' D.w).sys.Accepts x b b.col := by
  simp only [Sys.Accepts, Rec.pre, Kit.leaf, h.kind, h'.kind, Sum.elim_inl, h.fmt, h'.fmt, p, Sum.isLeft_inl, imp_self]
theorem dz_of (Z : Seven C F2 B C.K) {V : Type} {f : V → B[X]} (h : ∀ s, (f s).degree < (7008 : ℕ)) (μ : Z.μ = 4) (k : Z.k₀ = 1624)
    (r : finrank F2 C.K = 128) (s) : (f s).degree < (Z.μ * Z.k₀ + finrank F2 C.K * Z.μ : ℕ) := by rw [μ, k, r]; exact h s
abbrev Wl := Option (Fin 63) × Fin 8
abbrev ChL (B K : Type) [Field B] [Field K] [Algebra F2 K] (d : Drw 40 (1 + 1 / 2 ^ 19)) := ClaimLayer.Coin1 K Unit 640 × (Unit → K) × {r : K // r ∉ ({0} : Finset K)} ×
  ClaimLayer.Coin6 F2 B K (∅ : Finset Wl) 640 × d.Ω
def wn (w : Wl) : Fin 512 := ⟨8 * (finSuccEquiv 63).symm w.1 + w.2, by omega⟩
def txt (m : (bytes C).Msg) : ℕ → B := rdS T.sy (m.1.1.drop 32)
section
variable {d} (cl : C.Chal → ChL B C.K d) (st : C.Hd → C.K) (wi : F2 → C.Wit) (er : ℕ)
noncomputable abbrev tip : Tip (bytes C) F2 B where
  er := er
  W := Wl
  L := Fin 8
  G := Fin 63
  V := Unit
  J := Fin 16 × Fin 4
  I := Unit
  V' := Unit
  St := Fin 64
  Pt := Fin 1024
  Ω := d.Ω
  s := 640
  dd := 256
  dl := 8
  μ := 4
  k₀ := 1624
  t := 40
  As := 9493
  p := 15
  e := 34
  x := ⟨.refl _, T.κ, fun a => Finsupp.single () (a + 1), ⟨fun a a' e => Fin.ext (by simpa using Finsupp.single_injective () e), by simp,
    fun a => by rw [Finsupp.sum_single_index rfl]; omega⟩, fun j => X ^ (j : ℕ), fun j => degree_X_pow _⟩
  y := (ClaimLayer.layout_exists (k₀ := 1624) T.β (X ^ 4) (monic_X_pow _) (natDegree_X_pow _) (by norm_num)).choose
  n hd _ := ClaimLayer.toy F2 (some 0, 0) 0 (st hd)
  τ := T.κ.coord 0 ∘ₗ LinearMap.mulLeft B (T.κ 0)
  𝓘 := ∅
  iM := (none, 0)
  pt := T.pt.toEmbedding.trans (.subtype _)
  draw := d.coin
  ix a := finProdFinEquiv (T.pt.symm ⟨a, mem_univ _⟩)
  col s w := rdS T.sy s (wn w)
  c1 ρ := (cl ρ).1
  c2 ρ := (cl ρ).2.1
  cr _ _ _ ρ := (cl ρ).2.2.1
  c6 ρ := (cl ρ).2.2.2.1
  c7 ρ := (cl ρ).2.2.2.2
  mη m := pI T.κ 0 640 (T.txt m)
  mP m := pI T.κ 0 (0 + 1) (T.txt m)
  mv m := pI T.κ 0 (1623 + 1) (T.txt m)
  mv₀ m := pI T.κ 1624 (1623 + 1) (T.txt m)
  mz m := pI (fun _ : Fin 1 => 1) 0 (7007 + 1) (T.txt m)
  wit _ w := wi ((w (some 0, 0) 0).coeff 0)
theorem tip_ix (z) : (T.tip cl st wi er).ix ((T.tip cl st wi er).pt z) = finProdFinEquiv z := congrArg (fun x => (finProdFinEquiv x).1) (T.pt.symm_apply_apply z)
theorem tip_τ : (T.tip cl st wi er).τ 1 = 1 := by simp
def ntG : ℕ → ℕ | 0 => 5120 | 4 => 25984 | 5 => 7008 | _ => 8
variable {T D R id cl st wi er} (h : T.IsLeaf D R id (T.tip cl st wi er).lf 1024 128 512 ntG)
noncomputable abbrev gN := h.lf ⊥ (fun ρ => d.en (cl ρ).2.2.2.2) (fun _ => d.en_inj _) fun ρ p => mem_image.trans
  ⟨fun ⟨_, m, e⟩ => by obtain ⟨q, rfl⟩ := (d.all _ _).mp m; exact ⟨q, (T.tip_ix cl st wi er _).symm.trans e⟩,
    fun ⟨q, e⟩ => ⟨_, (d.all _ _).mpr ⟨q, rfl⟩, (T.tip_ix cl st wi er _).trans e⟩⟩
noncomputable def gx (i : ℕ) : (Option ((gN h).X ⊕ Fin 40 × (Fin 16 ⊕ Dat 512 ⊥)) → B) →ₗ[B] ℕ → B := segL fun m => some (.inl ((gN h).ex i 0 m))
noncomputable def gE : (T.tip cl st wi er).toSeven.Enc (gates T.N0) (Option ((gN h).X ⊕ Fin 40 × (Fin 16 ⊕ Dat 512 ⊥))) (Fin 40) Unit where
  η := pI T.κ 0 640 ∘ₗ gx h 1
  v := pI T.κ 0 (1623 + 1) ∘ₗ gx h 5
  v₀ := pI T.κ 1624 (1623 + 1) ∘ₗ gx h 5
  P i := pI T.κ 0 (0 + 1) ∘ₗ gx h (i + 2)
  z := pI (fun _ : Fin 1 => 1) 0 (7007 + 1) ∘ₗ gx h 6
  col q w := some (.inr (q, .inr ⟨wn w, _root_.id⟩))
  y hd _ := (0, st hd)
  dP _ _ _ _ := pI_le
  dv _ := ⟨po_lt (Nat.lt_succ_self 1623) _, po_lt (Nat.lt_succ_self 1623) _⟩
  dz := dz_of (T.tip cl st wi er).toSeven (po_lt (by decide : 7007 < 7008)) rfl rfl T.rK
  same _ _ := ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  gt _ := plain _ (fun l => l () • lcoeff _ 0) fun _ _ _ _ => rfl
  es ρ := d.st (cl ρ).2.2.2.2
  es_eq _ := d.all _
theorem gR {r u ys b} (e : r.id = id) (s : ((gN h).lay h.h).Shows r u ys b) : (gE h).Reads r (opt _ u) b := by
  obtain ⟨-, m, c⟩ := h.acc e s
  have t : ∀ i < 6, T.txt (b.m (i + 1)) = gx h (i + 1) (opt _ u) := fun i l => (congrArg (rdS T.sy) (m i l)).trans
    (rd_seg T.sy (opt _ u) fun m => some (.inl ((gN h).ex (i + 1) 0 m)))
  refine ⟨fun _ => (zero_add _).symm, comp_eq (t 0 (by decide)), ⟨comp_eq (t 1 (by decide)), comp_eq (t 2 (by decide)),
    comp_eq (t 3 (by decide))⟩, ⟨comp_eq (t 4 (by decide)), comp_eq (t 4 (by decide))⟩, comp_eq (t 5 (by decide)),
    fun q => funext fun w => (congrArg (fun i => rdS T.sy (b.col i) (wn w)) (T.tip_ix cl st wi er _)).trans ?_⟩
  refine (congrArg (rdS T.sy · _) (c q)).trans ((congrFun (rd_seg T.sy u _) _).trans ?_)
  rw [segL, LinearMap.pi_apply, dif_pos ⟨(wn w).2, _root_.id⟩]; rfl
noncomputable def grp : T.Grp D h.h id :=
  { gN h with
    Z := (T.tip cl st wi er).toSeven
    e := gE h
    τ1 := T.tip_τ ..
    kb i := T.κ i.succ / T.κ 0
    ker x := by
      have n := T.κ.ne_zero 0
      refine ⟨fun a => ⟨fun i => T.κ.repr (T.κ 0 * x) i.succ, mul_left_cancel₀ n ((T.κ.sum_repr _).symm.trans ?_)⟩, ?_⟩
      · rw [Fin.sum_univ_succ, show T.κ.repr (T.κ 0 * x) 0 = 0 from a, zero_smul, zero_add, mul_sum]
        exact sum_congr rfl fun i _ => by rw [mul_smul_comm, mul_div_cancel₀ _ n]
      · rintro ⟨f, rfl⟩
        simp [mul_div_cancel₀ _ n, Finsupp.single_apply, Fin.succ_ne_zero]
    qn := .refl _
    pc := rfl
    acc r u ys b e s := ⟨gR h e s, (h.acc e s).1⟩
    own _ _ _ _ n := absurd rfl n }
end
variable {E Gc Gs Cs Sp' A : Type} [Field E] [Algebra E B] [Algebra E C.K] [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc]
  [Fintype Gs] [Fintype Cs] [Fintype Sp'] [AddCommGroup A] [Fintype A] (p : Plan E B C.K Gc Gs Cs Sp' A rowP)
/-- The device's symbols, on the rig's bytes and basis. -/
noncomputable def ser : Ser p :=
  ⟨⟨fun x => ⟨byts T.sy [x], rfl⟩, fun x y e => (T.sy.apply_symm_apply x).symm.trans ((congrArg (fun w : Wd 2 => rdS T.sy w.1 0) e).trans (T.sy.apply_symm_apply y))⟩,
    ⟨fun x => ⟨byts T.sy (List.ofFn (T.κ.repr x)), by simp⟩, fun x y e => T.κ.ext_elem fun i =>
      (rd_byts T.sy _ i).symm.trans ((congrArg (fun w : Wd 16 => rdS T.sy w.1 i) e).trans (rd_byts T.sy _ i))⟩,
    (ser_exists p 12).1.choose.oP, (ser_exists p 12).1.choose.oC, 12⟩
theorem spB : Sp T.sy (T.ser p).sB 1 (.proj 0) ⊥ := fun _ _ => rfl
theorem spL : Sp T.sy (T.ser p).sL 8 (el T.κ 0) ⊥ := fun u _ => congrArg (byts T.sy) (by
  simp only [el, LinearMap.sum_apply, LinearMap.smulRight_apply, T.κ.repr_sum_self]; rfl)
def ntA : ℕ → ℕ | 0 => 3008 | _ => 808
variable {T D R id p} {Q : p.Reading 4096 7 C.Hd (bytes C).Port Unit Unit C.Chal} {Z : Circ E C.K (Cs × Bool) Gc 7} {Ka Kb : Type}
  {P : Z.Block Ka (Fin 7)} {F : Z.Block Kb (Fin 3)} {wit} (h : T.IsLeaf D R id (p.ap (S := bytes C) P F Q.Yf ((T.ser p).reading Q).col Q.w1 Q.w2
    Q.w3 ((T.ser p).reading Q).mR ((T.ser p).reading Q).my ((T.ser p).reading Q).mT ((T.ser p).reading Q).mW wit).lf 16 0 177 ntA)
noncomputable def app (sz : p.ka = 5 ∧ p.w = 151) (s0 : T.sy (0, 0) = 0) (pc : ∀ hd, Q.c hd = (T.ser p).pc)
    (free : ∀ hd q, (Q.Yf hd q).co = (Q.Yf hd default).co ∧ (Q.Yf hd q).cc = (Q.Yf hd default).cc ∧ Q.kq hd q = Q.kq hd default ∧
      Q.cq hd q = Q.cq hd default) (prod : ∀ v, gates T.N0 (233 : Fin 243) v = v (1622 : Fin 1640) * v (1623 : Fin 1640)) :
    T.App D h.h ((T.ser p).reading Q) id :=
  let N := h.lf (fun i m => i = 1 ∧ 1794 ≤ m ∧ m < 1794 + 6) (t := 37) (fun ρ q => finProdFinEquiv (stA (C := bytes C) ((T.ser p).reading Q) ρ q))
    (fun _ _ _ e => Draw.str_inj Draw.shift (by decide) _ (Prod.mk.inj (finProdFinEquiv.injective (Fin.ext e))).1) fun ρ x => mem_image.trans
      ⟨fun ⟨_, m, e⟩ => by obtain ⟨q, -, rfl⟩ := (@mem_image _ _ (_) _ _ _).mp m; exact ⟨q, (p.ix_pt _).symm.trans e⟩,
        fun ⟨q, e⟩ => ⟨_, (@mem_image _ _ (_) _ _ _).mpr ⟨q, mem_univ q, rfl⟩, (p.ix_pt _).trans e⟩⟩
  have s2 := (((T.spB p).rep (.refl (Fin rowP.η))).rep (.refl (Fin (rowP.d + 1)))).gap s0 |>.cat (((T.spL p).rep (T.ser p).oP).cat
    (((T.spL p).rep (.refl (Fin rowP.s))).cat (((T.spL p).rep (.refl (Fin rowP.s))).cat ((T.spL p).rep (.refl (Fin (2 * rowP.s - 1)))))))
  { N with
    e := ⟨s2.rd ∘ₗ segL fun m => .inl (N.ex 1 0 m), repL (.refl _) 8 (el T.κ 0) ∘ₗ segL fun m => .inl (N.ex 2 0 m),
      repL (.refl _) 8 (el T.κ 0) ∘ₗ segL fun m => .inl (N.ex 0 3 m), fun q => (LinearEquiv.sumArrowLequivProdArrow _ _ B B).toLinearMap ∘ₗ
        repL (T.ser p).oC 1 (.proj 0) ∘ₗ segL fun x => .inr (q, .inr x), free⟩
    pc := rfl
    prod := prod
    acc r u ys b e s := by
      obtain ⟨a, m, c⟩ := h.acc e s
      have t := fun i j => rd_seg T.sy u fun m => .inl (N.ex i j m)
      refine ⟨⟨(congrArg _ (m 0 two_pos)).trans ((s2.parse (N.by_len (u ∘ .inl) 1 0) fun i x => (congrFun (t 1 0) i).trans
        (segL_zero (z := N.zz 1 0) _ _ fun _ => ⟨one_ne_zero, rfl, rfl, x⟩)).trans (congrArg _ (t 1 0))), (congrArg _ (m 1 one_lt_two)).trans
        ((((T.spL p).rep (.refl _)).parse ((N.by_len (u ∘ .inl) 2 0).trans (by rw [sz.1]; rfl)) nofun).trans (congrArg _ (t 2 0))), ?_, fun q => ?_⟩, a⟩
      · refine (congrFun (pc _) _).trans ((congrArg (fun y : (bytes C).Port => parse (T.ser p).pcw y.2.1) s.y).trans ?_)
        exact (((T.spL p).rep (.refl _)).parse (N.by_len (u ∘ .inl) 0 3) nofun).trans (congrArg _ (t 0 3))
      · refine (congrArg _ (c q)).trans ((Sp.parse (n := (rowP.η + p.w) * 1) (z := ⊥) (r := (LinearEquiv.sumArrowLequivProdArrow _ _ B B).toLinearMap ∘ₗ
          repL (T.ser p).oC 1 (.proj 0)) (fun v x => Eq.trans ?_ ((T.spB p).rep (T.ser p).oC v x)) (by
            rw [byts_len, seg_len, sz.2]; rfl) nofun).trans (congrArg _ (rd_seg T.sy u _)))
        exact congrArg (fun y => (rep _ _ y).1) ((Equiv.sumArrowEquivProdArrow _ _ _).symm_apply_apply _) }
end NarrowNodeRig.Rig
end LoggedLedger
