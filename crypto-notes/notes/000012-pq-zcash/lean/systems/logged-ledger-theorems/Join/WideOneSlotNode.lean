import Join.WideCensus
/-! The one-slot node of the format at j = 35: as a parent (any table moves to its grid) and as a child (1,033 calls). -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger.WideNodeRig
open LoggedLedger.NarrowNodeRig TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car ClaimLayer.LayerProofs LoggedLedger.Frame TapeTheorems.NodeRounds.Sys
def nb1 : ℕ → ℕ | 0 => 32 | 1 => 108 | 2 => 45 | 3 => 84 | 4 => 251 | _ => 28
def ln1 : ℕ → ℕ | 0 => 2048 | 1 => 7336 | 2 => 3040 | 3 => 5688 | 4 => 17000 | _ => 1768
def z1 (i m : ℕ) : Prop := ln1 i ≤ back (nb1 i) m
def cell1 (n : ℕ) : ℕ × ℕ := if n < 207 then (n / 9, n % 9) else if n < 576 then (23 + (n - 207) % 41, (n - 207) / 41) else (n % 64, n / 64)
theorem cell1_inj {a b} (x : a < 2240) (y : b < 2240) (e : cel (cell1 a) = cel (cell1 b)) : a = b := by
  have k : ∀ a < 2240, (cell1 a).1 < 64 ∧ (cell1 a).2 < 35 := fun a _ => by unfold cell1; split_ifs <;> dsimp only <;> omega
  replace e := cel_inj (k a x) (k b y) e
  unfold cell1 at e; split_ifs at e <;> simp only [Prod.ext_iff] at e <;> omega
def num1 : ℕ × ℕ × ℕ → ℕ → ℕ
  | (2, q, 0), b => 9 * q + b
  | (2, q, k + 1), _ => 207 + 10 * q + k
  | (_, _, 0), b => 437 + b
  | (_, i, k + 1), _ => 985 + 8 * i + k
/-- s65, s64, s104, s66, s67, lq, s68, s63. -/
def sc1 : Unit ⊕ (Fin 4 ⊕ Fin 23) ⊕ Bool ↪ Sc where
  toFun := Sum.elim (fun _ => (none, some 65)) (Sum.elim (Sum.elim (fun i => (none, some (![64, 104, 66, 67] i))) fun q =>
    (some (q.castAdd 41), none)) fun b => (none, some (cond b 63 68)))
  inj' := by decide +kernel
namespace Rig
section
variable {B K' K ι : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι] (T : Rig B K' K ι)
abbrev I1 := (Fin 9 × Fin 68) × Fin 1
noncomputable abbrev N1 : NodeRounds.Sys F2 B K (Fin 16) I1 (Fin (63 + 1)) (Fin (4 * 35 + 3)) (Fin (454 + 1)) (Eqn 35) (Vr 35) Empty :=
  {T.N0 with r := 194, Θ := 2221, cb := 1, co := 0, U := 0, pk := fun _ => T.N0.pk (0 : Fin 4)}
noncomputable abbrev pack1 : Pack F2 B I1 (Fin 16) (Fin 9 × Fin 68) 1640 univ :=
  ⟨_, T.d1.Ω, _, 1, T.lo1, ((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm, fun ω q => T.pt (T.d1.op ω q),
    (1 + 1 / 2 ^ 10) * ((2221 : ℕ) / 65536) ^ 23⟩
theorem N1ok : T.N1.OK := {T.N0ok with Θ := by norm_num}
theorem pack1ok : T.pack1.OK (rebase T.N1 T.A.1) :=
  ⟨rebase_ok _ _ T.N1ok, by norm_num, by norm_num, by positivity, T.d1.cov (by norm_num) T.pt.toEmbedding⟩
variable (co : Fin (63 + 1) → Fin (4 * 35 + 3) → I1 × Fin 16 → K)
noncomputable abbrev M1 := {T.N1 with co := fun _ => co, U := fun _ => T.p1.2}
def row1 (z : Fin (63 + 1) × Fin (4 * 35 + 3)) : I1 × Fin 16 := let y := spot 9 (4 * z.2 + z.1 / 16)
  (((Fin.ofNat _ (y / 68), Fin.ofNat _ y), 0), Fin.ofNat _ z.1)
theorem row1_inj : Function.Injective row1 := fun a b e => by
  simp only [row1, Prod.ext_iff, Fin.ext_iff, Fin.val_ofNat] at e ⊢
  obtain ⟨a1, a2⟩ := back_spot (n := 9) (y := 4 * a.2 + a.1 / 16) (by omega)
  obtain ⟨b1, b2⟩ := back_spot (n := 9) (y := 4 * b.2 + b.1 / 16) (by omega)
  generalize spot 9 (4 * a.2 + a.1 / 16) = u, spot 9 (4 * b.2 + b.1 / 16) = v at *
  obtain rfl : u = v := by omega
  omega
noncomputable def grid1 : Grid (Cell 35) (Fin 2) ((Cell 35 × Fam) ⊕ Sc)
    (Kec.packed (S := T.M1 co) T.P g T.gate_g _ _ T.β_ind T.κ.linearIndependent) (0 : Fin 1) (Fin 128) :=
  {T.grid 0 0 with pr := ⟨_, row1_inj.comp ((pc (j := 35)).injective.comp (Function.injective_id.sumMap (Option.some_injective _)))⟩}
noncomputable def co1 := (T.grid1 0).co
theorem fixed1 : T.co1 = (T.grid1 co).co ∧ T.p1.2 = (T.grid1 co).U := ⟨rfl, (T.fixed 0 0).2⟩
attribute [irreducible] co1
/-- A table for the four's grid serves the one's. -/
theorem move {S : CompiledLine.Sys} {Y : Bytes S (blocks T.P.p)} {ts Φ c Γ sl} (s : Tabled Y ts Φ (T.grid T.p1 c) T.κ.linearIndependent Γ sl)
    (b0 : S.Body) : ∃ sl', ∃ s' : Tabled Y ts Φ (T.grid1 co) T.κ.linearIndependent Γ sl',
      s'.lay = s.lay ∧ (s.has.Exact → s'.has.Exact) :=
  ⟨fun l j Ω => if x : j < ts.length then Tab.Has.slice (T.grid1 co) s.has l Ω ⟨j, x⟩ else b0,
    ⟨{s.toKin with}, s.T, s.has, s.Γ_eq, fun _ j _ => dif_pos j.2⟩, rfl, id⟩
abbrev Ch1 (K1 : Type) := (Fin (194 + 1) → (Fin 9 → K1) × (Fin 68 → K1)) × ((Vr 35 → K) × (Fin (63 + 1) → K) × (Fin (454 + 1) → K)) ×
  (K × K) × (T.N0.Th × K) × T.d1.Ω
noncomputable def mP1 : Fin 4 → Option (Fin 1) → (ℕ → B) →ₗ[B] K[X]
  | 0, some _ => pb (nov _) T.κ 0 (315 + 1)
  | 0, none => pb (fun i => Lagrange.basis univ T.N0.p1 (Fin.ofNat _ i)) T.κ 316 64
  | 1, some _ => pb (nov _) T.κ 0 (710 + 1)
  | 2, some _ => pb (X ^ ·) T.κ 0 485 | _, _ => 0
end
variable {B K' K1 ι : Type} {C : Car} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K']
  [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] [Fintype ι] [Field K1] [Algebra B K1]
  [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] (T : Rig B K' C.K ι) (κ1 : Fin 4 → K1) (ch : C.Chal → T.Ch1 K1) (ev : C.Cl → C.K)
def tx1 (i : ℕ) (m : (bytes C).Msg) : ℕ → B := rdS T.sy m.1.1 ∘ spot (nb1 i)
noncomputable abbrev lone (Γ : C.Hd → C.Sl → List (bytes C).Rec → T.N0.Gam) : One (bytes C) B K1 63 454 where
  J := Fin 16
  I := I1
  I1 := Fin 9
  I2 := Fin 68
  A2 := Fin (4 * 35 + 3)
  E := Eqn 35
  σ := Vr 35
  Q := Empty
  N0 := rebase T.N1 T.A.1
  P := T.pack1
  nf := 1
  z := 0
  Uf _ e a b := dn T.A.1 (T.p1.2 e a b)
  np := 0
  pi := .ofIsEmpty
  fam := 0
  co _ _ := T.co1
  sl := 0
  ix a := finProdFinEquiv (T.pt.symm a)
  col s i := rdS T.sy s (68 * i.1 + i.2)
  c1 ρ := (ch ρ).1
  c2 := 0
  cK ρ := (ch ρ).2.2.1.1
  c7 ρ := (ch ρ).2.2.2.1.1
  c8 ρ := (ch ρ).2.2.2.2
  mg m := pb (nov _) κ1 0 (1833 + 1) (T.tx1 1 m)
  mP i m c := T.mP1 i c (T.tx1 (i + 2) m)
  mJ := 0
  mv m := T.vL 485 (T.tx1 4 m)
  m8 m := pb (nov _) (fun _ : Fin 1 => 1) 0 (1767 + 1) (T.tx1 5 m)
  ev := ev
  Γ := Γ
  c0 := (0 : Fin 1)
  d2 ρ := (ch ρ).2.1
  d3 ρ := (ch ρ).2.2.1
  d5 ρ := (ch ρ).2.2.2.1
def Zs1 : (bytes C).T → Prop
  | .first _ r => ∀ m, z1 0 m → rdS T.sy r.2.1 m = 0
  | .next τ x => Zs1 τ ∧ ∀ m, z1 (round τ + 1) m → rdS T.sy x.1.1 m = 0
section
variable {k1 k2 : ℕ} {Y : One C B K1 k1 k2} {V : Type} [Fintype V] (e : Y.toEight.Enc V) (τ : C.K)
noncomputable def lin1 (r : C.Rec) : Fin 4 ⊕ Y.P.Q' → Af B C.K V := let a := One.lin e r
  Sum.elim (a ∘ .inl) fun q => ((a (.inr (q, false))).1 + τ • (a (.inr (q, true))).1, 0)
theorem lin1_iff (h : ∀ x, algebraMap K1 C.K x ≠ τ) (r s) : (∀ x, (lin1 e τ r x).ev s = 0) ↔ ∀ x, (One.lin e r x).ev s = 0 := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rintro (x | ⟨q, _ | _⟩)
    exacts [a (.inl x), (add_zero _).trans (apart h ((add_zero _).symm.trans (a (.inr q)))).1,
      (add_zero _).trans (apart h ((add_zero _).symm.trans (a (.inr q)))).2]
  · rintro (x | q)
    exacts [a (.inl x), (add_zero _).trans ((congrArg₂ (· + τ * ·) ((add_zero _).symm.trans (a (.inr (q, false))))
      ((add_zero _).symm.trans (a (.inr (q, true))))).trans (by simp))]
end
variable (c0 : C.Sl) (D : Std C) (R : Kit (bytes C)) (id : C.Ty)
structure IsOne : Prop where
  out : ∀ x, algebraMap K1 C.K x ≠ T.τ
  h : R.h = hB T.sy T.P.p
  last : R.sys.last id = 5 ∧ R.depth id = 10
  pos : R.sys.pos id = (T.lone κ1 ch ev 0).pos
  cap : R.cap id = T.cap
  fmt : D.node id = true ∧ D.cgap id = 0 ∧ D.lO id = 0 ∧ D.lI id = 0 ∧ D.lS id = 2 * (68 * 9 - 4) ∧ D.lC id = 2 * (68 * 32 - 4) ∧
    ∀ i, D.gap id i = 0 ∧ D.mid id i = tail 19 [] ∧ D.lM id i = 2 * (68 * nb1 (i + 1) - 4)
  acc : ∀ r b, r.id = id → ((framed R D.w).sys.Accepts r b b.col ↔ (D.w.Shape id r.hd none (b.τ 5) ∧ T.Zs1 (b.τ 5)) ∧
    (T.lone κ1 ch ev 0).acc r.hd b.col (R.dn (r.nv c0)) (b.τ 5) (r.past 5) (r.st 5).ρ)
noncomputable def en1 (r : (bytes C).Rec) : Fin 23 → ℕ := T.d1.en (ch (r.st 5).ρ).2.2.2.2
variable {T κ1 ch ev c0 D R id} (h : T.IsOne κ1 ch ev c0 D R id)
namespace IsOne
noncomputable abbrev nf : NodeFmt T.sy D R id where
  nb := nb1
  cb := 9
  z := z1
  zc m := 568 ≤ back 9 m
  pos := ⟨by decide, fun i => by unfold nb1; split <;> decide⟩
  node := h.fmt.1
  eqs := h.fmt.2
  Q := Fin 23
  en := T.en1 ch
  en_inj _ _ := T.d1.en_inj _
  en_pos r p e := by
    rw [Sys.rpos, e, h.pos, h.last.1]; simp only [Eight.pos, mem_image, mem_univ, true_and, Equiv.symm_apply_apply, en1, Drw.en]
  top q o := ⟨⟨spot 32 (32 * (q / 1024 % 64) + o), by unfold spot; show _ < 68 * 32 - 4; split_ifs <;> omega⟩,
    fun x : 2048 ≤ back 32 (spot 32 _) => by rw [(back_spot (by omega)).2] at x; omega⟩
  cap rt r q o := by
    have : T.en1 ch r q / 1024 < 64 := Nat.div_lt_of_lt_mul (Fin.is_lt _)
    rw [h.cap]; simp only [Nat.mod_eq_of_lt this]; exact rd_byts _ _ _
abbrev V := h.nf.X ⊕ Fin 23 × Dat (68 * 9 - 4) fun m => 568 ≤ back 9 m
noncomputable def txL (i : Fin 6) : (Option h.V → B) →ₗ[B] ℕ → B :=
  LinearMap.funLeft B B (spot (nb1 i)) ∘ₗ segL fun m => some (.inl ⟨⟨i, h.last.1 ▸ i.2⟩, m⟩)
noncomputable def φ : (h.V → B) →ₗ[B] Option h.V → B := LinearMap.pi fun o => o.elim 0 fun v => LinearMap.proj v
theorem dJ (a : ℕ → B) : (pb (X ^ ·) T.κ 0 485 a).natDegree ≤ 484 := pb_deg _ _ (fun i l => (natDegree_X_pow_le i).trans (Nat.le_of_lt_succ l)) _
noncomputable def enc : (T.lone κ1 ch ev 0).toEight.Enc (Option h.V) where
  g := pb (nov _) κ1 0 (1833 + 1) ∘ₗ h.txL 1
  P i c := T.mP1 i c ∘ₗ h.txL (i.castAdd 2 + 2)
  Jw := 0
  v n := .proj n ∘ₗ T.vL 485 ∘ₗ h.txL 4
  g' := pb (nov _) (fun _ : Fin 1 => 1) 0 (1767 + 1) ∘ₗ h.txL 5
  col q i := if x : 68 * i.1.1 + i.2.1 < 68 * 9 - 4 ∧ ¬ 568 ≤ back 9 (68 * i.1.1 + i.2.1) then some (.inr (q, ⟨⟨_, x.1⟩, x.2⟩)) else none
  dg _ := ⟨(ClaimLayer.deg_lt_iff _ _).mpr (.inr ((pb_nov _ _ 1833 _).trans_lt (show 1833 < 1 * 1640 + 194 by norm_num))),
    (pb_nov _ _ 1767 _).trans (show 1767 ≤ 1 * 1640 - 1 + (1 * (128 + 1) - 1) by norm_num)⟩
  dP _ _ := ⟨pb_nov _ _ _ _, (pb_nov _ _ _ _).trans (by simp), (dJ _).trans (by decide : 484 ≤ 486)⟩
  dE _ := ⟨pb_deg _ _ (fun i _ => (Lagrange.natDegree_basis T.N0ok.i1.injOn (mem_univ _)).trans_le (by simp)) _,
    Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
theorem reads {r u ys b} (s : (h.nf.lay h.h).Shows r u ys b) : One.Reads h.enc r (h.φ u) b ∧ T.Zs1 (b.τ 5) := by
  have k : ∀ i : Fin 6, rdS T.sy (byts T.sy (h.nf.sg 0 (u ∘ .inl) i)) = segL (fun m => some (.inl ⟨⟨i, h.last.1 ▸ i.2⟩, m⟩)) (h.φ u) :=
    fun i => (congrArg (fun l => rdS T.sy (byts T.sy l)) (dif_pos _)).trans
      (rd_seg T.sy (h.φ u) fun m => some (.inl ⟨⟨i, h.last.1 ▸ i.2⟩, m⟩))
  have m : ∀ i : Fin 5, rdS T.sy (b.m (i + 1)).1.1 = _ := fun i =>
    (congrArg (fun m : (bytes C).Msg => rdS T.sy m.1.1) (s.m i (i.2.trans_eq h.last.1.symm))).trans (k i.succ)
  have t : ∀ i : Fin 5, T.tx1 (i + 1) (b.m (i + 1)) = h.txL i.succ (h.φ u) := fun i => congrArg (· ∘ _) (m i)
  have z : ∀ i : Fin 5, ∀ n, z1 (i + 1) n → rdS T.sy (b.m (i + 1)).1.1 n = 0 := fun i n x => by
    rw [m, segL, LinearMap.pi_apply, dif_neg fun y => y.2 x]; rfl
  refine ⟨⟨congrArg _ (t 0), fun c => ⟨congrArg _ (t 1), congrArg _ (t 2), congrArg _ (t 3)⟩, dJ _,
    congrArg (T.vL 485) (t 3), congrArg _ (t 4), fun q i => ?_⟩, ⟨⟨⟨⟨fun n x => ?_, z 0⟩, z 1⟩, z 2⟩, z 3⟩, z 4⟩
  · have : b.col (T.en1 ch r q) = _ := congrArg Prod.snd (s.col q)
    simp only [Eight.orc, Equiv.symm_apply_apply]
    refine (congrArg (rdS T.sy · _) this).trans ((congrFun (rd_seg T.sy u fun x => .inr (q, x)) _).trans ?_)
    rw [segL, LinearMap.pi_apply]; dsimp only [enc]; split_ifs <;> rfl
  · rw [s.rt]; refine (congrFun (k 0) n).trans ?_; rw [segL, LinearMap.pi_apply, dif_neg fun y => y.2 x]; rfl
noncomputable def ver : (h.nf.lay h.h).Ver (gates T.N0) where
  A := _
  t := ((HLin.lin _ (lin1 h.enc T.τ)).and ((One.two h.enc fun r => R.dn (r.nv c0)).entries T.N1 T.A.1
    (fun n => T.ent 485 n ∘ₗ h.txL 4) fun _ _ _ => T.up_vL 485 _)).lmap h.φ
  acc r u ys b e _ s := (and_congr_left' (lin1_iff (C := bytes C) h.enc _ h.out r _)).trans ((One.lin_iff h.enc _ (h.reads s).1).trans
    ((h.acc r b e).trans (and_iff_right ⟨h.nf.shape s.y s.rt s.m _ _ h.last.1.ge, (h.reads s).2⟩)).symm)
variable (r0 : (bytes C).Rec)
noncomputable def kin : Kin (bytesB T.sy T.P.p D R h.h) (T.NN T.p1) [id] fun _ _ => True where
  lay | ⟨0, _⟩ => h.nf.lay h.h
  ver | ⟨0, _⟩ => h.ver
  r0 := r0
  Cφ := Empty
  aφ _ := Empty.elim
  hφ := by simp
noncomputable def neat : ∀ j, ((h.kin r0).lay j).Neat | ⟨0, _⟩ => h.nf.neat h.h
theorem kinds {c b} (o : (h.nf.neat h.h).Ok Fin.val c b) : (c = (1, 5, 0) ∧ b < 548) ∨ (∃ i < 6, ∃ k < 8, c = (1, i, k + 1) ∧ b = 0) ∨
    (∃ q < 23, c = (2, q, 0) ∧ b < 9) ∨ ∃ q < 23, ∃ k < 10, c = (2, q, k + 1) ∧ b = 0 := by
  have l := h.last.1
  rcases c with ⟨_ | _ | _ | _, i, _ | k⟩ <;> first | exact (Nat.not_lt_zero _ o.2.1).elim | exact False.elim o | skip
  · obtain rfl := (o.2.1 rfl).trans l
    have k : ∀ i < 6, (h.nf.rnd i).length = 68 * nb1 i := fun i x => (h.nf.rnd_len i).trans (if_pos (l ▸ x))
    have : 68 * b < (h.nf.tb 5).length := o.2.2
    simp only [NodeFmt.tb, List.length_append, k, Nat.reduceAdd, Nat.reduceLT, Nat.ofNat_pos, nb1] at this
    exact .inl ⟨rfl, by omega⟩
  · exact .inr (.inl ⟨i, Nat.lt_succ_of_le (o.1.trans l.le), k, o.2.1, rfl, by have : 68 * b < 68 := o.2.2; omega⟩)
  · obtain ⟨⟨q, rfl⟩, o⟩ := o
    simp only [List.length_append, seg_len, cs_len, show (tail 17 []).length = 8 by rw [tail, padB_eq_fast]; rfl] at o
    exact .inr (.inr (.inl ⟨_, q.2, rfl, by omega⟩))
  · obtain ⟨⟨q, rfl⟩, o, x⟩ := o
    simp only [bytesB, h.fmt.1, two, hs, cond_true, List.length_append, List.length_ofFn, cs_len,
      show (tail 18 []).length = 8 by rw [tail, padB_eq_fast]; rfl] at x
    exact .inr (.inr (.inr ⟨_, q.2, k, o.trans_eq h.last.2, rfl, by omega⟩))
noncomputable def cells : ((h.kin r0).wires (h.neat r0)).Ca ↪ Cell 35 :=
  (h.kin r0).cells _ (fun | ⟨0, _⟩ => Fin.valEmbedding) (fun _ c b => cel (cell1 (num1 c b))) fun
  | ⟨0, _⟩, ⟨0, _⟩, c, c', b, b', o, o', e => ⟨rfl, by
    rcases h.kinds o with ⟨rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ <;>
      rcases h.kinds o' with ⟨rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ <;>
      simp only [num1] at e <;> replace e := cell1_inj (by omega) (by omega) e <;> simp only [Prod.mk.injEq, true_and, and_true] <;> omega⟩
noncomputable def tests : Tests B C.K (Fin 1640) (Fin 243) (List (bytes C).Rec) (h.kin r0).all.X Sc :=
  (((HLin.pure _ (h.nf.lay h.h).Range).and h.ver.t).comap (·.getD 0 r0) fun _ x => ⟨0, .inl x⟩).tests sc1 0 fun _ => some (.inr (.inr ()))
set_option maxRecDepth 4000 in
/-- The list [id] of the one-slot node has an exact table on the four's grid, with kin `h.kin r0`. -/
theorem tabled (c δ δ') (b0 : (bytes C).Body) : ∃ sl, ∃ s : Tabled (bytesB T.sy T.P.p D R h.h) [id] (fun _ _ => True) (T.grid T.p1 c)
    T.κ.linearIndependent ((((((h.kin r0).wires (h.neat r0)).tab (h.tests r0)).cells (h.cells r0)).keep δ δ').Γ (T.grid T.p1 c)
      T.κ.linearIndependent) sl, s.toKin = h.kin r0 ∧ s.has.Exact := by
  refine (h.kin r0).tabled _ _ (h.neat r0) (h.tests r0) (fun l d => (HLin.tests_iff _ _ _ _ (ub := ub2) ?_ ?_ ?_ l d).trans ?_) δ δ' b0 _
  · rintro e (φ | φ | φ)
    exacts [φ.elim, φ.elim, (if_congr (sc1.injective.eq_iff (b := .inr (.inr true))) rfl rfl).trans (by
      rcases e with _ | _ | _ | _; exacts [if_neg nofun, if_neg nofun, if_neg nofun, if_pos rfl])]
  · exact fun e _ n => ⟨.inr (.inr true), by_contra fun x => n (if_neg (Ne.symm x))⟩
  · rintro _ _ (w | w | w) _ _ _ _ x
    exacts [w.elim, w.elim, congrArg _ (funext fun n => x n rfl)]
  · exact ⟨fun a => ⟨fun | ⟨0, _⟩ => a, nofun⟩, fun a => a.1 0⟩
end IsOne
end Rig
end LoggedLedger.WideNodeRig
