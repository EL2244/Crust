import Checks.ReadBounds
import Join.ShortTops
import Join.CellTypesExist
import Join.SealGroupApproval
import Join.SealNest
/-! The premises of stage1_read and both_read as structures, and toy instances whose block proofs accept heads, pairs and tops; the parties do nothing. -/
open Finset Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxRecDepth 4000
namespace LoggedLedger.Read
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame ApprovalProof ApprovalProof.Plan
  WitnessLedger WitnessLedger.Par WitnessLedger.Real
/-- Fields, gates, the format and the ledger. -/
structure Ground where
  C : Car
  (B K4 K1 Bs Kt Yy Jb Bk L J I A1 A2 T2 Eq σ Q : Type)
  [i1 : Field B] [i2 : Algebra F2 B] [i3 : Algebra F2 C.K] [i4 : Algebra B C.K] [i5 : IsScalarTower F2 B C.K] [i6 : Fintype B] [i7 : Field K4]
  [i8 : Algebra B K4] [i9 : Algebra K4 C.K] [i10 : IsScalarTower B K4 C.K] [i11 : Fintype K4] [i12 : Field K1] [i13 : Algebra B K1]
  [i14 : Algebra K1 C.K] [i15 : IsScalarTower B K1 C.K] [i16 : Fintype K1] [i17 : Field Bs] [i18 : Fintype Bs] [i19 : Algebra Bs C.K]
  [i20 : Field Kt] [i21 : Fintype Kt] [i22 : Algebra F2 Kt] [i23 : CharP Kt 2] [i24 : Fintype Yy] [i25 : DecidableEq Yy] [i26 : Fintype Jb]
  [i27 : Field L] [i28 : Fintype J] [i29 : Fintype I] [i30 : Fintype A1] [i31 : Fintype A2] [i32 : Fintype T2] [i33 : Fintype Eq]
  M : NodeRounds.Sys F2 B C.K J I A1 A2 T2 Eq σ Q
  D : Std C
  V : Side L
  r : NRow
  π : C.Ty → C.Hd → C.Sl → ℝ
  ap : C.Ty → Prop
  n : ℕ
attribute [instance] Ground.i1 Ground.i2 Ground.i3 Ground.i4 Ground.i5 Ground.i6 Ground.i7 Ground.i8 Ground.i9 Ground.i10 Ground.i11 Ground.i12
  Ground.i13 Ground.i14 Ground.i15 Ground.i16 Ground.i17 Ground.i18 Ground.i19 Ground.i20 Ground.i21 Ground.i22 Ground.i23 Ground.i24 Ground.i25
  Ground.i26 Ground.i27 Ground.i28 Ground.i29 Ground.i30 Ground.i31 Ground.i32 Ground.i33
/-- The parties ask nothing and mine nothing. -/
def Idle {S : CompiledLine.Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} {G} (X : Told is P G) : Prop := ∃ o, X.p = .done o ∧ o.moves = []
/-- All premises of stage1_read. -/
structure One extends Ground where
  sy : Byte × Byte ≃ B
  p : St B C.K (Fin 68) (Fin 4) → St B C.K (Fin 68) (Fin 4)
  (R R0 : Kit (bytes C))
  Y : Bytes R0.sys (blocks p)
  G : Spec (framed R D.flat.w).sys
  X : Told (framed_is R D.flat.w) V.par G
  a : Base (D := D.flat) Yy p sy X.toReads
  t : Cells a M Bs Kt Jb Bk
  u : t.Calls G
  wits : Wits sy X.toReads X.d0.2
  kit : r.Holds
  K0 : r.K = 0
  built : (framed R D.flat.w).Built K4 K1 Y r π ap
  pay : ∀ id b l, X.typed id b l → ¬ ap id
  c : CRow
  row : c ∈ crows
  hT : (n : ℝ) ^ 10 ≤ 2 ^ c.bits
  fields : X.Fd ≤ 8 * n
  work : (X.bare.stage1 u.closer.seals u.closer.call (k := false) (no_node (built.sized kit) K0) fun _ _ _ _ => rfl).flat.Hyp X.Q n (c.W 60) (c.W 62)
  names : (X.bare.whole.reading u.closer.seals u.closer.call).game.M.law.P (X.bare.whole.reading u.closer.seals u.closer.call).game.ShortCol ≤
    c.ch * n / 2 ^ 127
/-- These are the premises: stage1_read. -/
theorem One.bound (a : One) : a.X.p.val (fun _ => a.G.μ) (fun tr o => ind (a.X.bare.Broken tr
    (a.u.closer.seals.v9 (tr ∘ a.u.closer.call) id (a.X.toReads.whole o)))) (fun _ => none) + 1 / 2 ^ 69 ≤ a.c.level :=
  stage1_read a.R a.V a.D a.X a.u a.wits a.kit a.K0 a.built a.pay a.row a.hT a.fields a.work a.names
/-- The programs are those of the types. On some table of the oracle, the test of block proofs accepts a head, and a group of the type that V picks with its approval. -/
def One.Seals (a : One) : Prop := (∃ deg κ hκ bat, a.t.Named deg (κ := κ) hκ bat) ∧ ∃ ts x z w, a.u.closer.seals.V9 ts (.inr (.inl x)) ∧ a.u.closer.seals.V9 ts (.inl (z, some w)) ∧
  (∀ b l, a.X.typed z.rc.id b l) ∧ a.X.appr w.rc.id
/-- All premises of both_read. -/
structure Both extends Ground where
  (E Gc Gs Cs Sp Tg : Type)
  [j1 : Field E] [j2 : Algebra E B] [j3 : Algebra E C.K] [j4 : CharP B 2] [j5 : Fintype E] [j6 : Fintype Gc] [j7 : Nonempty Gc] [j8 : Fintype Gs]
  [j9 : Fintype Cs] [j10 : Fintype Sp] [j11 : AddCommGroup Tg] [j12 : Fintype Tg]
  T : WideNodeRig.Rig B K4 C.K Yy
  x : Fin (4 * 31 + 3) ↪ C.K
  (R0 S : Kit (bytes C))
  hR : R0.h = hB T.sy T.P.p
  r0 : (bytes C).Rec
  p : Plan E B C.K Gc Gs Cs Sp Tg rowP
  k2 : C.Ty → ℕ
  kind : ∀ id, Lf (bytes C) ⊕ Nd (bytes C) 63 (k2 id)
  emb : ∀ id, (Fin (63 + 1) × Fin (k2 id + 1) → C.K) → C.Word
  row : r ∈ srows
  both : WideNodeRig.Rig.Both K1 T x D hR r0 p (framed (WideNodeRig.Rig.sizes S k2 kind emb S.slice) D.w) k2 kind emb r π ap
  hn : ∀ id, D.node id = false ↔ (kind id).isLeft
  slice : C.Ty → C.Hd → C.Sl → List (bytes C).Rec → ℕ → C.Word → (bytes C).Body
  parsed : WideNodeRig.Rig.Parsed K1 T x D hR r0 p (framed (WideNodeRig.Rig.sizes S k2 kind emb S.slice) D.w) k2 kind emb slice
  G : Spec (framed (WideNodeRig.Rig.sizes S k2 kind emb slice) D.w).sys
  X : Told (framed_is (WideNodeRig.Rig.sizes S k2 kind emb slice) D.w) V.par G
  a : Base Yy T.P.p T.sy X.toReads
  t : Cells a M Bs Kt Jb Bk
  u : t.Calls G
  wits : Wits T.sy X.toReads X.d0.2
  N : ℝ
  hT : (n : ℝ) ^ 10 ≤ 2 ^ r.bits
  hN : N ≤ 2 ^ 46
  fields : X.Fd ≤ 8 * n
  work : (X.bare.reading u.closer.seals u.closer.call).game.ledgerGame.use.Hyp X.Q n N (r.W r.cm) fun k : Bool => bif k then r.W 64 else r.W r.dg
  names : (X.bare.reading u.closer.seals u.closer.call).game.M.law.P (X.bare.reading u.closer.seals u.closer.call).game.ledgerGame.ShortCol ≤
    r.ch * n / 2 ^ 127
attribute [instance] Both.j1 Both.j2 Both.j3 Both.j4 Both.j5 Both.j6 Both.j7 Both.j8 Both.j9 Both.j10 Both.j11 Both.j12
/-- These are the premises: both_read. -/
theorem Both.bound (a : Both) : a.X.p.val (fun _ => a.G.μ) (fun tr o => ind (a.X.bare.Broken tr
    (a.u.closer.seals.v9 (tr ∘ a.u.closer.call) id o))) (fun _ => none) + 1 / 2 ^ 69 ≤ a.r.level :=
  WideNodeRig.Rig.both_read a.row a.both a.hn a.parsed a.V a.G a.X a.u a.wits a.N a.n a.hT a.hN a.fields a.work a.names
/-- The programs are those of the types, among them tops with 0, 2, 4 and 8 steps a climb on as many calls as the format's types at j = 31 have.
On some table of the oracle, the test of block proofs accepts a merge proof as a top, a head, and a group with its approval. Only types without a climb
take the top, and only types with four names the head. -/
def Both.Seals (a : Both) : Prop := (∃ deg κ hκ bat, a.t.Named deg (κ := κ) hκ bat) ∧
  (∀ c ∈ [0, 2, 4, 8], ∃ τ τ', ((a.t.cut τ).Climbs 8 c ∧ (a.t.laid τ).g.s = 1901 + 8 * c) ∧ (a.t.cut τ').Climbs 6 c ∧ (a.t.laid τ').g.s = 953 + 6 * c) ∧
  ∃ ts o x z w, ((∀ τ, a.t.types.kind τ (.inr (.inr o)) → (a.t.cut τ).Climbs 6 0 ∧ (a.t.laid τ).g.s = 953) ∧
    ∀ τ, a.t.types.kind τ (.inr (.inl x)) → (a.t.cut τ).Four ∧ (a.t.laid τ).g.s = 10) ∧ (a.u.closer.seals.V9 ts (.inr (.inr o)) ∧ a.D.node o.rc.id = true) ∧
  a.u.closer.seals.V9 ts (.inr (.inl x)) ∧ a.u.closer.seals.V9 ts (.inl (z, some w)) ∧ (∀ b l, a.X.typed z.rc.id b l) ∧ a.X.appr w.rc.id
section
open NarrowNodeRig
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] [CharP K 2]
  (T : Full B K' K1 K ι E Gc Gs Cs Sp Tg) (r : NRow)
open Polynomial in
/-- A group and an approval on one inner port, in format and passing Check, on the kit with no node. -/
theorem pair1 : ∃ x y b c, x.id = true ∧ y.id = false ∧ b.y.2.1 = c.y.2.1 ∧ Fine (C := T.car1) (T.lays1 r) x b ∧ Fine (C := T.car1) (T.lays1 r) y c := by
  let ρ0 : T.Cg' := (default : T.Cg)
  let s : (bytes T.car1).Step := ⟨default, 0, default, (ρ0.1, ((Pi.single 0 (-T.τ), 0), ρ0.2.1.2), ρ0.2.2.1, 0, ρ0.2.2.2.2)⟩
  have tp : ∀ (w : ℕ) (o : Fin 32), (32 * w + o) % 32 = o := fun _ _ => by omega
  have iG : T.IsLeaf (C := T.car1) T.std1 (T.kit1 r) true (T.tp1 r).lf 1024 128 512 Rig.ntG :=
    ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ => trivial, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  obtain ⟨x, b, d, ys, x1, x2, x3, x4, x5, x6, x7⟩ := (T.G1 r).zero rfl (fun _ => tp _) T.r0.hd 0 s
  obtain ⟨y, c, f, zs, y1, -, y3, y4, y5, y6, y7⟩ := (T.A1 r).zero rfl (fun _ => tp _) T.r0.hd 0 s
  obtain ⟨_, xh, xs, xn⟩ := x
  obtain ⟨_, yh, ys, yn⟩ := y
  cases x1; cases y1
  refine ⟨⟨true, xh, xs, xn⟩, ⟨false, yh, ys, yn⟩, b, c, rfl, rfl, ?_, ⟨x5, x7 (((T.G1 r).ver.acc _ _ _ _ rfl x5 x6).mp ?_), _, _, x6⟩,
    ⟨y5, y7 (((T.A1 r).ver.acc _ _ _ _ rfl y5 y6).mp ?_), _, _, y6⟩⟩
  · have k : ∀ {z} {g : Dat 56 z → B}, g = 0 → byts T.sy (seg 0 g) = byts T.sy (List.ofFn fun _ : Fin 56 => 0) := fun e =>
      (byts_rd T.sy (n := 56) (by simp)).symm.trans (congrArg _ (congrArg _ (funext fun _ => congrFun ((rd_seg _ _ id).trans (segL_nil _ e)) _)))
    exact ((congrArg (·.2.1) x6.y).trans (k (x4 0 3 (by decide)))).trans ((congrArg (·.2.1) y6.y).trans (k (y4 0 3 (by decide)))).symm
  · have g : ∀ i, Rig.gx iG (i + 1) (opt _ (Sum.elim d 0)) = 0 := fun i => segL_nil _ (x4 _ _ (by simp))
    refine (T.G1 r).e.pass_zero (fun q => free_of fun e => T.τ_out (algebraMap B K' ((T.G1 r).e.at ⟨true, xh, xs, xn⟩ q ^ 640)) ?_)
      ((comp_eq (g 0).symm).symm.trans (map_zero _)) ((comp_eq (g 4).symm).symm.trans (map_zero _)) ((comp_eq (g 4).symm).symm.trans (map_zero _))
      (fun i => (comp_eq (g (i + 1)).symm).symm.trans (map_zero _)) ((comp_eq (g 5).symm).symm.trans (map_zero _)) (fun _ _ => rfl)
      (fun _ => (zero_add _).trans (congrArg (·.2.2.2) x2)) fun _ _ => mul_zero _
    rw [x3] at e
    change eval _ (ClaimLayer.Mod (Pi.single (0 : Fin 640) (-T.τ))) = 0 at e
    rw [ClaimLayer.Mod, ClaimLayer.pol, Fintype.sum_eq_single (0 : Fin 640) fun _ n => by rw [Pi.single_eq_of_ne n, C_0, zero_mul]] at e
    rw [← IsScalarTower.algebraMap_apply, map_pow]
    simpa [add_neg_eq_zero] using e
  · have g : ∀ i k, (i, k) ≠ (0, 0) → segL (fun m => Sum.inl ((T.A1 r).ex i k m)) (Sum.elim f (0 : Fin 37 × (Fin 16 ⊕ Dat 177 ⊥) → B)) = 0 :=
      fun i k n => segL_nil _ (y4 _ _ n)
    exact (T.A1 r).e.pass_zero ((congrArg _ (y3 1)).trans (congrFun (Prod.mk.inj (Prod.mk.inj T.exQ.choose_spec.2.2.1).2).1 _))
      ((comp_eq (g 1 0 (by decide)).symm).symm.trans (map_zero _)) ((comp_eq (g 2 0 (by decide)).symm).symm.trans (map_zero _)) fun q =>
      (comp_eq ((comp_eq (segL_nil (u := Sum.elim f (0 : Fin 37 × (Fin 16 ⊕ Dat 177 ⊥) → B)) (fun x => .inr (q, .inr x)) rfl).symm).symm.trans
        (map_zero _)).symm).symm.trans (map_zero _)
/-- The one bit of the toy group's witness, as a form on its rows. -/
noncomputable def bitForm : Quartic (Rig.Wl → Fin 16 × Fin 4 → Polynomial F2) :=
  ⟨.X (Polynomial.lcoeff F2 0 ∘ₗ LinearMap.proj (0 : Fin 16 × Fin 4) ∘ₗ LinearMap.proj (some 0, 0)), by simp⟩
theorem bitForm_ev (w) : bitForm.ev w = (w (some 0, 0) 0).coeff 0 := MvPolynomial.eval_X _
theorem byte_zero : (fun _ : List ℕ => byteOf fun _ => 0) = 0 := funext fun _ => by simp [byteOf]
theorem no_y1 {s : Str} (l : s.length = 2 * 128) (j) : (port4 T.sy s).y1 j = z64 := (hshB T.sy).symm_apply_eq.2 (funext fun o =>
  (List.getD_eq_default _ _ (by simp; omega)).trans (T.s0.symm.trans (by fin_cases o <;> rfl)))
variable (V : Side K) (ek : Wd 32 ≃ (Fin 32 → E)) (rd : Wd 48 ≃ (Fin 3 → K)) {π : B →ₗ[F2] K} (lo : Low T.sy π)
include V ek rd lo
theorem one_case (k : r.Holds) (K0 : r.K = 0) {c : CRow} (row : c ∈ crows) (n : ℕ) (hn : (n : ℝ) ^ 10 ≤ 2 ^ c.bits) :
    ∃ a : One, a.c = c ∧ a.n = n ∧ a.Seals ∧ Idle a.X := by
  obtain ⟨q, -⟩ := ok_exists (T.sd V ek rd)
  have hF : ∀ z, (T.sd V ek rd).rd ((T.sd V ek rd).Fk z) = T.Fk.fn (ek z) := fun _ => rd.apply_symm_apply _
  obtain ⟨⟨_, ph, ps, pn⟩, ⟨_, ah, as, an⟩, b, b', rfl, rfl, φ, fp, fa⟩ := pair1 T r
  obtain ⟨F, fee, t⟩ := tie_exists (T.sd V ek rd) (port4 T.sy b.y.1) (no_y1 T (by
    obtain ⟨-, -, u, ys, s⟩ := fp
    exact (congrArg (·.1.length) s.y).trans ((T.G1 r).by_len _ 0 2))) ((T.kit1 r).pick true pn)
  let Z := {reads4 T.sy (T.kit1 r) T.std1.flat.w (T.sd V ek rd) (fun _ => rfl) (fun _ => ⟨F, z64, []⟩) (fun _ => fee) (fun _ c => c.elim 0 (·.1))
    (T.σ.pc (C := T.car1)) true false (·.2.1) rfl (fun _ _ w e => (Side.arows _ ek ek (fun _ => rfl) hF _).2 ⟨w.2.1, w.2.2, e⟩)
    fun _ _ _ _ _ _ _ _ => rfl with
      wit := fun x => witAt (fun _ => byteOf fun _ => x.1) _
      rows := fun _ _ _ _ _ _ _ _ _ ok _ e => absurd (fee.symm.trans (congrArg (fun x : Stmt _ => x.f.fee) e)) ok.fee0.ne}
  let a := Rig.base (C := T.car1) (T := T.toRig) (D := T.std1.flat) (Z := Z) rfl ⟨rfl, fun _ => rfl⟩ lo rfl
  choose cut s m z kd cl using fun τ : _ × Bool => Rig.leaf_cuts (a := a) rfl (T.G1 r) (T.A1 r) (T.lays1 r) rfl rfl
    (fun _ _ => congrArg (parse T.σ.pcw)) T.r1 τ.2 τ.1 T.fl ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.card_fin 40, Nat.card_fin 37⟩
  obtain ⟨ce, _, G, u, -, nm, h⟩ := cells_exist _ _ cut (fun _ _ => True) s m cl T.cs.1 T.p.hL (Nat.card_eq_fintype_card.symm.trans T.cι)
    (@Spec.std _ (inferInstanceAs (Fintype Bool)) (.plain _) Unit none)
  have tp : Z.Ties ⟨true, ph, ps, pn⟩ ((fm _ _).hd true b.y b.rt) := by
    rw [Reads.Ties, grp, if_pos (by rfl)]; exact t
  let op : (bytes T.car1).Occ := .mk ⟨true, ph, ps, pn⟩ (fun _ => none) fun _ j => j.elim0
  let oa : (bytes T.car1).Occ := .mk ⟨false, ah, as, an⟩ (fun _ => none) fun _ j => j.elim0
  obtain ⟨l, H, v⟩ := (h [((none, true), [.inr (.inl ⟨true, ph, ps, pn⟩)]), ((some true, false), [.inl (op, some oa)])] ⟨fun a h => by
      have := (Nat.clog_le_iff_le_pow one_lt_two).2 (z a.1).2
      have : Nat.clog 2 a.2.length = 0 := by fin_cases h <;> exact Nat.clog_one_right 2
      have : Nat.clog 2 2 ≤ 1 := (Nat.clog_le_iff_le_pow one_lt_two).2 (by decide)
      show _ + Nat.clog 2 2 + _ ≤ _; omega,
    by have := (z (none, true)).1; have := (z (some true, false)).1; simp; omega⟩ (List.forall_mem_cons.2
      ⟨List.forall_mem_singleton.2 ⟨⟨kd _ ▸ ⟨_, rfl, rfl⟩, trivial⟩, b, fp, tp⟩, List.forall_mem_singleton.2 (List.forall_mem_singleton.2
        ⟨⟨kd _ ▸ ⟨rfl, rfl⟩, trivial⟩, b, fp, tp, by rintro _ ⟨⟩; exact ⟨b', fa, φ⟩⟩)⟩)).exists
  have w : ∀ m, 0 < c.W m := fun m => div_pos (wf0 _) (Nat.cast_pos.2 (crows_hold.2 c row).1.1)
  have ap : ∀ id b l, Z.typed id b l → ¬ Z.appr id := fun _ _ _ a b => nomatch a.symm.trans b
  let j : Job (T.sd V ek rd).par := ⟨q, 0, 0, [], [], [], fun _ _ => V.par.k0, fun _ => V.par.k0, fun _ => rd.symm 0⟩
  have i := idle1 Z ap (T.r1, (blank _ _).2.2) j (G l) (u l).closer.seals (u l).closer.call (k := false) (fun _ => rfl) (fun _ _ _ _ => rfl) n (w 60) (w 62)
  exact ⟨{ C := T.car1, B := B, K4 := K', K1 := K1, Bs := K', Kt := K, Yy := ι, Jb := Fin 128, Bk := K, L := K, J := _, I := _, A1 := _, A2 := _, T2 := _
           Eq := _, σ := _, Q := _, M := T.NN T.p1, D := T.std1, V := T.sd V ek rd, r := r, π := _, ap := _, n := n, sy := T.sy, p := T.P.p
           R := T.kit1 r, R0 := _, Y := _, G := G l, X := idle Z ap (T.r1, (blank _ _).2.2) j (G l), a := a, t := ce, u := u l
           wits := ⟨by
             rintro _ _ _ ⟨⟩
             exact ⟨T.tp1 r, fun w => Rig.wn w, fun _ _ => bitForm, rfl, fun _ _ => rfl, fun _ w =>
               congrArg (witAt · _) (funext fun _ => congrArg byteOf (funext fun _ => (bitForm_ev w).symm))⟩, congrArg (witAt · _) byte_zero, rfl⟩
           kit := k, K0 := K0, built := T.built1 r k, pay := ap, c := c, row := row, hT := hn
           fields := Nat.zero_le _, work := i.1, names := i.2.trans (by positivity) }, rfl, rfl,
    ⟨⟨_, _, _, _, nm⟩, _, _, op, oa, v _ (.head _) _ (.head _), v _ (.tail _ (.head _)) _ (.head _), fun _ _ => rfl, rfl⟩, _, rfl, rfl⟩
theorem both_case (row : r ∈ srows) (K0 : 402 + 1 ≤ r.K) (n : ℕ) (hn : (n : ℝ) ^ 10 ≤ 2 ^ r.bits) : ∃ a : Both, a.r = r ∧ a.n = n ∧ a.Seals ∧ Idle a.X := by
  have k := (srows_sealed r row).holds
  let Γ := T.gam r 0 0
  let S := T.kit r Γ fun _ _ _ _ _ _ => T.b0
  let W : WideNodeRig.Rig B K' K ι := {T.toRig with x2 := T.pts _}
  obtain ⟨dr, nd, -⟩ := T.named_met r row K0 V ek rd 0 0 fun _ _ _ _ _ _ => T.b0
  have bo := WideNodeRig.Rig.both_low (C := T.car) (T := W) (x := T.x2) dr
  obtain ⟨slice, sl⟩ := bo.parsed
  let R := WideNodeRig.Rig.sizes (C := T.car) S (fun _ => 402) S.kind S.emb slice
  have i4 : T.IsFour (C := T.car) (·.1.1) (Fin.ofNat 4 ·) id (Fin.castAdd 4) T.std R .four := {T.is4 r Γ fun _ _ _ _ _ _ => T.b0 with}
  have i1 : T.IsOne (C := T.car) T.κ1 (·.1.2) id 0 T.std R .one := {T.is1 r Γ fun _ _ _ _ _ _ => T.b0 with}
  have iG : T.IsLeaf (C := T.car) T.std R .grp (T.tp r).lf 1024 128 512 Rig.ntG := {T.isG r Γ fun _ _ _ _ _ _ => T.b0 with}
  have iA : T.IsLeaf (C := T.car) T.std R .app T.apLf 16 0 177 Rig.ntA := {T.isA r Γ fun _ _ _ _ _ _ => T.b0 with}
  let A := Rig.app iA T.sz T.s0 T.exQ.choose_spec.2.1 T.exQ.choose_spec.2.2.2 (T.Ap r).prod
  let lays : ∀ id, Lay (bytesB T.sy T.P.p T.std R rfl) id := fun
    | .four => i4.nf.lay rfl | .one => i1.nf.lay rfl | .grp => (Rig.grp iG).lay rfl | .app => A.lay rfl
  obtain ⟨q, -⟩ := ok_exists (T.sd V ek rd)
  have hF : ∀ z, (T.sd V ek rd).rd ((T.sd V ek rd).Fk z) = T.Fk.fn (ek z) := fun _ => rd.apply_symm_apply _
  obtain ⟨⟨_, ph, ps, pn⟩, ⟨_, ah, as, an⟩, b, b', rfl, rfl, φ, fp, fa⟩ := T.pair' r Γ fun _ _ _ _ _ _ => T.b0
  replace fp : Fine lays ⟨.grp, ph, ps, pn⟩ b := ⟨fp.1, fp.2.1, fp.2.2.imp fun _ => .imp fun _ s => {s with}⟩
  replace fa : Fine lays ⟨.app, ah, as, an⟩ b' := ⟨fa.1, fa.2.1, fa.2.2.imp fun _ => .imp fun _ s => {s with}⟩
  obtain ⟨-, x, -, -, -, -, c4, -⟩ := T.nested r 0 0 (fun _ _ _ _ _ _ => T.b0) T.r0.hd fun _ _ _ => default
  obtain ⟨-, -, -, -, c1⟩ := T.slots r 0 0
  obtain ⟨Wy, zy, ey⟩ := c1 _ _ c4
  obtain ⟨⟨_, yh, ys, yn⟩, d, ⟨⟩, -, -, -, -, f1, f2, _, f3⟩ := i1.proves_flat T.sp.2 (fun _ _ => id) id (fun _ => rfl) T.r0.hd _ Wy zy ey fun _ _ _ => default
  have fy : Fine lays ⟨.one, yh, ys, yn⟩ d := ⟨f1, f2, _, _, f3⟩
  have d0 : ∀ i ≤ R.sys.last .one, (ys i).d.2.1 ≤ 0 := fun i l => (f3.len i l).ge
  obtain ⟨F, p0, fee, t⟩ := tie_low_exists (T.sd V ek rd) (port4 T.sy b.y.1) (no_y1 T (by
    obtain ⟨-, -, u, ys, s⟩ := fp
    exact (congrArg (·.1.length) s.y).trans ((Rig.grp iG).by_len _ 0 2))) (R.pick .grp pn)
  let Z := {reads4 T.sy R T.std.w (T.sd V ek rd) (fun _ => rfl) (fun _ => ⟨F, z64, []⟩) (fun _ => fee) (fun _ c => c.elim 0 (·.1))
    (T.σ.pc (C := T.car)) .grp .app (·.2.1) rfl (fun _ _ w e => (Side.arows _ ek ek (fun _ => rfl) hF _).2 ⟨w.2.1, w.2.2, e⟩)
    fun _ _ _ _ _ _ _ f => congrArg (parse T.σ.pcw) (f one_lt_two) with
      wit := fun x => witAt (fun _ => byteOf fun _ => x.1) _
      rows := fun _ _ _ _ _ _ _ _ _ ok _ e => absurd (fee.symm.trans (congrArg (fun x : Stmt _ => x.f.fee) e)) ok.fee0.ne}
  let a := Rig.base (C := T.car) (T := T.toRig) (D := T.std) (Z := Z) rfl ⟨rfl, fun _ => rfl⟩ lo rfl
  let st : Fin 4 → ℕ := ![0, 2, 4, 8]
  have s8 : ∀ J, st J ≤ 8 := by decide
  let on : ((Bool × Fin 4) ⊕ (Bool × Fin 8) ⊕ Bool) × Bool → List (bytes T.car).Rec → Prop := fun τ l => let x := l.getD 0 T.r0
    τ.1.elim (fun z => (x.st 0).d.2.1 ≤ st z.2 ∧ ∀ J < z.2, st J < (x.st 0).d.2.1)
      (Sum.elim (fun z => (T.sd V ek rd).par.pb (Z.stm x.hd).f.l = z.1 ∧ R.pick x.id x.nv = z.2) fun _ => True)
  let Ft : ((Bool × Fin 4) ⊕ (Bool × Fin 8) ⊕ Bool) × Bool → Shown (framed R T.std.w).sys → Prop := fun τ y => Fit lays Z y ∧
    ∀ o, y = .inr (.inr o) → ∀ i ≤ R.sys.last o.rc.id, (o.rc.st i).d.2.1 ≤ τ.1.elim (st ·.2) 0
  have cuts : ∀ τ : ((Bool × Fin 4) ⊕ (Bool × Fin 8) ⊕ Bool) × Bool, ∃ (i : Cut a (T.NN T.p1)) (s n : ℕ), (s ≤ 1984 ∧ n ≤ 2 ^ 19) ∧
      i.kind = τ.1.elim (fun z y => ∃ o, y = .inr (.inr o) ∧ o.rc.id = bif z.1 then Ty.four else Ty.one) (Sum.elim (fun z => bif z.1 then
        leafKind Ty.grp Ty.app none else fun y => ∃ x, y = .inr (.inl x) ∧ x.id = Ty.grp ∧ (T.sd V ek rd).par.pb (Z.stm x.hd).f.l = false)
        fun b => leafKind Ty.grp Ty.app (some b)) ∧
      i.Closes (M := T.NN T.p1) T.N0ok.deg T.κ.linearIndependent τ.2 (Ft τ) s n ∧
      τ.1.elim (fun z => i.Climbs (bif z.1 then 8 else 6) (st z.2) ∧ s = bif z.1 then 1901 + 8 * st z.2 else 953 + 6 * st z.2)
        (Sum.elim (fun z => z.1 = false → i.Four ∧ s = 10) fun _ => True) := by
    have lf := fun τ m => Rig.leaf_cuts (a := a) rfl (Rig.grp iG) A lays rfl rfl (fun _ _ => congrArg (parse T.σ.pcw)) T.r0 m τ T.fl ⟨rfl, rfl⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.card_fin 40, Nat.card_fin 37⟩
    have c : Nat.card Sc = 20865 := by simp
    rintro ⟨⟨_ | _, J⟩ | ⟨_ | _, g⟩ | τ, m⟩
    · obtain ⟨s, t, h, u, x⟩ := i1.top T.r0 (s8 J)
      refine ⟨_, _, _, ?_, ?_, (top_closes (a := a) (M := T.NN T.p1) T.N0ok.deg _ m _ ⟨i1.nf, _, s8 J, u⟩ h x
        fun _ _ => trivial).mono ?_, ⟨congrArg (· + 1) i1.last.1, _, u⟩, Nat.card_fin _⟩
      · have := s8 J; rw [Nat.card_fin, c]; omega
      · rfl
      rintro _ ⟨⟨⟨_, _, _, _⟩, _⟩, rfl, ⟨⟩⟩ ⟨⟨b, n, c, f⟩, dp⟩ _ ⟨⟩
      rw [u]; exact ⟨b, f.imp fun _ => .imp fun _ s => ⟨fun i l => ⟨dp _ rfl i l, (n i l).2⟩, {s with}, c⟩⟩
    · obtain ⟨s, t, h, u, x⟩ := i4.top T.r0 (s8 J)
      refine ⟨_, _, _, ?_, ?_, (top_closes (a := a) (M := T.NN T.p1) T.N0ok.deg _ m _ ⟨i4.nf, _, s8 J, u⟩ h x
        fun _ _ => trivial).mono ?_, ⟨congrArg (· + 1) i4.last.1, _, u⟩, Nat.card_fin _⟩
      · have := s8 J; rw [Nat.card_fin, c]; omega
      · rfl
      rintro _ ⟨⟨⟨_, _, _, _⟩, _⟩, rfl, ⟨⟩⟩ ⟨⟨b, n, c, f⟩, dp⟩ _ ⟨⟩
      rw [u]; exact ⟨b, f.imp fun _ => .imp fun _ s => ⟨fun i l => ⟨dp _ rfl i l, (n i l).2⟩, {s with}, c⟩⟩
    · have f : (T.std.fl (64 + (Rig.grp iG).toLeafFmt.nO) - 1) / 68 + 1 + T.std.dep .grp + 4 = 10 := by
        rw [T.fl]; show (68 * ((64 + 128 + 71) / 68) - 1) / 68 + 1 + 3 + 4 = 10; decide
      refine ⟨.low (Rig.grp iG).toLeafFmt rfl T.r0, _, _, ?_, funext fun _ => rfl,
        (low_closes (a := a) (M := T.NN T.p1) T.N0ok.deg _ m (Rig.grp iG).toLeafFmt rfl T.r0).mono ?_, fun _ => ⟨trivial, f⟩⟩
      · rw [f]; decide
      rintro _ ⟨⟨_, _, _, _⟩, rfl, ⟨⟩, -⟩ ⟨⟨b, f, t⟩, -⟩ _ ⟨⟩
      exact ⟨b, f.2.2.imp fun _ => .imp fun _ s => ⟨s, f.2.1, t⟩⟩
    · obtain ⟨i, s, n, x, y, z⟩ := lf none m
      exact ⟨i, s, n, ⟨x.1.trans (by decide), x.2.trans (by decide)⟩, y, z.mono fun _ _ => And.left, nofun⟩
    · obtain ⟨i, s, n, x, y, z⟩ := lf (some τ) m
      exact ⟨i, s, n, ⟨x.1.trans (by decide), x.2.trans (by decide)⟩, y, z.mono fun _ _ => And.left, trivial⟩
  choose cut s m z kd cl sz using cuts
  obtain ⟨ce, e, G, u, ⟨ec, eo⟩, nm, h⟩ := cells_exist _ _ cut on s m cl T.cs.1 T.p.hL (Nat.card_eq_fintype_card.symm.trans T.cι)
    (@Spec.std _ (inferInstanceAs (Fintype Ty)) (.plain _) Unit none)
  have tp : Z.Ties ⟨.grp, ph, ps, pn⟩ ((fm _ _).hd .grp b.y b.rt) := by
    rw [Reads.Ties, grp, if_pos (by rfl)]; exact t
  let oc : (bytes T.car).Rec → (bytes T.car).Occ := fun x => .mk x (fun _ => none) fun _ j => j.elim0
  obtain ⟨l, H, v⟩ := (h [((.inl (false, 0), false), [.inr (.inr (oc ⟨.one, yh, ys, yn⟩))]),
    ((.inr (.inl (false, R.pick .grp pn)), true), [.inr (.inl ⟨.grp, ph, ps, pn⟩)]),
    ((.inr (.inr true), false), [.inl (oc ⟨.grp, ph, ps, pn⟩, some (oc ⟨.app, ah, as, an⟩))])] ⟨fun a h => by
      have := (Nat.clog_le_iff_le_pow one_lt_two).2 (z a.1).2
      have : Nat.clog 2 a.2.length = 0 := by fin_cases h <;> exact Nat.clog_one_right 2
      have : Nat.clog 2 3 ≤ 2 := (Nat.clog_le_iff_le_pow one_lt_two).2 (by decide)
      show _ + Nat.clog 2 3 + _ ≤ _; omega,
    by have := (z (.inl (false, 0), false)).1; have := (z (.inr (.inl (false, R.pick .grp pn)), true)).1; have := (z (.inr (.inr true), false)).1
       simp; omega⟩ (List.forall_mem_cons.2
      ⟨List.forall_mem_singleton.2 ⟨⟨kd _ ▸ ⟨_, rfl, rfl⟩, d0 0 (Nat.zero_le _), nofun⟩, ⟨d, fy⟩, by rintro _ ⟨⟩; exact d0⟩,
        List.forall_mem_cons.2 ⟨List.forall_mem_singleton.2 ⟨⟨kd _ ▸ ⟨_, rfl, rfl, p0⟩, p0, rfl⟩, ⟨b, fp, tp⟩, nofun⟩,
        List.forall_mem_singleton.2 (List.forall_mem_singleton.2 ⟨⟨kd _ ▸ ⟨rfl, rfl⟩, trivial⟩, ⟨b, fp, tp, by rintro _ ⟨⟩; exact ⟨b', fa, φ⟩⟩, nofun⟩)⟩⟩)).exists
  have ke : ∀ τ y, ce.types.kind τ y → (cut (e τ)).kind y ∧ on (e τ) (recs y) := fun τ y k =>
    ⟨(congrFun ec τ ▸ k.1 :), (eo τ).1 ▸ k.2⟩
  have k1 : ∀ τ, ce.types.kind τ (.inr (.inr (oc ⟨.one, yh, ys, yn⟩))) → (ce.cut τ).Climbs 6 0 ∧ (ce.laid τ).g.s = 953 := fun τ k => by
    obtain ⟨x, y⟩ := ke _ _ k
    have w := sz (e τ)
    rw [(eo τ).2, show ce.cut τ = cut (e τ) from congrFun ec τ]; rw [kd] at x
    rcases q : e τ with ⟨⟨_ | _, J⟩ | ⟨_ | _, g⟩ | τ', m⟩ <;> rw [q] at x y w
    · obtain rfl : J = 0 := by_contra fun n => (y.2 0 (Fin.pos_of_ne_zero n)).not_ge (d0 0 (Nat.zero_le _))
      exact w
    · obtain ⟨_, ⟨⟩, ⟨⟩⟩ := x
    · obtain ⟨_, ⟨⟩, -⟩ := x
    · obtain ⟨_, ⟨⟩, -⟩ := x
    · cases x.1
  have k2 : ∀ τ, ce.types.kind τ (.inr (.inl ⟨.grp, ph, ps, pn⟩)) → (ce.cut τ).Four ∧ (ce.laid τ).g.s = 10 := fun τ k => by
    obtain ⟨x, y⟩ := ke _ _ k
    have w := sz (e τ)
    rw [(eo τ).2, show ce.cut τ = cut (e τ) from congrFun ec τ]; rw [kd] at x
    rcases q : e τ with ⟨⟨_, J⟩ | ⟨_ | _, g⟩ | τ', m⟩ <;> rw [q] at x y w
    · obtain ⟨_, ⟨⟩, -⟩ := x
    · exact w rfl
    · cases p0.symm.trans y.1
    · cases x.1
  have k3 : ∀ c ∈ [0, 2, 4, 8], ∃ τ τ', ((ce.cut τ).Climbs 8 c ∧ (ce.laid τ).g.s = 1901 + 8 * c) ∧ (ce.cut τ').Climbs 6 c ∧ (ce.laid τ').g.s = 953 + 6 * c :=
      fun c hc => by
    obtain ⟨J, rfl⟩ : ∃ J, st J = c := by fin_cases hc; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
    exact ⟨e.symm (.inl (true, J), false), e.symm (.inl (false, J), false), by
      rw [(eo _).2, ec, Function.comp, e.apply_symm_apply]; exact sz (.inl (true, J), false),
      by rw [(eo _).2, ec, Function.comp, e.apply_symm_apply]; exact sz (.inl (false, J), false)⟩
  have ap : ∀ id b l, Z.typed id b l → ¬ Z.appr id := fun _ _ _ a b => nomatch a.symm.trans b
  let j : Job (T.sd V ek rd).par := ⟨q, 0, 0, [], [], [], fun _ _ => V.par.k0, fun _ => V.par.k0, fun _ => rd.symm 0⟩
  have i := idle_ok Z ap (T.r0, (blank _ _).2.2) j (G l) n (Wd := fun k : Bool => bif k then r.W 64 else r.W r.dg)
    (lt_of_lt_of_le (by have := k.wb.1; positivity) k.wb.2.2.2.2.2.2.1) (k.W0 r.cm) fun c => by cases c <;> exact k.W0 _
  exact ⟨{ C := T.car, B := B, K4 := K', K1 := K1, Bs := K', Kt := K, Yy := ι, Jb := Fin 128, Bk := K, L := K, J := _, I := _, A1 := _, A2 := _, T2 := _
           Eq := _, σ := _, Q := _, M := T.NN T.p1, D := T.std, V := T.sd V ek rd, r := r, π := _, ap := _, n := n
           E := E, Gc := Gc, Gs := Gs, Cs := Cs, Sp := Sp, Tg := Tg, T := W, x := T.x2, R0 := T.R0 r, S := S, hR := rfl, r0 := T.r0, p := T.p
           k2 := fun _ => 402, kind := S.kind, emb := S.emb, row := row, both := bo, hn := nd, slice := slice
           parsed := fun id => (sl id).imp_left And.right, G := G l, X := idle Z ap (T.r0, (blank _ _).2.2) j (G l), a := a, t := ce, u := u l
           wits := ⟨by
             rintro _ _ _ ⟨⟩
             exact ⟨T.tp r, fun w => Rig.wn w, fun _ _ => bitForm, rfl, fun _ _ => rfl, fun _ w =>
               congrArg (witAt · _) (funext fun _ => congrArg byteOf (funext fun _ => (bitForm_ev w).symm))⟩, congrArg (witAt · _) byte_zero, rfl⟩
           N := 1, hT := hn, hN := by norm_num, fields := i.1, work := i.2.1, names := i.2.2.1.trans (by positivity) }, rfl, rfl,
    ⟨⟨_, _, _, _, nm⟩, k3, _, _, _, _, _, ⟨k1, k2⟩, ⟨v _ (.head _) _ (.head _), rfl⟩, v _ (.tail _ (.head _)) _ (.head _), v _ (.tail _ (.tail _ (.head _))) _ (.head _),
    fun _ _ => rfl, rfl⟩, _, rfl, rfl⟩
end
/-- **All premises of stage1_read and of both_read hold together**, at every row (for both_read, with room for merge proofs of size 31) and every bound n on
work up to the row's. -/
theorem read_met (n : ℕ) : (∀ c ∈ crows, (n : ℝ) ^ 10 ≤ 2 ^ c.bits → ∃ a : One, a.c = c ∧ a.n = n ∧ a.Seals ∧ Idle a.X) ∧
    ∀ r ∈ srows, 402 + 1 ≤ r.K → (n : ℝ) ^ 10 ≤ 2 ^ r.bits → ∃ a : Both, a.r = r ∧ a.n = n ∧ a.Seals ∧ Idle a.X := by
  obtain ⟨B, K', K1, K, E, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, T, -, -, π, -, -, -, lo⟩ := NarrowNodeRig.full_low 1
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap B K).injective 2
  obtain ⟨-, ⟨ek⟩, ⟨rd⟩⟩ := ser_exists T.p 12
  let V : Side K := ⟨⟨zero 31, zero_len _⟩, 2, 0, fun _ => z64, 0, fun _ => rd.symm 0, 0, 0, fun _ => [], by simp, fun _ _ => none, fun _ _ _ _ _ => true⟩
  exact ⟨fun _ row => one_case T _ V ek rd lo n0_60_1a_ok rfl row n, fun r row K0 => both_case T r V ek rd lo row K0 n⟩
end LoggedLedger.Read
#print axioms LoggedLedger.Read.One.bound
#print axioms LoggedLedger.Read.Both.bound
#print axioms LoggedLedger.Read.read_met
