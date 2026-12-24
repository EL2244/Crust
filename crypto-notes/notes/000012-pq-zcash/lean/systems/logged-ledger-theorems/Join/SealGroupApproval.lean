import Join.SealFullKit
/-! The premises of stage1_spec, met on a kit of group and approval alone. -/
open Finset Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxRecDepth 4000
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame ApprovalProof ApprovalProof.Plan WitnessLedger WitnessLedger.Par WitnessLedger.Real
namespace NarrowNodeRig
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] [CharP K 2]
namespace Full
variable (T : Full B K' K1 K ι E Gc Gs Cs Sp Tg) (r : NRow)
noncomputable abbrev car1 : Car := {T.car with Ty := Bool}
def ty (b : Bool) : Ty := bif b then .grp else .app
def std1 : Std T.car1 := ⟨fun _ => false, T.std.fill, 0, fun b => T.std.lM (ty b), fun _ _ => [], 0, fun b => T.std.lO (ty b), fun _ => 2 * 56,
  fun _ => 2 * 2048, fun b => T.std.lS (ty b), fun b => T.std.dep (ty b), fun b => T.std.plc (ty b), T.std.nx, fun b => T.std.g (ty b)⟩
noncomputable abbrev W1 := T.σ.reading (C := T.car1) T.Q
noncomputable abbrev tp1 := T.tip (C := T.car1) (·.2.1) (·.2.2.2) (·, 0) r.e
noncomputable abbrev ap1 := (T.p.ap (S := bytes T.car1) T.Pk T.Fk T.Q.Yf T.W1.col T.Q.w1 T.Q.w2 T.Q.w3 T.W1.mR T.W1.my T.W1.mT T.W1.mW fun k z => (0, k, z)).lf
def b1 : (bytes T.car1).Body := ⟨default, default, default, default, fun _ => ⟨zero 32, zero_len _⟩, default⟩
noncomputable def r1 : (bytes T.car1).Rec := ⟨true, T.r0.hd, fun _ => ⟨default, 0, default, default⟩, 0⟩
/-- Full.kit less its nodes. -/
noncomputable abbrev kit1 : Kit (bytes T.car1) where
  rd _ := ⟨63, 402, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  rl _ _ _ := ⟨0, 0, r.dN.x1 * (63 + 1), r.dN.x2 * (402 + 1), r.dN.x3 * ((63 + 1) * (402 + 1)), 0, 0, 0, T.zz _, T.zz _, T.zz _⟩
  sh _ _ _ := (r.dN.s1, r.dN.s2, r.dN.s3)
  kind b := .inl (bif b then (T.tp1 r).lf else T.ap1)
  ℓ b := (T.R0 r).ℓ (ty b)
  depth b := (T.R0 r).depth (ty b)
  slots b := (ty b).slots
  pick b := (T.R0 r).pick (ty b)
  types _ _ _ := []
  allowed _ _ := True
  rule _ _ _ _ := False
  fmt _ _ _ _ _ _ _ := True
  nm := (T.R0 r).nm
  b b := (T.R0 r).b (ty b)
  law b := T.law (ty b)
  h := hB T.sy T.P.p
  encLeaf _ _ := (0, [])
  encNode _ _ _ := (0, [])
  cap b := (T.R0 r).cap (ty b)
  D _ _ _ := ([], 0, 0)
  ε b := (T.R0 r).ε (ty b)
  Rel b := (T.R0 r).Rel (ty b)
  w0 := 0
  emb _ := id
  en := id
  ev cl _ := cl
  slice _ _ _ _ _ _ := T.b1
  φ _ _ _ _ _ _ := True
  α _ _ _ := 0
  Ψ _ _ _ := 0
  wb := r.wb
  W := r.W 64
  W' := 1
noncomputable def G1 : T.Grp (C := T.car1) T.std1 (R := T.kit1 r) rfl true :=
  Rig.grp (er := r.e) ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ => trivial, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
noncomputable def A1 : T.App (C := T.car1) T.std1 (R := T.kit1 r) rfl T.W1 false :=
  Rig.app (P := T.Pk) (F := T.Fk) ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ => trivial, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩ T.sz T.s0
    T.exQ.choose_spec.2.1 T.exQ.choose_spec.2.2.2 (T.Ap r).prod
noncomputable def lays1 : ∀ id, Lay (bytesB T.sy T.P.p T.std1 (T.kit1 r) rfl) id | true => (T.G1 r).lay rfl | false => (T.A1 r).lay rfl
noncomputable def press1 (x : Unit → T.car.Hd) : Press (C := T.car1) T.σ T.Q (T.kit1 r) T.std1.w T.Pk T.Fk fun k z => (0, k, z) :=
  ⟨false, rfl, fun _ => rfl, 0, fun _ => rfl, Unit, x, fun _ => ⟨zero 112, zero_len _⟩, 0, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by rw [T.sz.1]; rfl⟩
variable (k : r.Holds)
include k
theorem pay1 : (framed (T.kit1 r) T.std1.w).Pay r true (T.tp1 r) KitInstances.ρ0 := by
  have s := halves (halves (halves T.onto).2).1
  have s2 := halves s.2
  have s3 := halves s2.2
  have ix := T.tip_ix (C := T.car1) (·.2.1) (·.2.2.2) (·, 0) r.e
  refine ⟨rfl, ⟨.head _, k.wb.2.2.2.1, k.wb.2.1, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun e => one_ne_zero ((T.tip_τ (C := T.car1) ..).symm.trans (LinearMap.congr_fun e 1)), ⟨by simp, by convert T.dL.near⟩,
    fun _ _ _ => ⟨(card_singleton _).trans_le (by decide), Nat.zero_le _⟩, ⟨unif_of s.1, unif_of s2.1,
      fun _ _ => ⟨unif_of s3.1, unif_of s3.1, unif_of s3.1⟩, unif_of (halves s3.2).1, unif_of (halves s3.2).2⟩,
    ⟨fun _ _ _ _ e => congrArg Subtype.val (T.pt.symm.injective (finProdFinEquiv.injective (Fin.ext e))), fun _ => Fin.is_lt _⟩,
    ⟨rfl, rfl, le_rfl, le_rfl⟩, fun _ _ _ h => h ()⟩
theorem built1 : (framed (T.kit1 r) T.std1.w).Built K' K1 (bytesB T.sy T.P.p T.std1 (T.kit1 r) rfl) r (fun _ _ _ => 0) (· = false) := by
  have l : ∀ i, (framed (T.kit1 r) T.std1.w).leaf i := fun _ => rfl
  obtain ⟨-, ⟨x1, x2, x3⟩, -⟩ := k.rd.2
  obtain ⟨a, -, w, -⟩ := T.exQ.choose_spec
  obtain ⟨w1, w⟩ := Prod.mk.inj w
  have s := halves (halves (halves T.onto).2).2
  exact ⟨⟨T.p.hB, T.cs.1, T.cs.2, T.p.hL⟩, Bool.rec (.inr (.inl ⟨rfl, Press.built (C := T.car1) (T.press1 r fun _ => T.r0.hd) T.ord.choose_spec a
      ⟨w1.symm ▸ unif_of s.1, (Prod.mk.inj w).1.symm ▸ unif_of (halves s.2).1, (Prod.mk.inj w).2.symm ▸ unif_of (halves s.2).2⟩
      ⟨rfl, rfl, le_rfl⟩ fun _ _ _ _ => id⟩)) (.inl ⟨nofun, _, _, T.pay1 r k⟩),
    ⟨(framed_inj _ _).1, (framed_inj _ _).2, fun _ _ => id, fun _ _ _ => id⟩, by simp,
    ⟨k.wb.1, by norm_num, by norm_num, fun _ _ _ => le_rfl, fun _ _ _ => (if_pos nofun).symm, fun _ _ _ => (div_eq_zero_iff.2 (.inl (sub_eq_zero.2 (mul_zero _)))).symm, fun _ _ _ _ => False.elim,
      fun i _ _ n => absurd (l i) n, k.wb.2.2.2.2.2.2.1⟩, fun i _ n => absurd (l i) n, fun _ _ _ => ⟨by rw [if_neg nofun]; exact ⟨rfl, rfl, rfl, rfl⟩,
      T.zz_inj (by omega), T.zz_inj (by omega), T.zz_inj (by omega)⟩, fun i n => absurd (l i) n, rfl, le_rfl, one_pos⟩
variable (V : Side K) (ek : Wd 32 ≃ (Fin 32 → E)) (rd : Wd 48 ≃ (Fin 3 → K)) (dj : Disjoint T.Pk.A T.Fk.A) {π : B →ₗ[F2] K} (lo : Low T.sy π)
include dj lo
/-- **All premises of stage1_spec** (Built: built1): groups are typed, devices take requests, the seal closes lists of heads, groups and
pairs that pass; an idle program, answers of any length m. -/
theorem met_one (K0 : r.K = 0) {c : CRow} (row : c ∈ crows) (st : T.car.Hd → (T.sd V ek rd).par.Stmt) (fee : ∀ hd, (st hd).f.fee = 0) :
    ∃ (x : _) (X : Setup (T.press1 r x) (T.sd V ek rd) Unit rd) (Θ : Types K K' K ι (Fin 128) ℕ (List K) X.toReads) (d0 d j G : _)
      (s n : Option Bool × Bool → ℕ), (X.stm = st ∧ (∀ Ys, ∃ e, X.good Ys e) ∧ (∀ id b l, X.typed id b l ↔ ¬ id = false) ∧ Θ.Honest ∧
      (∀ τ, s τ ≤ 1704 ∧ n τ ≤ 2 ^ 17) ∧      ∀ x, Small s n x → (∀ a ∈ x, ∀ y ∈ a.2, leafKind true false a.1.1 y ∧ Fit (T.lays1 r) X.toReads y) →
        ∃ z, Θ.Met z ∧ ∀ a ∈ x, ∀ y ∈ a.2, ∃ i, Θ.At z y i) ∧
      ∀ m n, let Y := idle X.toReads X.apart d j (Θ.wide d0 G m); let Λ := Θ.closer d0 G m; let g := (Y.bare.whole.reading Λ.seals Λ.call).game
        Y.Fd ≤ 8 * n ∧ (Y.bare.stage1 Λ.seals Λ.call (k := false) (no_node ((T.built1 r k).sized k) K0) fun _ _ _ _ => rfl).flat.Hyp Y.Q n
          (c.W 60) (c.W 62) ∧ g.M.law.P g.ShortCol ≤ 0 := by
  obtain ⟨q, ok⟩ := ok_exists (T.sd V ek rd)
  have hF : ∀ z, (T.sd V ek rd).rd ((T.sd V ek rd).Fk z) = T.Fk.fn (ek z) := fun _ => rd.apply_symm_apply _
  let Z := reads4 T.sy (T.kit1 r) T.std1.w (T.sd V ek rd) (fun _ => rfl) st fee (fun _ c => c.elim 0 (·.1)) (T.σ.pc (C := T.car1)) true false (·.2.1)
    rfl (fun _ _ w e => (Side.arows _ ek ek (fun _ => rfl) hF _).2 ⟨w.2.1, w.2.2, e⟩) fun _ _ _ _ _ _ _ _ => rfl
  let d0 : Data (fm (T.kit1 r) T.std1.w) := (T.b1, T.b1, none, (([], 0, 0), [], []), 0, [])
  choose s n z t using fun τ : _ × Bool => Rig.leaves (C := T.car1) (T.G1 r) (T.A1 r) (T.lays1 r) rfl rfl Z lo ⟨rfl, fun _ => rfl⟩ rfl
    (fun _ _ => congrArg (parse T.σ.pcw)) d0 T.r1 τ.2 τ.1 T.fl
    ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.card_fin 40, Nat.card_fin 37⟩
  obtain ⟨Θ, h, g⟩ := typed_types s n t T.cs.1 T.p.hL (Nat.card_eq_fintype_card.symm.trans T.cι)
  have w : ∀ m, 0 < c.W m := fun m => div_pos (wf0 _) (Nat.cast_pos.2 (crows_hold.2 c row).1.1)
  exact ⟨fun _ => (T.r0.hd.1, (T.sd V ek rd).par.tid q.sd, 0, 0), ⟨Z, _, T.ord.choose_spec, dj, T.exQ.choose_spec.1, by decide, ek, ek, rfl,
      fun _ => rfl, hF, rfl, rfl, fun _ _ _ a b => (nomatch a.symm.trans b), fun _ => ((), q), fun _ => V.par.k0, fun _ _ => True, fun _ _ _ => ⟨ok, rfl⟩⟩,
    Θ, d0, (T.r1, d0.2.2), ⟨q, 0, 0, [], [], [], fun _ _ => V.par.k0, fun _ => V.par.k0, fun _ => rd.symm 0⟩,
    @Spec.std _ (inferInstanceAs (Fintype Bool)) (.plain _) Unit none, s, n, ⟨rfl, fun _ => ⟨(), trivial⟩, fun _ _ _ => (iff_of_eq (Bool.not_eq_false _)).symm, h, z, g⟩,
    fun _ n => ⟨Nat.zero_le _, idle1 Z (fun _ _ _ a b => (nomatch a.symm.trans b)) _ _ _ _ _ (fun _ => rfl) (fun _ _ _ _ => rfl) n (w _) (w _)⟩⟩
end Full
end NarrowNodeRig
end LoggedLedger
