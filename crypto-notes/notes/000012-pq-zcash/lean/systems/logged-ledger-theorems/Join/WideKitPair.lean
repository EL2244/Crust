import Join.WideKitTables
import Join.JointInhabited
/-! Built on the kit of four types. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace LoggedLedger.WideNodeRig
open LoggedLedger.NarrowNodeRig TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame ApprovalProof ApprovalProof.Plan WitnessLedger WitnessLedger.Real
section
variable {C : Car} {B K' : Type} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K'] [Algebra K' C.K]
  [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] {k1 k2 : ℕ}
def Coins4 (N : Eight C F2 B K' k1 k2) (law : ℕ → Law C.Chal) : Prop :=
  Unif (law 0) N.c1 ∧ Unif (law 1) N.c2 ∧ (∀ i, 2 ≤ i → i ≤ 5 → Unif (law i) N.cK) ∧ Unif (law 6) N.c7 ∧ Unif (law 7) N.c8
def Coins1 (N : One C B K' k1 k2) (law : ℕ → Law C.Chal) : Prop :=
  Unif (law 0) N.c1 ∧ Unif (law 1) N.d2 ∧ Unif (law 2) N.d3 ∧ Unif (law 3) N.cK ∧ Unif (law 4) N.d5 ∧ Unif (law 5) N.c8
end
namespace Full
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg]
  (T : Full B K' K1 K ι E Gc Gs Cs Sp Tg) (r : NRow) (Γ : Li → List (bytes T.car).Rec → T.N0.Gam)
  (sl : Ty → Li → Fin 8 → List (bytes T.car).Rec → ℕ → (Fin (63 + 1) → Fin (454 + 1) → K) → (bytes T.car).Body) (k : r.Holds)
theorem onto : Function.Surjective fun x : T.Cg => (x : T.Cg') := Function.surjective_id
theorem coins : Coins4 (T.n4 Γ) (T.law .four) ∧ Coins1 (T.n1 Γ) (T.law .one) := by
  have s := halves (halves T.onto).1
  have s1 := halves s.1; have s2 := halves s1.2; have s3 := halves s2.2
  have t1 := halves s.2; have t2 := halves t1.2; have t3 := halves t2.2
  refine ⟨⟨unif_of s1.1, unif_of s2.1, fun i a b => ?_, unif_of (halves s3.2).1, unif_of (halves s3.2).2⟩, unif_of t1.1, unif_of t2.1, unif_of t3.1,
    unif_of (halves t3.1).1, unif_of (halves t3.2).1, unif_of (halves t3.2).2⟩
  interval_cases i <;> exact unif_of s3.1
/-- The approval type is the device's, for any finite family of requests. -/
noncomputable def press {Rq : Type} [Fintype Rq] (x : Rq → T.car.Hd) (pc : Rq → Wd 112) :
    Press (C := T.car) T.σ T.Q (T.kit r Γ sl) T.std.w T.Pk T.Fk fun k z => (0, k, z) :=
  ⟨.app, rfl, fun _ => rfl, 0, fun _ => rfl, Rq, x, pc, 0, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rw [T.sz.1]; rfl⟩
theorem appr : ∃ X : Signer (bytes T.car) B, (framed (T.kit r Γ sl) T.std.w).Appr .app X := by
  obtain ⟨a, -, w, -⟩ := T.exQ.choose_spec
  obtain ⟨w1, w⟩ := Prod.mk.inj w
  have s := halves (halves (halves T.onto).2).2
  exact Press.built (T.press r Γ sl (Rq := Empty) nofun nofun) T.ord.choose_spec a ⟨w1.symm ▸ unif_of s.1, (Prod.mk.inj w).1.symm ▸ unif_of (halves s.2).1,
    (Prod.mk.inj w).2.symm ▸ unif_of (halves s.2).2⟩ ⟨rfl, rfl, le_rfl⟩ fun _ _ _ _ => id
include k
theorem pay : (framed (T.kit r Γ sl) T.std.w).Pay r .grp (T.tp r) KitInstances.ρ0 := by
  have s := halves (halves (halves T.onto).2).1
  have s2 := halves s.2
  have s3 := halves s2.2
  have ix := T.tip_ix (C := T.car) (·.2.1) (·.2.2.2) (·, 0) r.e
  refine ⟨rfl, ⟨.head _, k.wb.2.2.2.1, k.wb.2.1, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun e => one_ne_zero ((T.tip_τ (C := T.car) ..).symm.trans (LinearMap.congr_fun e 1)), ⟨by simp, by convert T.dL.near⟩,
    fun _ _ _ => ⟨(card_singleton _).trans_le (by decide), Nat.zero_le _⟩, ⟨unif_of s.1, unif_of s2.1,
      fun _ _ => ⟨unif_of s3.1, unif_of s3.1, unif_of s3.1⟩, unif_of (halves s3.2).1, unif_of (halves s3.2).2⟩,
    ⟨fun _ _ _ _ e => congrArg Subtype.val (T.pt.symm.injective (finProdFinEquiv.injective (Fin.ext e))), fun _ => Fin.is_lt _⟩,
    ⟨rfl, rfl, le_rfl, le_rfl⟩, fun _ _ _ h => h ()⟩
theorem pi : (framed (T.kit r Γ sl) T.std.w).Pi T.wt r.a (32 / 33) (2 ^ 14) := by
  have l : ∀ id, (framed (T.kit r Γ sl) T.std.w).leaf id ↔ _ := T.leaf r Γ sl
  refine ⟨k.wb.1, by norm_num, by norm_num, fun _ _ _ => Nat.cast_nonneg _, fun id hd c => ?_, fun _ _ _ => rfl, fun _ hd c L ⟨a, b, z⟩ =>
    ⟨Nat.cast_pos.mpr a, b, le_trans (le_of_eq ?_) (Kit.ceil_rule z a)⟩, fun id hd c n a => ?_, k.wb.2.2.2.2.2.2.1⟩
  · show T.ps r id hd c = _
    simp only [Kit.Low, l, ps]
    cases (hd.1 c).2.2 <;> simp [Li.ts, Li.deep, Ty.node]
  · rw [Nat.cast_list_sum, List.map_map]
    refine congrArg _ (List.map_congr_left fun x _ => ?_)
    simp only [l, Function.comp, sum, wt]
    cases x.id.node <;> simp
  · unfold wt; exact_mod_cast ((a (eq_true_of_ne_false ((l id).not.mp n))).2 c).1
/-- Built, with no census assumed; and contents in format that pass Check and phi solve the slots of either node. -/
theorem works (K0 : 454 + 1 ≤ r.K) (δ δ') {R0 : Kit (bytes T.car)} {Z : Sponge B K (Fin 4)} (Y : Bytes R0.sys Z) : let Γ := T.gam r δ δ'
    ∃ sl, let R := framed (T.kit r Γ sl) T.std.w
    R.Built K' K1 Y r T.wt (· = .app) ∧ (∀ (x : (bytes T.car).Rec) (b : (bytes T.car).Body), R.sys.Check x b ↔ (framed (T.R0 r) T.std.w).sys.Check x b) ∧ ∀ hd : T.car.Hd,
      (∀ l : Fin 4 → _, (∀ c, T.Good r (hd.1 (c.castAdd 4)).2.2 (l c)) →
        ∃ W, ∀ c, ((T.n4 Γ).N hd).Eqs W c ((T.n4 Γ).Γ hd (c.castAdd 4) (l c)) 0) ∧
      ∀ l, T.Good r (hd.1 0).2.2 l → ∃ W, ((T.n1 Γ).N hd).Eqs W (0 : Fin 1) ((T.n1 Γ).Γ hd 0 l) 0 := by
  intro Γ
  obtain ⟨sl, a4, a1, c4, c1⟩ := T.slots r δ δ'
  have l : ∀ id, (framed (T.kit r Γ sl) T.std.w).leaf id ↔ _ := T.leaf r Γ sl
  refine ⟨sl, ⟨⟨T.p.hB, T.cs.1, T.cs.2, T.p.hL⟩, ?_, ⟨(framed_inj _ _).1, (framed_inj _ _).2, fun _ _ => id, fun _ _ _ => id⟩, by simp,
    T.pi r Γ sl k, fun id hd n a => ?_, fun _ hd c => ?_, fun _ _ => K0, rfl, le_rfl, one_pos⟩,
    fun _ _ => ⟨T.same r _ _, T.same r _ _⟩, fun hd => ⟨fun l g => (c4 _ l g).imp fun _ => And.right, fun l g => (c1 _ l g).imp fun _ => And.right⟩⟩
  · rintro (_ | _ | _ | _)
    · exact .inr (.inr (.inl ⟨T.n4 Γ, ⟨rfl, fun _ _ => rfl, fun _ => Fin.is_lt _, ⟨rfl, rfl, le_rfl, le_rfl⟩, fun hd c _ => .inl (a4 hd c)⟩, rfl,
        ⟨T.packok, ⟨rfl, rfl, rfl, rfl⟩, ⟨le_rfl, (by decide : 243 + 1 ≤ 245), le_rfl, le_rfl, by simp, by simp, by simp, T.th⟩, le_rfl⟩,
        T.z.injective, T.pk0, (T.coins Γ).1⟩))
    · exact .inr (.inr (.inr ⟨T.n1 Γ, ⟨rfl, fun _ _ => rfl, fun _ => Fin.is_lt _, ⟨rfl, rfl, le_rfl, le_rfl⟩, fun hd c _ => .inl (a1 hd c)⟩, rfl,
        ⟨T.pack1ok, ⟨rfl, rfl, rfl, rfl⟩, ⟨le_rfl, (by decide : 243 + 1 ≤ 245), le_rfl, le_rfl, by simp, by simp, by simp, T.th⟩, le_rfl⟩, (T.coins Γ).2⟩))
    · exact .inl ⟨nofun, _, _, T.pay r Γ sl k⟩
    · exact .inr (.inl ⟨rfl, T.appr r Γ sl⟩)
  · have n := eq_true_of_ne_false ((l id).not.mp n)
    obtain ⟨a, b⟩ := a n
    rw [sum, n] at a
    refine ⟨by unfold wt; exact_mod_cast a, fun c _ => ?_⟩
    have := (b c).2
    simp only [l, wt]
    revert this
    cases (hd.1 c).2.2 <;> simp +contextual [Li.ts, Li.ok, Ty.node]
  · have o : (cond (hd.1 c).2.2.low r.dL r.dN).OK := by cases (hd.1 c).2.2.low; exacts [k.rd.2, k.rd.1]
    obtain ⟨-, ⟨x1, x2, x3⟩, -⟩ := o
    refine ⟨?_, T.zz_inj (by omega), T.zz_inj (by omega), T.zz_inj (by omega)⟩
    refine (congrArg (Rd.Fits · _ _ hd c) (?_ : _ = cond (hd.1 c).2.2.low r.dL r.dN)).mpr ⟨rfl, rfl, rfl, rfl⟩
    simp only [l]; cases (hd.1 c).2.2 <;> simp [Li.ts, Li.low, Ty.node]
end Full
/-- Such a rig exists, for any change of basis A. -/
theorem full_exists (A) : ∃ (B K' K1 K E : Type) (_ : Field B) (_ : Field K') (_ : Field K) (_ : Algebra F2 B) (_ : Algebra F2 K) (_ : Algebra B K)
    (_ : Algebra B K') (_ : Algebra K' K) (_ : IsScalarTower B K' K) (_ : IsScalarTower F2 B K) (_ : Fintype B) (_ : Fintype K') (_ : Fintype K)
    (_ : Field K1) (_ : Algebra B K1) (_ : Algebra K1 K) (_ : IsScalarTower B K1 K) (_ : Fintype K1) (_ : Field E) (_ : Algebra E B)
    (_ : Algebra E K) (_ : IsScalarTower E B K) (_ : CharP B 2) (_ : Fintype E)
    (T : Full B K' K1 K FlatLedger.Gate.KI E (Fin 2112) Empty (Fin 1088) Empty (Fin 3 → ZMod 2)) (ρ sg : _), T.P = keccak ρ sg ∧ T.A = A := by
  obtain ⟨E, B, K, _, _, _, _, _, _, _, _, _, _, _, _, _, _, p, Z, P, F, sz, o, -⟩ := joint_inhabited std_rows.2
  have f : ∀ n [NeZero n], n ∣ 8 → Nonempty (FiniteField.Extension B 2 n →ₐ[B] K) := fun n _ d => FiniteField.nonempty_algHom_of_finrank_dvd (by
    rwa [FiniteField.finrank_extension, finrank_eq_card_basis p.κ, Fintype.card_fin])
  obtain ⟨f2⟩ := f 2 (by decide)
  obtain ⟨f4⟩ := f 4 (by decide)
  let a2 := f2.toRingHom.toAlgebra
  let a4 := f4.toRingHom.toAlgebra
  have t2 : IsScalarTower B (FiniteField.Extension B 2 2) K := .of_algebraMap_eq fun x => (f2.commutes x).symm
  have t4 : IsScalarTower B (FiniteField.Extension B 2 4) K := .of_algebraMap_eq fun x => (f4.commutes x).symm
  have i2 := Fintype.ofFinite (FiniteField.Extension B 2 2)
  have i4 := Fintype.ofFinite (FiniteField.Extension B 2 4)
  have c : ∀ n [NeZero n] [Fintype (FiniteField.Extension B 2 n)], Fintype.card (FiniteField.Extension B 2 n) = 2 ^ (16 * n) := fun n _ _ => by
    rw [← Nat.card_eq_fintype_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card, p.hB, pow_mul]
  obtain ⟨T⟩ := tow (finBasisOfFinrankEq F2 B (rank_16 p.hB)) (finBasisOfFinrankEq B _ (FiniteField.finrank_extension B 2 2)) p.κ
  obtain ⟨X, ρ, sg, h1, h2, h3, h4, h5⟩ := rig T (c 4) A
  obtain ⟨l2, -, -, s2⟩ := ClaimLayer.layout_exists (k₀ := 1640) (μ := 2) X.β (Polynomial.X ^ 2 + .X) (by monicity!) (by compute_degree!) (by norm_num)
  obtain ⟨l1, -, -, s1⟩ := ClaimLayer.layout_exists (k₀ := 1640) X.β .X monic_X natDegree_X le_rfl
  exact ⟨B, _, _, K, E, _, _, _, _, _, _, _, a2, t2, ‹_›, ‹_›, i2, ‹_›, _, _, a4, t4, i4, _, _, _, ‹_›, ‹_›, ‹_›,
    ⟨{X with lo := l2, lo1 := l1}, finBasisOfFinrankEq B _ (FiniteField.finrank_extension B 2 4), ⟨s2, s1⟩, h5, h3, h4, ⟨c 2, c 4⟩, .swap (by decide) (by norm_num), p,
      ⟨Nat.pow_right_injective le_rfl p.sz.1.symm, (Prod.mk.inj (Prod.mk.inj sz).2).2⟩, Z, ⟨_, o⟩, P, F, 0⟩, ρ, sg, h1, h2⟩
end LoggedLedger.WideNodeRig
