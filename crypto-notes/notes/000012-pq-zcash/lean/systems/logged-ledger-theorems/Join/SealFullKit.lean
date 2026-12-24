import Join.IdleParties
import Join.SealLeaf
import Join.FourTypeBuilt
/-! The premises of sealed_spec and raid_bytes, met on the kit of four types with devices and a seal for all kinds of item. -/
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
/-- The framed kit is built for every Y in Bytes, with slices that are void on lists of other types. -/
theorem trim (k : r.Holds) (K0 : r.K ≠ 0) (δ δ') : ∃ sl, (∀ id li c l j Ω, l.map (·.id) ≠ Li.ts li → sl id li c l j Ω = T.b0) ∧
    ∀ {R0 : Kit (bytes T.car)} {Z : Sponge B K (Fin 4)} (Y : Bytes R0.sys Z),
    (framed (T.kit r (T.gam r δ δ') sl) T.std.w).Built K' K1 Y r T.wt (· = .app) := by
  obtain ⟨s0, b4, b1, -⟩ := T.slots r δ δ'
  generalize T.gam r δ δ' = Γ at *
  obtain ⟨sl, e, v⟩ : ∃ sl, (∀ id li c l j Ω, l.map (·.id) ≠ Li.ts li → sl id li c l j Ω = T.b0) ∧ ∀ id hd c l y Ω, l.map (·.id) = (hd.1 c).2.2.ts →
      (framed (T.kit r Γ s0) T.std.w).sys.Valid id hd c l y Ω → (framed (T.kit r Γ sl) T.std.w).sys.Valid id hd c l y Ω :=
    ⟨fun id li c l => if l.map (·.id) = li.ts then s0 id li c l else fun _ _ => T.b0, fun _ _ _ _ _ _ n => by dsimp only; rw [if_neg n],
      fun _ _ _ _ _ _ e x => ⟨fun j u m => by dsimp only; rw [if_pos e]; exact T.same r _ _ (x.1 j u m), by dsimp only; rw [if_pos e]; exact x.2⟩⟩
  have a4 := fun hd c l W y e q => v _ _ _ _ _ _ e (b4 hd c l W y e q)
  have a1 := fun hd c l W y e q => v _ _ _ _ _ _ e (b1 hd c l W y e q)
  refine ⟨sl, e, fun Y => ?_⟩
  have l : ∀ id, (framed (T.kit r Γ sl) T.std.w).leaf id ↔ _ := T.leaf r Γ sl
  have s := halves (halves T.onto).1
  refine ⟨⟨T.p.hB, T.cs.1, T.cs.2, T.p.hL⟩, ?_, ⟨(framed_inj _ _).1, (framed_inj _ _).2, fun _ _ => id, fun _ _ _ => id⟩, by simp,
    T.pi r Γ sl k, fun id hd n a => ?_, fun _ hd c => ?_, fun _ _ => k.K.resolve_left K0, rfl, le_rfl, one_pos⟩
  · rintro (_ | _ | _ | _)
    · have s1 := halves s.1; have s2 := halves s1.2; have s3 := halves s2.2
      refine .inr (.inr (.inl ⟨T.n4 Γ, ⟨rfl, fun _ _ => rfl, fun _ => Fin.is_lt _, ⟨rfl, rfl, le_rfl, le_rfl⟩, fun hd c _ => .inl (a4 hd c)⟩, rfl,
        ⟨T.packok, ⟨rfl, rfl, rfl, rfl⟩, ⟨le_rfl, (by decide : 243 + 1 ≤ 245), le_rfl, le_rfl, by simp, by simp, by simp, T.th⟩, le_rfl⟩,
        T.z.injective, T.pk0, unif_of s1.1, unif_of s2.1, fun i a b => ?_, unif_of (halves s3.2).1, unif_of (halves s3.2).2⟩))
      interval_cases i <;> exact unif_of s3.1
    · have s1 := halves s.2; have s2 := halves s1.2; have s3 := halves s2.2
      exact .inr (.inr (.inr ⟨T.n1 Γ, ⟨rfl, fun _ _ => rfl, fun _ => Fin.is_lt _, ⟨rfl, rfl, le_rfl, le_rfl⟩, fun hd c _ => .inl (a1 hd c)⟩, rfl,
        ⟨T.pack1ok, ⟨rfl, rfl, rfl, rfl⟩, ⟨le_rfl, (by decide : 243 + 1 ≤ 245), le_rfl, le_rfl, by simp, by simp, by simp, T.th⟩, le_rfl⟩,
        unif_of s1.1, unif_of s2.1, unif_of s3.1, unif_of (halves s3.1).1, unif_of (halves s3.2).1, unif_of (halves s3.2).2⟩))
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
section
variable (Γ : Li → List (bytes T.car).Rec → T.N0.Gam)
  (sl : Ty → Li → Fin 8 → List (bytes T.car).Rec → ℕ → (Fin (63 + 1) → Fin (402 + 1) → K) → (bytes T.car).Body)
noncomputable def ap : T.App (C := T.car) T.std (R := T.kit r Γ sl) rfl T.W .app :=
  Rig.app (T.isA r _ _) T.sz T.s0 T.exQ.choose_spec.2.1 T.exQ.choose_spec.2.2.2 (T.Ap r).prod
noncomputable def lays : ∀ id, Lay (bytesB T.sy T.P.p T.std (T.kit r Γ sl) rfl) id
  | .four => (T.is4 r _ _).nf.lay rfl | .one => (T.is1 r _ _).nf.lay rfl | .grp => (Rig.grp (T.isG r _ _)).lay rfl | .app => (T.ap r _ _).lay rfl
/-- Tops of either shape; heads, groups, pairs. -/
def kind : Bool ⊕ Option Bool → Shown (framed (T.kit r Γ sl) T.std.w).sys → Prop :=
  Sum.elim (fun b y => ∃ o, y = .inr (.inr o) ∧ o.rc.id = bif b then .four else .one) (leafKind .grp .app)
variable {Γ sl} {V : Side K} {rd} {U : Press (C := T.car) T.σ T.Q (T.kit r Γ sl) T.std.w T.Pk T.Fk fun k z => (0, k, z)} (X : Setup U V Unit rd)
/-- Built; devices take requests; groups are typed; the seal has all kinds, thin and batched, and closes lists of items that pass. -/
def Met (Θ : Types K K' K ι (Fin 128) ℕ (List K) X.toReads) : Prop :=
  (framed (T.kit r Γ sl) T.std.w).Built K' K1 (T.Y0 r) r T.wt (· = .app) ∧ (∀ Ys, ∃ e, X.good Ys e) ∧ (∀ b l, X.typed .grp b l) ∧ Θ.Honest ∧
  ∃ s n : (Bool ⊕ Option Bool) × Bool → ℕ, (∀ τ, s τ ≤ 1984 ∧ n τ ≤ 2 ^ 19) ∧ ∀ x, Small s n x →
    (∀ a ∈ x, ∀ y ∈ a.2, T.kind r Γ sl a.1.1 y ∧ Fit (T.lays r Γ sl) X.toReads y) → ∃ z, Θ.Met z ∧ ∀ a ∈ x, ∀ y ∈ a.2, ∃ i, Θ.At z y i
end
variable (V : Side K) (ek : Wd 32 ≃ (Fin 32 → E)) (rd : Wd 48 ≃ (Fin 3 → K))
noncomputable abbrev sd := side T.Pk T.Fk {V with fill := T.std.fill, hm := T.hm} (hB T.sy T.P.p) ek rd
variable (dj : Disjoint T.Pk.A T.Fk.A) {π : B →ₗ[F2] K} (lo : Low T.sy π)
include dj lo
theorem met1 (k : r.Holds) (K0 : r.K ≠ 0) (δ δ') : ∃ sl, ∀ st : T.car.Hd → (T.sd V ek rd).par.Stmt, (∀ hd, (st hd).f.fee = 0) →
    ∃ U, ∃ (X : Setup U (T.sd V ek rd) Unit rd) (Θ : _), (X.stm = st ∧ T.Met r (Γ := T.gam r δ δ') (sl := sl) X Θ) ∧
      X.port = port4 T.sy ∧ X.no = fun _ (c : Option (Fin 8)) => c.elim 0 (·.1) := by
  obtain ⟨sl, e, b⟩ := T.trim r k K0 δ δ'
  generalize T.gam r δ δ' = Γ at *
  refine ⟨sl, fun st fee => ?_⟩
  obtain ⟨q, ok⟩ := ok_exists (T.sd V ek rd)
  have hF : ∀ z, (T.sd V ek rd).rd ((T.sd V ek rd).Fk z) = T.Fk.fn (ek z) := fun _ => rd.apply_symm_apply _
  let Z := reads4 T.sy (T.kit r Γ sl) T.std.w (T.sd V ek rd) (fun _ => rfl) st fee (fun _ c => c.elim 0 (·.1)) (T.σ.pc (C := T.car)) .grp .app (·.2.1)
    rfl (fun _ _ w e => (Side.arows _ ek ek (fun _ => rfl) hF _).2 ⟨w.2.1, w.2.2, e⟩) fun id hd c x y _ Ω => by
      dsimp only
      generalize (hd.1 c).2.2 = li
      intro f
      by_cases m : [x, y].map (·.id) = li.ts
      · cases li <;> first | exact congrArg (parse T.σ.pcw) f | cases congrArg List.length m
      · rw [e _ _ _ _ _ _ m, e _ _ _ _ _ _ m]
  let d0 : Data (fm (T.kit r Γ sl) T.std.w) := (T.b0, T.b0, none, (([], 0, 0), [], []), 0, [])
  have t : ∀ τ : _ × Bool, ∃ s n, (s ≤ 1984 ∧ n ≤ 2 ^ 19) ∧ Typed K T.P.kp Z τ.2 (T.kind r Γ sl τ.1) (Fit (T.lays r Γ sl) Z) s n := by
    have c : Nat.card (Cell 31) ≤ 1984 ∧ Nat.card (Cell 31) * 141 + Nat.card Sc ≤ 2 ^ 19 := by simp
    rintro ⟨(_ | _) | τ, m⟩
    · obtain ⟨_, s, u, x⟩ := (T.is1 r Γ sl).tabled T.r0 0 0 0 T.b0
      refine ⟨_, _, c, (tops_typed rfl T.P.kp_eq Z d0 m (M := T.NN T.p1) T.N0ok.deg _ s.has x (fun _ _ => trivial)
        T.κ.linearIndependent).mono ?_⟩
      rintro _ ⟨⟨⟨_, _, _, _⟩, _⟩, rfl, ⟨⟩⟩ ⟨b, n, c, f⟩ _ ⟨⟩
      rw [u]; exact ⟨b, f.imp fun _ => .imp fun _ s => ⟨n, s, c⟩⟩
    · obtain ⟨_, s, u, x⟩ := (T.is4 r Γ sl).tabled T.r0 0 0 0 T.b0
      refine ⟨_, _, c, (tops_typed rfl T.P.kp_eq Z d0 m (M := T.NN T.p1) T.N0ok.deg _ s.has x (fun _ _ => trivial)
        T.κ.linearIndependent).mono ?_⟩
      rintro _ ⟨⟨⟨_, _, _, _⟩, _⟩, rfl, ⟨⟩⟩ ⟨b, n, c, f⟩ _ ⟨⟩
      rw [u]; exact ⟨b, f.imp fun _ => .imp fun _ s => ⟨n, s, c⟩⟩
    · exact (Rig.leaves (C := T.car) (Rig.grp (T.isG r Γ sl)) (T.ap r Γ sl) _ rfl rfl Z lo ⟨rfl, fun _ => rfl⟩ rfl
        (fun _ _ => congrArg (parse T.σ.pcw)) d0 T.r0 m τ T.fl
        ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.card_fin 40, Nat.card_fin 37⟩).imp fun _ => .imp fun _ => .imp_left (by omega)
  choose s n c t using t
  obtain ⟨Θ, h, g⟩ := typed_types s n t T.cs.1 T.p.hL (Nat.card_eq_fintype_card.symm.trans T.cι)
  exact ⟨T.press r Γ sl (fun _ : Unit => (T.r0.hd.1, (T.sd V ek rd).par.tid q.sd, 0, 0)) fun _ => ⟨zero 112, zero_len _⟩,
    ⟨Z, _, T.ord.choose_spec, dj, T.exQ.choose_spec.1, by decide, ek, ek, rfl, fun _ => rfl, hF, rfl, rfl, fun _ _ _ a b => (nomatch a.symm.trans b),
      fun _ => ((), q), fun _ => V.par.k0, fun _ _ => True, fun _ _ _ => ⟨ok, rfl⟩⟩, Θ,
    ⟨rfl, b _, fun _ => ⟨(), trivial⟩, fun _ _ => rfl, h, s, n, c, g⟩, rfl, rfl⟩
variable (δ : Li → List (bytes T.car).Rec → Sc → (Cell 31 × Fin 68 → B) →ₗ[B] K)
  (δ' : Li → List (bytes T.car).Rec → Fin 2 → (Cell 31 × Fin 68 → B) →ₗ[F2] K)
omit dj lo in
/-- k is the kit of four types with its tables, and meets Met. -/
def Is (st : T.car.Hd → (T.sd V ek rd).par.Stmt)
    (k : Shop (C := T.car) K' ι T.σ T.Pk T.Fk (fun k z => (0, k, z)) (T.sd V ek rd) rd (blocks T.P.p)) : Prop :=
  ∃ sl U X Θ, k = ⟨T.kit r (T.gam r δ δ') sl, _, T.std, T.Y0 r, T.Q, U, X, Θ⟩ ∧ X.stm = st ∧ T.Met r X Θ
/-- **All premises of sealed_spec and raid_bytes**, at every row with nodes and every hm. -/
theorem met (row : r ∈ srows) (K0 : r.K ≠ 0) (st : ∀ a, T.car.Hd → (Side.par {T.sd V ek rd with hm := a}).Stmt)
    (fee : ∀ a hd, (st a hd).f.fee = 0) : ∃ k : ∀ a, Shop (C := T.car) K' ι T.σ T.Pk T.Fk (fun k z => (0, k, z)) {T.sd V ek rd with hm := a} rd (blocks T.P.p),
    (∀ a, Is {T with hm := a} r V ek rd δ δ' (st a) (k a) ∧ (k a).Ok K1 r T.wt (· = .app)) ∧ Shop.Rests (Law.uniform _) r k := by
  have : ∀ (T : Full B K' K1 K ι E Gc Gs Cs Sp Tg) δ δ' (st : _ → (T.sd V ek rd).par.Stmt), Disjoint T.Pk.A T.Fk.A → Low T.sy π → (∀ hd, (st hd).f.fee = 0) →
      ∃ k, T.Is r V ek rd δ δ' st k ∧ k.Ok K1 r T.wt (· = .app) := fun T δ δ' st dj lo fee =>
    let ⟨_, _, _, h, _⟩ := (T.met1 r V ek rd dj lo (srows_sealed r row).holds K0 δ δ').choose_spec st fee
    ⟨_, ⟨_, _, _, _, rfl, h⟩, h.2.1, fun id => (T.leaf r _ _ id).symm⟩
  choose k h using fun a => this {T with hm := a} δ δ' (st a) dj lo (fee a)
  refine ⟨k, (fun x => ⟨x, Shop.rests K1 _ r row _ (fun a => (x a).2) T.r0 T.b0⟩) ?_⟩
  exact h
end Full
/-- full_exists, with disjoint blocks and symbols read in a bit basis. -/
theorem full_low (A) : ∃ (B K' K1 K E : Type) (_ : Field B) (_ : Field K') (_ : Field K) (_ : Algebra F2 B) (_ : Algebra F2 K) (_ : Algebra B K)
    (_ : Algebra B K') (_ : Algebra K' K) (_ : IsScalarTower B K' K) (_ : IsScalarTower F2 B K) (_ : Fintype B) (_ : Fintype K') (_ : Fintype K)
    (_ : Field K1) (_ : Algebra B K1) (_ : Algebra K1 K) (_ : IsScalarTower B K1 K) (_ : Fintype K1) (_ : Field E) (_ : Algebra E B)
    (_ : Algebra E K) (_ : IsScalarTower E B K) (_ : CharP B 2) (_ : Fintype E)
    (T : Full B K' K1 K FlatLedger.Gate.KI E (Fin 2112) Empty (Fin 1088) Empty (Fin 3 → ZMod 2)) (ρ sg : _) (π : B →ₗ[F2] K),
    T.P = keccak ρ sg ∧ T.A = A ∧ Disjoint T.Pk.A T.Fk.A ∧ Low T.sy π := by
  obtain ⟨E, B, K, _, _, _, _, _, _, _, _, _, _, _, _, _, _, p, Z, P, F, sz, o, -, dj, -⟩ := joint_inhabited std_rows.2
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
  obtain ⟨l1, -, -, s1⟩ := ClaimLayer.layout_exists (k₀ := 1640) X.β .X Polynomial.monic_X Polynomial.natDegree_X le_rfl
  obtain ⟨sy, π, lo, s0⟩ := low_exists (K := K) X.β
  exact ⟨B, _, _, K, E, _, _, _, _, _, _, _, a2, t2, ‹_›, ‹_›, i2, ‹_›, _, _, a4, t4, i4, _, _, _, ‹_›, ‹_›, ‹_›,
    ⟨{X with sy := sy, lo := l2, lo1 := l1}, finBasisOfFinrankEq B _ (FiniteField.finrank_extension B 2 4), ⟨s2, s1⟩, h5, s0, h4, ⟨c 2, c 4⟩, .swap (by decide) (by norm_num), p,
      ⟨Nat.pow_right_injective le_rfl p.sz.1.symm, (Prod.mk.inj (Prod.mk.inj sz).2).2⟩, Z, ⟨_, o⟩, P, F, 0⟩, ρ, sg, π, h1, h2, dj, lo⟩
end NarrowNodeRig
end LoggedLedger
