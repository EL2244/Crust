import Join.SealNest
import Join.NamedSlices
import Join.WeightsToBounds
import Join.CompiledCompleteness
import BranchLedger.RulesOnBytes
/-! The premises of the bounds across branches hold together, on the kit of four types, with a seal that accepts a merge proof. -/
open Finset Module Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxRecDepth 4000
namespace LoggedLedger.BranchTops
section
open scoped NNReal
open TapeTheorems TapeTheorems.CompiledLine BranchLedgers Seal BlockRowFolds PolyMultLevels
variable {B K K' Yy J Bk : Type} [Field K] [Fintype K] [Algebra F2 K] [Field B] [Fintype B] [Algebra B K] [Field K'] [Fintype K']
  [Algebra F2 K'] [CharP K' 2] [Fintype Yy] [DecidableEq Yy] [Fintype J] {S : Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash}
  {Z : Reads (F.heads is) P}
namespace Types
variable (Θ : Types K B K' Yy J ℕ (List Bk) Z) (d0 : Data F)
/-- A list whose rows are met closes. -/
theorem closes (x : Θ.Sh) (hon : Θ.Honest) (met : Θ.Met x) : Closes ⊤ (fun o _ => o.1 = x ∧ o.2.1) ((Θ.lists d0).on 0 x) [] false := by
  choose v hv using met
  let l := GroupPlan.lg (Θ.ent x).1.J
  let s : (Σ a, Fin (GroupPlan.cnt _ a) × Fin (GroupPlan.ty Θ.pr x.1.1 a).C) → Cube l := fun z => GroupPlan.site l (Θ.ord _) z.1 z.2.1 z.2.2
  have r := fun z : Σ a, Fin (GroupPlan.cnt _ a) × Fin (GroupPlan.ty Θ.pr x.1.1 a).C => And.intro z.2.1.2 (z.2.2.2.trans_le (Prg.le _))
  have lt := fun z => (GroupPlan.no_lt (Θ.ord _) (r z).1 (r z).2 fun _ _ => mem_univ _).trans_le (first_entry x.1.2.2).choose_spec.2.2
  have e : ∀ z, Nat.ofBits (s z) = GroupPlan.no (Θ.ord _) z.1 z.2.1 z.2.2 := fun z =>
    (Nat.ofBits_testBit _ _).trans (Nat.mod_eq_of_lt ((lt z).trans_le (Nat.le_pow_clog one_lt_two _)))
  have inj : Function.Injective s := fun z z' h => by
    obtain ⟨a, b, c⟩ := GroupPlan.no_inj _ (r z).1 (r z).2 (r z').1 (r z').2 ((e z).symm.trans ((congrArg _ h).trans (e z')))
    obtain ⟨_, _, _⟩ := z; obtain ⟨_, _, _⟩ := z'
    cases a; cases Fin.ext b; cases Fin.ext c; rfl
  obtain ⟨φ, a, b⟩ := table_onto Θ.e (Y := Θ.Y (Θ.ent x)) (loc := (Θ.lists d0).loc x) (fun _ _ _ => Ent.loc_inj (ents_hold _ (Θ.ent x).2).shape _ _ _ _)
    (Function.extend s (fun z => (Θ.p.In 3).symm (v z.1 z.2.1 z.2.1.2 z.2.2)) 0) fun y n => by
      rw [Function.extend_apply' _ _ _ fun ⟨z, q⟩ => absurd (lt z) (not_lt.2 (((Ent.loc_none (ents_hold _ (Θ.ent x).2).shape _ _ _ _ y).1 n).trans_eq
        ((congrArg _ q.symm).trans (e z))))]; rfl
  have c := ((Θ.lists d0).T x).front_complete (X := Θ.Y (Θ.ent x)) Θ.e ((Θ.lists d0).loc x) (dim7 Θ.cards.2) Θ.dual (φ := φ) (by
    rw [b]
    refine (GroupPlan.plan_rows x.1.2 _ _ _ _ _ _).2 fun a i h => (congrArg _ (funext fun m => ?_)).trans (hv a i h)
    exact congrArg (fun t => up K (Θ.p.io t)) ((congrArg _ (inj.extend_apply _ _ ⟨a, ⟨i, h⟩, m⟩)).trans (Equiv.apply_symm_apply _ _)))
  exact Closes.bind (fun _ _ y => by exact ⟨rfl, rfl, y⟩) _ (hon _ [] _ φ (fun y n => a y fun _ _ q => n (Ent.loc_range (ents_hold _ (Θ.ent x).2).shape _ _ _ _ q))
    fun U => closes_lift (live_front (Y := Θ.Y (Θ.ent x)) _ _ _ _) (c.mono fun _ y => ⟨rfl, y⟩))
variable (G : Spec S)
/-- From some length of answers on, it closes every list whose rows are met. -/
theorem closer_closes (x) (hon : Θ.Honest) (met : Θ.Met x) : ∀ᶠ n : ℕ in .atTop, let c := Θ.closer d0 G n; ∀ H : c.seals.V.W → _,
    (∀ st d E, 0 < (Θ.wide d0 G n).μ.P E → ∃ i, E (H (.round 0 0 st d i))) → c.Takes x H := by
  obtain ⟨m, h⟩ := (Θ.closes d0 x hon met).fin.exists
  exact (Filter.eventually_ge_atTop _).mono fun n le => have : Inhabited (Θ.closer d0 G n).Wd := ⟨none⟩; (Θ.closer d0 G n).complete x rfl h
    ((Θ.fmts d0 G n x).choose_spec.2 m ((Nat.lt_succ_of_le le).trans_eq (Fintype.card_fin _).symm))
end Types
end
section
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car ApprovalProof ApprovalProof.Plan LoggedLedger.Frame
  BranchLedgers BranchLedgers.Real NarrowNodeRig
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] [CharP K 2]
  (T : Full B K' K1 K ι E Gc Gs Cs Sp Tg)
/-- The rig of T, with points for nodes of both sizes. -/
noncomputable abbrev wideRig : WideNodeRig.Rig B K' K ι := {T.toRig with x2 := T.pts _}
/-- For the constants of T: a kit with tabled nodes and parsed slices, a device that takes a request, and a seal that accepts a one-slot merge proof as a top. -/
theorem kit_met {r : NRow} (row : r ∈ srows) (K0 : 402 + 1 ≤ r.K) (V : Side K) (ek : Wd 32 ≃ (Fin 32 → E)) (rd : Wd 48 ≃ (Fin 3 → K))
    (dj : Disjoint T.Pk.A T.Fk.A) {D : Std T.car} (hD : D = T.std) : ∃ (S R0 : Kit (bytes T.car)) (hR : R0.h = hB T.sy T.P.p) (kind slice : _)
      (Q : T.p.Reading 4096 7 T.car.Hd (bytes T.car).Port Unit Unit T.car.Chal)
      (U : Press (C := T.car) T.σ Q (WideNodeRig.Rig.sizes S (fun _ => 402) kind (fun _ => id) slice) D.w T.Pk T.Fk fun k z => (0, k, z))
      (X : Setup (fun _ : Unit => U) (side T.Pk T.Fk {V with hm := T.hm} (hB T.sy T.P.p) ek rd) Unit rd) (G : _)
      (Θ : Closer K' K K ι (Fin 128) X.toReads G K),
    let S' := framed (WideNodeRig.Rig.sizes S (fun _ => 402) kind (fun _ => id) S.slice) D.w;
    WideNodeRig.Rig.Both (C := T.car) K1 (wideRig T) T.x2 D hR T.r0 T.p S' (fun _ => 402) kind (fun _ => id) r T.wt (· = .app) ∧
    (∀ id, D.node id = false ↔ (kind id).isLeft) ∧
    WideNodeRig.Rig.Parsed (C := T.car) K1 (wideRig T) T.x2 D hR T.r0 T.p S' (fun _ => 402) kind (fun _ => id) slice ∧
    (∀ Ys, ∃ e, X.good Ys e) ∧ (∀ b l, X.typed .grp b l) ∧ ∃ ts o, o.rc.id = .one ∧ Θ.seals.V9 ts (.inr (.inr o)) := by
  subst hD
  let Γ := T.gam r 0 0
  let S := T.kit r Γ fun _ _ _ _ _ _ => T.b0
  let V1 : WitnessLedger.Real.Side K :=
    ⟨⟨zero 31, zero_len _⟩, 2, 0, fun _ => WitnessLedger.Real.z64, 0, fun _ => rd.symm 0, 0, 0, fun _ => [], by simp, fun _ _ => none, fun _ _ _ _ _ => true⟩
  obtain ⟨dr, nd, -⟩ := T.named_met r row K0 V1 ek rd 0 0 fun _ _ _ _ _ _ => T.b0
  have bo := WideNodeRig.Rig.both_low (C := T.car) (T := wideRig T) (x := T.x2) dr
  obtain ⟨slice, sl⟩ := bo.parsed
  let R := WideNodeRig.Rig.sizes (C := T.car) S (fun _ => 402) S.kind S.emb slice
  have i1 : T.IsOne (C := T.car) T.κ1 (·.1.2) id 0 T.std R .one := {T.is1 r Γ fun _ _ _ _ _ _ => T.b0 with}
  obtain ⟨-, x, -, -, -, -, c4, -⟩ := T.nested r 0 0 (fun _ _ _ _ _ _ => T.b0) T.r0.hd fun _ _ _ => default
  obtain ⟨-, -, -, -, c1⟩ := T.slots r 0 0
  obtain ⟨Wy, zy, ey⟩ := c1 _ _ c4
  obtain ⟨⟨_, yh, ys, yn⟩, d, ⟨⟩, -, -, -, -, fy⟩ := i1.proves T.sp.2 (fun _ _ => id) id (fun _ => rfl) T.r0.hd _ Wy zy ey fun _ _ _ => default
  let Z1 := reads4 T.sy R T.std.w (T.sd V1 ek rd) (fun _ => rfl)
    (fun _ => ⟨⟨⟨0, 0, 0, 0, (0, []), [], [], []⟩, 0, 0, ⟨zero 62, zero_len _⟩, 0, 0, []⟩, WitnessLedger.Real.z64, []⟩) (fun _ => rfl) (fun _ c => c.elim 0 (·.1))
    (T.σ.pc (C := T.car)) .grp .app (·.2.1) rfl
    (fun _ _ w e => (WitnessLedger.Real.Side.arows _ ek ek (fun _ => rfl) (fun _ => rd.apply_symm_apply _) _).2 ⟨w.2.1, w.2.2, e⟩)
    fun _ _ _ _ _ _ _ f => congrArg (parse T.σ.pcw) (f one_lt_two)
  let W := side T.Pk T.Fk {V with hm := T.hm} (hB T.sy T.P.p) ek rd
  have hF : ∀ z, W.rd (W.Fk z) = T.Fk.fn (ek z) := fun _ => rd.apply_symm_apply _
  obtain ⟨q, ok⟩ := ok_exists W
  let k0 := V.par.k0
  let Z : Reads ((fm R T.std.w).heads (framed_is R T.std.w)) W.par :=
    ⟨fun c => (31, W.enc c), W.fm, (reads_real W (framed R T.std.w) fun _ => rfl).1, fun _ _ => rfl,
      fun _ => ⟨⟨⟨0, 0, 0, 0, (0, []), [], [], []⟩, 0, 0, ⟨zero 62, zero_len _⟩, 0, 0, []⟩, z64, []⟩, fun _ c => c.elim 0 (·.1),
      fun s => let y := port4 T.sy s; ⟨y.1, y.2, y.3, y.4⟩, T.σ.pc (C := T.car),
      fun _ => ⟨z64, k0, k0, 0, 0, 0, 0, 0, 0, z64, 0, 0, 0, fun _ => z64, 0, fun _ => ⟨false, k0, k0, k0, k0, 0, 0, 0, k0, [],
        fun _ => ⟨0, 0, 0, 0, []⟩⟩, ⟨z64, z64, 0, false, ⟨zero 48, zero_len _⟩, z64, [], k0⟩⟩, R.w0, fun id _ _ => id = .grp,
      fun _ _ _ _ _ _ _ _ _ ok _ e => absurd (congrArg (·.f.fee) e) ok.fee0.ne, (· = .app), (·.2.1), fun _ e => e ▸ rfl,
      fun _ _ _ w e a => (arows W ek ek (fun _ => rfl) hF _).2 ⟨w.2.1, w.2.2, by subst e; exact a⟩,
      fun _ _ _ _ _ _ _ f => congrArg (parse T.σ.pcw) (f one_lt_two)⟩
  let d0 : Data (fm R T.std.w) := (T.b0, T.b0, none, (([], 0, 0), [], []), 0, [])
  obtain ⟨_, s, u, ex⟩ := i1.tabled T.r0 0 0 0 T.b0
  obtain ⟨g, dec, g1, g2, g3, t⟩ := tops_typed rfl T.P.kp_eq Z1 d0 false (M := T.NN T.p1) T.N0ok.deg _ s.has ex (fun _ _ => trivial) T.κ.linearIndependent
  obtain ⟨Θ, hon, fill⟩ := typed_types (Z := Z) (k := T.P.kp) (Ty := Unit) (fun _ => Nat.card (Cell 31)) (fun _ => Nat.card (Cell 31) * 141 + Nat.card Sc)
    (bat := fun _ => false) (fun _ => ⟨g, dec, g1, g2, g3, fun y h => ⟨fun v w => by
      have := (t y h).1 v w
      obtain ⟨o, rfl, -⟩ := h
      exact this, (t y h).2⟩⟩) T.cs.1 T.p.hL (Nat.card_eq_fintype_card.symm.trans T.cι)
  let o : (bytes T.car).Occ := .mk ⟨.one, yh, ys, yn⟩ (fun _ => none) fun _ j => j.elim0
  have c : Nat.card (Cell 31) ≤ 1984 ∧ Nat.card (Cell 31) * 141 + Nat.card Sc ≤ 2 ^ 19 := by simp
  obtain ⟨ζ, met, h⟩ := fill [((), [.inr (.inr o)])] ⟨List.forall_mem_singleton.2 (by
      have := (Nat.clog_le_iff_le_pow one_lt_two).2 c.2
      simp only [List.length_singleton, Nat.clog_one_right]; omega), by have := c.1; simp only [List.map_singleton, List.sum_singleton, List.length_singleton]; omega⟩
    (List.forall_mem_singleton.2 (List.forall_mem_singleton.2 ⟨⟨_, rfl, rfl⟩, by
      rintro _ ⟨⟩
      rw [u]; exact ⟨d, fy.2.2.imp fun _ => .imp fun _ s => ⟨fy.1, s, fy.2.1⟩⟩⟩))
  let G0 : Spec (framed R T.std.w).sys := @Spec.std _ (inferInstanceAs (Fintype Ty)) (.plain _) Unit none
  obtain ⟨m, cl⟩ := (Θ.closer_closes d0 G0 ζ hon met).exists
  obtain ⟨H, lk⟩ := lucky (Θ.wide d0 G0 m).μ
  exact ⟨S, T.R0 r, rfl, S.kind, slice, T.Q,
    {T.press r Γ (fun _ _ _ _ _ _ => T.b0) (fun _ : Unit => (T.r0.hd.1, W.par.tid q.sd, 0, 0)) fun _ => ⟨zero 112, zero_len _⟩ with},
    ⟨Z, _, T.ord.choose_spec, dj, fun _ => T.exQ.choose_spec.1, by decide, ek, ek, rfl, fun _ => rfl, hF, rfl, fun _ => rfl,
      fun _ _ _ a b => (nomatch a.symm.trans b), fun _ => ((), q), fun _ => k0, fun _ _ => True, fun _ _ _ => ⟨ok, rfl⟩⟩,
    _, Θ.closer d0 G0 m, bo, nd, fun id => (sl id).imp_left And.right, fun _ => ⟨⟨(), ()⟩, trivial⟩, fun _ _ => rfl,
    _, o, rfl, (h _ (.head _) _ (.head _)).elim ((cl H lk).2 _)⟩
end
section
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car ApprovalProof ApprovalProof.Plan LoggedLedger.Frame
  BranchLedgers BranchLedgers.Real NarrowNodeRig
/-- **All premises of both_theft, branch_theft, both_branch and branch_spec hold together**, with prf = prp = key = 0, at the row of 111.1 bits and T = 2^111,
on a schedule that moves timing at height 40,000. The kit has merge proofs, groups and approvals, hm is uniform, the device takes a request, and on some table
the seal accepts a merge proof as a top. It is a toy: the parties are idle, and statements have fee 0, so no group belongs to a valid payment. -/
theorem branch_met : ∃ (B K' K1 K E : Type) (_ : Field B) (_ : Field K') (_ : Field K) (_ : Algebra F2 B) (_ : Algebra F2 K) (_ : Algebra B K)
    (_ : Algebra B K') (_ : Algebra K' K) (_ : IsScalarTower B K' K) (_ : IsScalarTower F2 B K) (_ : Fintype B) (_ : Fintype K') (_ : Fintype K)
    (_ : Field K1) (_ : Algebra B K1) (_ : Algebra K1 K) (_ : IsScalarTower B K1 K) (_ : Fintype K1) (_ : Field E) (_ : Algebra E B)
    (_ : Algebra E K) (_ : IsScalarTower E B K) (_ : CharP B 2) (_ : Fintype E)
    (_ : CharP K 2) (ι : Type) (_ : Fintype ι) (T : Full B K' K1 K ι E (Fin 2112) Empty (Fin 1088) Empty (Fin 3 → ZMod 2)) (r : NRow) (n : ℕ) (V : Side K)
    (rd : Wd 48 ≃ (Fin 3 → K)), r ∈ srows ∧ r.bits = 1111 ∧ n = 2 ^ 111 ∧ (n : ℝ) ^ 10 ≤ 2 ^ r.bits ∧ V.R = Rules.two 40000 100 1000 26 (by decide) ∧
    ∃ (S R0 : Hm K → Kit (bytes T.car)) (hR : ∀ a, (R0 a).h = hB T.sy T.P.p) (kind : ∀ _a, _) (slice : ∀ _a, _)
      (Q : Hm K → T.p.Reading 4096 7 T.car.Hd (bytes T.car).Port Unit Unit T.car.Chal),
    let R := fun a => WideNodeRig.Rig.sizes (C := T.car) (S a) (fun _ => 402) (kind a) (fun _ => id) (slice a)
    let S' := fun a => framed (WideNodeRig.Rig.sizes (C := T.car) (S a) (fun _ => 402) (kind a) (fun _ => id) (S a).slice) T.std.w
    let ν := Law.uniform (Hm K)
    let Wf := fun (_ : Hm K) (k : Bool) => bif k then r.W 64 else r.W r.dg
    ∃ (U : ∀ a, Press (C := T.car) T.σ (Q a) (R a) T.std.w T.Pk T.Fk fun k z => (0, k, z))
      (Tu : ∀ a, Setup (fun _ : Unit => U a) {V with hm := a} Unit rd) (G : ∀ a, Spec (framed (R a) T.std.w).sys)
      (δ : ∀ a, (Side.par {V with hm := a}).Sched) (d0 : ∀ _a, _) (b0 : ∀ _a, _) (o0 : ∀ _a, _),
    let X := fun a => (Tu a).world (Calls.fl _) 0 (δ a) (d0 a) (b0 a) (o0 a) (fun _ => .done (o0 a)) fun _ => trivial
    let Y := fun a => (⟨(X a).toReads, .done (o0 a), 0, 0, δ a, d0 a, (X a).apart, trivial⟩ : Told _ _ (G a))
    ∃ (Θ : ∀ a, Closer K' K K ι (Fin 128) (X a).toReads (G a) K) (t : ∀ a Ys, Pw (G a) ((X a).Pv Ys) _) (costs : ∀ a Ys, (t a Ys).Costs 0 0) (idle : ∀ _a, _),
    let W := fun a => (Θ a).raid (t a) (costs a) (idle a)
    (∀ a, WideNodeRig.Rig.Both (C := T.car) K1 (wideRig T) T.x2 T.std (hR a) T.r0 T.p (S' a) (fun _ => 402) (kind a) (fun _ => id) r T.wt (· = .app) ∧
      (∀ id, T.std.node id = false ↔ (kind a id).isLeft) ∧
      WideNodeRig.Rig.Parsed (C := T.car) K1 (wideRig T) T.x2 T.std (hR a) T.r0 T.p (S' a) (fun _ => 402) (kind a) (fun _ => id) (slice a) ∧
      (∀ Ys, Nonempty ((X a).Pv Ys).Req) ∧ (∀ b l, (X a).typed .grp b l) ∧ ∃ ts o, o.rc.id = .one ∧ (Θ a).seals.V9 ts (.inr (.inr o))) ∧ Unif ν id ∧
    Mean (C := bytes T.car) (R := fun a => framed (R a) T.std.w) r (r.W r.cm) 1 n ν (fun a => (W a).world.game) Wf (fun _ => .refl Bool) ∧
    Mean (C := bytes T.car) (R := fun a => framed (R a) T.std.w) r (r.W r.cm) 1 n ν (fun a => ((Y a).bare.reading (Θ a).seals (Θ a).call).game) Wf
      (fun _ => .refl Bool) ∧
    ν.E (fun a => (W a).world.salts) ≤ 0 ∧ ν.E (fun a => (W a).world.words) ≤ 0 ∧
    ν.E (fun a => (W a).world.Hit (fun Ys j => (((W a).world.Pv Ys).at j).kl) fun Ys => ((W a).world.Pv Ys).first) ≤
      ν.E (fun a => (W a).world.Hit (fun _ _ => Law.uniform (Wd 60)) fun Ys e _ => ((Tu a).on Ys e.1).qf (T.r0.st 0).cl e.2) + 0 := by
  obtain ⟨B, K', K1, K, E, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, i24, T, -, -, -, -, -, dj, -⟩ := full_low 1
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap B K).injective 2
  obtain ⟨ι, i25, T, dj⟩ : ∃ (ι : Type) (_ : Fintype ι) (T : Full B K' K1 K ι E (Fin 2112) Empty (Fin 1088) Empty (Fin 3 → ZMod 2)), Disjoint T.Pk.A T.Fk.A :=
    ⟨_, inferInstance, T, dj⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 ^ 111 := ⟨_, rfl⟩
  obtain ⟨r, row, K0, bits⟩ : ∃ r ∈ srows, 402 + 1 ≤ r.K ∧ r.bits = 1111 := ⟨s35_60_1a, .head _, by decide, rfl⟩
  obtain ⟨-, ⟨ek⟩, ⟨rd⟩⟩ := ser_exists T.p 12
  obtain ⟨V0, hV⟩ := side_exists K (Rules.two 40000 100 1000 26 (by decide)) fun b => by simp only [Rules.two]; split_ifs <;> omega
  let V := side T.Pk T.Fk V0 (hB T.sy T.P.p) ek rd
  refine ⟨B, K', K1, K, E, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, i24, this,
    ι, i25, T, r, n, V, rd, row, bits, hn, ?_, hV, ?_⟩
  · rw [bits, hn, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    exact pow_le_pow_right₀ one_le_two (by decide)
  have s := srows_sealed r row
  have k := s.holds
  choose S R0 hR kind slice Q U Tu G Θ h using fun a => kit_met {T with hm := a} row K0 V0 ek rd dj (D := T.std) (by
    unfold Full.std; congr 1 <;> funext id <;> cases id <;> rfl)
  choose q _ using fun a => ok_exists {V with hm := a}
  refine ⟨S, R0, hR, kind, slice, Q, ?_⟩
  intro R S' ν Wf
  refine ⟨U, Tu, G, fun _ => V0.R.least (Side.runs _) 0, fun a => (T.r0, (Θ a).d0.2.2), fun _ => T.b0, fun a => ⟨[], [], [], [], [],
    ⟨q a, 0, 0, [], [], [], fun _ _ => V0.par.k0, fun _ => V0.par.k0, fun _ => rd.symm 0⟩, fun _ => False, [], False⟩, ?_⟩
  intro X Y
  refine ⟨Θ, fun a _ => .done (X a).o0, fun _ _ => trivial, fun _ => rfl, ?_⟩
  intro W
  have b : ∀ a, (framed (R a) T.std.w).Built K' K1 (bytesB T.sy T.P.p T.std (R0 a) (hR a)) r T.wt (· = .app) := fun a => (h a).1.built_of _ (h a).2.2.1
  have w : ∀ a, 0 < (R a).wb := fun a => (lt_of_lt_of_le (by have := k.wb.1; positivity) k.wb.2.2.2.2.2.2.1).trans_eq (b a).wb.1.symm
  have w2 : ∀ a c, 0 < Wf a c := fun _ c => by cases c <;> exact k.W0 _
  have z := fun a => Raid.rests (w a) (k.W0 r.cm) (w2 a) (W a) rfl rfl n.zero_le
  have y := fun a => Game.idle (w a) (k.W0 r.cm) (w2 a) ((Y a).bare.reading (Θ a).seals (Θ a).call).game (fun _ => ⟨rfl, rfl, rfl⟩) (fun x => x.elim) n.zero_le
  exact ⟨fun a => ⟨(h a).1, (h a).2.1, (h a).2.2.1, fun y => ((h a).2.2.2.1 y).elim fun x u => ⟨⟨x.1, x.2, u⟩⟩, (h a).2.2.2.2⟩, unif_of_pr uniform_P,
    Mean.of (C := bytes T.car) s b (fun a => (z a).1.1) fun a => (z a).1.2.trans (by positivity),
    Mean.of (C := bytes T.car) s b (fun a => (y a).1) fun a => (y a).2.trans (by positivity), ν.E_le fun a => (z a).2.1, ν.E_le fun a => (z a).2.2.1,
    (ν.E_congr fun a => ((z a).2.2.2 _ _).trans ((z a).2.2.2 _ _).symm).trans_le (add_zero _).ge⟩
end
end LoggedLedger.BranchTops
#print axioms LoggedLedger.BranchTops.branch_met
