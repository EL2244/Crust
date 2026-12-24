import Join.SealFullKit
import Join.CompiledCompleteness
import BranchLedger.RulesOnBytes
/-! The premises of raid_bytes, branch_theft and branch_spec as structures, and toy instances with idle parties. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxRecDepth 4000
namespace LoggedLedger.Raids
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame ApprovalProof ApprovalProof.Plan
/-- Fields, the approval's circuit, kits for each value of the drawn constants, the row and the budgets. -/
structure Cast where
  C : Car
  (E B Gc Gs Cs Sp A K K' K4 K1 Cp Bs Ks Kt Yy J Bk Ω Us Kd : Type)
  [i1 : Field E] [i2 : Field B] [i3 : Algebra (ZMod 2) B] [i4 : Algebra E B] [i5 : CharP B 2] [i6 : Fintype E] [i7 : Fintype B]
  [i8 : Fintype Gc] [i9 : Nonempty Gc] [i10 : Fintype Gs] [i11 : Fintype Cs] [i12 : Fintype Sp] [i13 : AddCommGroup A] [i14 : Fintype A]
  [i15 : Algebra (ZMod 2) C.K] [i16 : Algebra B C.K] [i17 : IsScalarTower (ZMod 2) B C.K] [i18 : Algebra E C.K]
  [i19 : Field K4] [i20 : Algebra B K4] [i21 : Algebra K4 C.K] [i22 : IsScalarTower B K4 C.K] [i23 : Fintype K4]
  [i24 : Field K1] [i25 : Algebra B K1] [i26 : Algebra K1 C.K] [i27 : IsScalarTower B K1 C.K] [i28 : Fintype K1] [i29 : Fintype Cp]
  [j1 : Field Ks] [j2 : Fintype Ks] [j3 : Algebra Seal.F2 Ks] [j4 : Field Bs] [j5 : Fintype Bs] [j6 : Algebra Bs Ks] [j7 : Field Kt]
  [j8 : Fintype Kt] [j9 : Algebra Seal.F2 Kt] [j10 : CharP Kt 2] [j11 : Fintype Yy] [j12 : DecidableEq Yy] [j13 : Fintype J]
  [j14 : Fintype Ω] [j15 : Fintype Us] [j16 : Fintype Kd]
  p : Plan E B C.K Gc Gs Cs Sp A rowP
  σ : Ser p
  Z : Circ E C.K (Cs × Bool) Gc 7
  P : Z.Block K (Fin 7)
  F : Z.Block K' (Fin 3)
  wit : (K → E) → (K' → E) → C.Wit
  ν : Law Ω
  rd : Wd 48 ≃ (Fin 3 → C.K)
  (R R0 : Ω → Kit (bytes C))
  Y : Ω → Wire (bytes C)
  hm : Ω → Hm C.K
  hU : Fintype.card Us ≤ 2 ^ 254
  (n m : Ω → ℕ)
  Zs : Sponge B C.K Cp
  Ys : ∀ a, Bytes (R0 a).sys Zs
  r : NRow
  row : r ∈ srows
  π : C.Ty → C.Hd → C.Sl → ℝ
  ap : C.Ty → Prop
  built : ∀ a, (framed (R a) (Y a)).Built K4 K1 (Ys a) r π ap
  c : C.Cl
  (Ws N : ℝ)
  Wf : ∀ a, (Y a).Kd → ℝ
  κ : ∀ a, Kd ≃ (Y a).Kd
  Tm : ℕ
  (prf prp key : ℝ)
  widths : ∀ a, (framed (R a) (Y a)).Widths ((fm (R a) (Y a)).heads (framed_is (R a) (Y a))) r Ws (Wf a)
  hT : (Tm : ℝ) ^ 10 ≤ 2 ^ r.bits
  hN : N ≤ 2 ^ 46
attribute [instance] Cast.i1 Cast.i2 Cast.i3 Cast.i4 Cast.i5 Cast.i6 Cast.i7 Cast.i8 Cast.i9 Cast.i10 Cast.i11 Cast.i12 Cast.i13 Cast.i14 Cast.i15 Cast.i16 Cast.i17 Cast.i18 Cast.i19 Cast.i20 Cast.i21 Cast.i22 Cast.i23 Cast.i24 Cast.i25 Cast.i26 Cast.i27 Cast.i28 Cast.i29
  Cast.j1 Cast.j2 Cast.j3 Cast.j4 Cast.j5 Cast.j6 Cast.j7 Cast.j8 Cast.j9 Cast.j10 Cast.j11 Cast.j12 Cast.j13 Cast.j14 Cast.j15 Cast.j16
/-- One secret key; the three gaps are 0. -/
def Cast.Keyed (a : Cast) : Prop := Fintype.card a.Us = 1 ∧ a.prf = 0 ∧ a.prp = 0 ∧ a.key = 0
namespace One
open WitnessLedger WitnessLedger.Par WitnessLedger.Real
structure Devices extends Cast where
  Q : Ω → p.Reading 4096 7 C.Hd (bytes C).Port Unit Unit C.Chal
  U : ∀ o, Press σ (Q o) (R o) (Y o) P F wit
  V0 : Side C.K
  T : ∀ o, Setup (U o) {V0 with hm := hm o} Us rd
  δ : Ω → ℕ
  unif : Unif ν hm
  G : ∀ a, Spec (framed (R a) (Y a)).sys
  d0 : ∀ a, (framed (R a) (Y a)).sys.Rec × (fm (R a) (Y a)).Head
  b0 : ∀ a, (framed (R a) (Y a)).sys.Body
  o0 : ∀ a, Out (fm (R a) (Y a)) (Side.par {V0 with hm := hm a})
noncomputable abbrev Devices.X (a : Devices) (o : a.Ω) :=
  (a.T o).world (Calls.fl _) 0 (a.δ o) (a.d0 o) (a.b0 o) (a.o0 o) (fun _ => .done (a.o0 o)) fun _ => trivial
structure Crew extends Devices where
  Θ : ∀ o, Closer Bs Ks Kt Yy J (toDevices.X o).toReads (G o) Bk
  t : ∀ o Ys, LoggedLedger.Pw (G o) ((toDevices.X o).Pv Ys) (Out (fm (R o) (Y o)) (Side.par {V0 with hm := hm o}))
  costs : ∀ o Ys, (t o Ys).Costs (n o) (m o)
  idle : ∀ o, (toDevices.X o).o0.moves = []
noncomputable abbrev Crew.W (a : Crew) (o : a.Ω) := (a.Θ o).raid (a.t o) (a.costs o) (a.idle o)
/-- All premises of the bound. -/
structure Case extends Crew where
  fields : ∀ a, m a ≤ 8 * Tm
  work : Mean (C := bytes C) (R := fun a => framed (R a) (Y a)) r Ws N Tm ν (fun a => (toCrew.W a).world.game) Wf κ
  salts : ν.E (fun a => (toCrew.W a).world.salts) ≤ prf
  words : ν.E (fun a => (toCrew.W a).world.words) ≤ prp
  keyed : ν.E (fun a => (toCrew.W a).world.Hit (fun Ys => ((toCrew.W a).world.Pv Ys).kl) fun Ys => ((toCrew.W a).world.Pv Ys).first) ≤
    ν.E (fun a => (toCrew.W a).world.Hit (fun _ => Law.uniform (Wd 60)) fun Ys e _ => ((T a).on Ys).qf c e) + key
/-- These are the premises: raid_bytes. -/
theorem Case.bound (a : Case) : a.ν.E (fun o => (a.W o).Pr (Raid.Stolen (a.X o))) + 1 / 2 ^ 69 ≤
    a.r.level + a.prf + a.prp + (2 * (a.Tm ^ 2 / 2 ^ 480 + a.key) + a.Tm ^ 2 / 2 ^ 256) + Fintype.card a.Us / 2 ^ 119 :=
  Frame.raid_bytes a.V0 a.hm a.T a.unif a.hU a.δ a.n a.m a.row a.built a.G a.c a.d0 a.b0 a.o0 a.Θ a.t a.costs a.idle a.Ws a.N a.Wf a.κ a.Tm
    a.prf a.prp a.key a.widths a.hT a.hN a.fields a.work a.salts a.words a.keyed
open NodeRounds in
theorem rests_met {E B Gc Gs Cs Sp A K K' K4 K1 Cp Yy : Type} {C : Car} [Field E] [Field B] [Algebra F2 B] [Algebra E B] [CharP B 2]
    [Fintype E] [Fintype B] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup A] [Fintype A] [Algebra F2 C.K]
    [Algebra B C.K] [IsScalarTower F2 B C.K] [Algebra E C.K] [Field K4] [Algebra B K4] [Algebra K4 C.K] [IsScalarTower B K4 C.K] [Fintype K4]
    [Field K1] [Algebra B K1] [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Fintype Cp] [Fintype Yy] [DecidableEq Yy] [CharP C.K 2]
    {p : Plan E B C.K Gc Gs Cs Sp A rowP} {σ : Ser p} {Z : Circ E C.K (Cs × Bool) Gc 7} {P : Z.Block K (Fin 7)} {F : Z.Block K' (Fin 3)} {wit rd}
    {Zs : Sponge B C.K Cp} {r : NRow} (row : r ∈ srows) (V0 : Side C.K) {R R0 : Hm C.K → Kit (bytes C)} {D : Hm C.K → Std C} {Q : ∀ _a, _}
    {U : ∀ o, Press σ (Q o) (R o) (D o).w P F wit} (T : ∀ o, Setup (U o) {V0 with hm := o} Unit rd) {G : ∀ a, Spec (framed (R a) (D a).w).sys}
    (Θ : ∀ o, Closer K4 C.K C.K Yy (Fin 128) (T o).toReads (G o) C.K) {Ys : ∀ a, Bytes (R0 a).sys Zs} {π ap}
    (h : ∀ a, (framed (R a) (D a).w).Built K4 K1 (Ys a) r π ap) {n : ℕ} (b : Rests T Θ (Law.uniform _) r n)
    (g : ∀ o, (∃ id, ¬ (R o).leaf id) ∧ ∀ Ys, ∃ e, (T o).good Ys e) (hn : (n : ℝ) ^ 10 ≤ 2 ^ r.bits) : ∃ a : Case, a.r = r ∧ a.Tm = n ∧ a.Keyed ∧
    (∀ o, ∃ id, ¬ (a.R o).leaf id) ∧ (∀ o Ys, ∃ e, (a.T o).good Ys e) ∧ a.n = 0 := by
  obtain ⟨⟨c, d, b0, o0, t, cs, id, Wf, w, m, x, y, z⟩, -⟩ := b
  let a : Devices :=
    { C := C, K4 := K4, K1 := K1, Bs := K4, Ks := C.K, Kt := C.K, Yy := Yy, J := Fin 128, Bk := C.K, Us := Unit, Kd := Bool, p := p, σ := σ, P := P, F := F
      ν := .uniform _, rd := rd, R := R, R0 := R0, Y := fun a => (D a).w, hm := _root_.id, hU := by simp, n := 0, m := 0, Ys := Ys, r := r, row := row
      built := h, c := c, N := 1, Wf := fun _ => Wf, κ := fun _ => .refl Bool, Tm := n, prf := 0, prp := 0, key := 0, widths := w, hT := hn
      hN := by norm_num, U := U, V0 := V0, T := T, δ := 0, unif := unif_of_pr uniform_P, G := G, d0 := d, b0 := b0, o0 := o0, .. }
  exact ⟨⟨⟨a, Θ, t, cs, id⟩, fun _ => Nat.zero_le _, m, x, y, z⟩, rfl, rfl, ⟨Fintype.card_unit, rfl, rfl, rfl⟩, fun o => (g o).1, fun o => (g o).2, rfl⟩
open NodeRounds NarrowNodeRig in
theorem case_met {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
    [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
    [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
    [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] [CharP K 2]
    (T : Full B K' K1 K ι E Gc Gs Cs Sp Tg) (ek : Wd 32 ≃ (Fin 32 → E)) (rd : Wd 48 ≃ (Fin 3 → K)) (dj : Disjoint T.Pk.A T.Fk.A) {π : B →ₗ[F2] K}
    (lo : Low T.sy π) {r : NRow} (row : r ∈ srows) (K0 : r.K ≠ 0) (n : ℕ) (hn : (n : ℝ) ^ 10 ≤ 2 ^ r.bits) : ∃ a : Case, a.r = r ∧ a.Tm = n ∧ a.Keyed ∧
    (∀ o, ∃ id, ¬ (a.R o).leaf id) ∧ (∀ o Ys, ∃ e, (a.T o).good Ys e) ∧ a.n = 0 := by
  let V : Side K := ⟨⟨zero 31, zero_len _⟩, 2, 0, fun _ => z64, 0, fun _ => rd.symm 0, 0, 0, fun _ => [], by simp, fun _ _ => none, fun _ _ _ _ _ => true⟩
  obtain ⟨k, h, d0, G, b⟩ := T.met r V ek rd dj lo 0 0 row K0
    (fun _ _ => ⟨⟨⟨0, 0, 0, 0, (0, []), [], [], []⟩, 0, 0, ⟨zero 62, zero_len _⟩, 0, 0, []⟩, z64, []⟩) fun _ _ => rfl
  refine rests_met (C := T.car) row (T.sd V ek rd) (fun o => (k o).X) _ (fun o => (h o).2.1) (b 0 n) (fun o => ?_) hn
  obtain ⟨_, _, X, _, e, -, g⟩ := (h o).1
  exact ⟨⟨.four, (congrArg (¬ ·.R.leaf .four) e).mpr nofun⟩, (congrArg (fun s => ∀ Ys, ∃ e, s.X.good Ys e) e).mpr g.2.1⟩
/-- **All premises of raid_bytes hold together** at every row with merge proofs and every T up to the row's bound: a kit with merge proofs, groups and
approvals, a device that takes a request, idle parties. -/
theorem raid_case {r : NRow} (row : r ∈ srows) (K0 : r.K ≠ 0) (n : ℕ) (hn : (n : ℝ) ^ 10 ≤ 2 ^ r.bits) : ∃ a : Case, a.r = r ∧ a.Tm = n ∧ a.Keyed ∧
    (∀ o, ∃ id, ¬ (a.R o).leaf id) ∧ (∀ o Ys, ∃ e, (a.T o).good Ys e) ∧ a.n = 0 := by
  obtain ⟨B, K', K1, K, E, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, T, -, -, π, -, -, dj, lo⟩ := NarrowNodeRig.full_low 1
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap B K).injective 2
  obtain ⟨-, ⟨ek⟩, ⟨rd⟩⟩ := ser_exists T.p 12
  exact case_met T ek rd dj lo row K0 n hn
end One
namespace Branch
open BranchLedgers BranchLedgers.Par BranchLedgers.Real
structure Devices extends Cast where
  I : Type
  Q : Ω → I → p.Reading 4096 7 C.Hd (bytes C).Port Unit Unit C.Chal
  U : ∀ o j, Press σ (Q o j) (R o) (Y o) P F wit
  V0 : Side C.K
  T : ∀ o, BranchTops.Setup (U o) {V0 with hm := hm o} Us rd
  δ : ∀ o, (Side.par {V0 with hm := hm o}).Sched
  unif : Unif ν hm
  G : ∀ a, Spec (framed (R a) (Y a)).sys
  d0 : ∀ a, (framed (R a) (Y a)).sys.Rec × (fm (R a) (Y a)).Head
  b0 : ∀ a, (framed (R a) (Y a)).sys.Body
  o0 : ∀ a, BranchTops.Out (fm (R a) (Y a)) (Side.par {V0 with hm := hm a})
noncomputable abbrev Devices.X (a : Devices) (o : a.Ω) :=
  (a.T o).world (Calls.fl _) 0 (a.δ o) (a.d0 o) (a.b0 o) (a.o0 o) (fun _ => .done (a.o0 o)) fun _ => trivial
structure Crew extends Devices where
  Θ : ∀ o, BranchTops.Closer Bs Ks Kt Yy J (toDevices.X o).toReads (G o) Bk
  t : ∀ o Ys, BranchTops.Pw (G o) ((toDevices.X o).Pv Ys) (BranchTops.Out (fm (R o) (Y o)) (Side.par {V0 with hm := hm o}))
  costs : ∀ o Ys, (t o Ys).Costs (n o) (m o)
  idle : ∀ o, (toDevices.X o).o0.moves = []
noncomputable abbrev Crew.W (a : Crew) (o : a.Ω) := (a.Θ o).raid (a.t o) (a.costs o) (a.idle o)
/-- All premises of the bound. -/
structure Case extends Crew where
  fields : ∀ a, m a ≤ 8 * Tm
  work : BranchTops.Mean (C := bytes C) (R := fun a => framed (R a) (Y a)) r Ws N Tm ν (fun a => (toCrew.W a).world.game) Wf κ
  salts : ν.E (fun a => (toCrew.W a).world.salts) ≤ prf
  words : ν.E (fun a => (toCrew.W a).world.words) ≤ prp
  keyed : ν.E (fun a => (toCrew.W a).world.Hit (fun Ys j => (((toCrew.W a).world.Pv Ys).at j).kl) fun Ys => ((toCrew.W a).world.Pv Ys).first) ≤
    ν.E (fun a => (toCrew.W a).world.Hit (fun _ _ => Law.uniform (Wd 60)) fun Ys e _ => ((T a).on Ys e.1).qf c e.2) + key
/-- These are the premises: branch_theft. -/
theorem Case.bound (a : Case) : a.ν.E (fun o => (a.W o).Pr (BranchTops.Raid.Stolen (a.X o))) + 1 / 2 ^ 69 ≤
    a.r.level + a.prf + a.prp + (2 * (a.Tm ^ 2 / 2 ^ 480 + a.key) + a.Tm ^ 2 / 2 ^ 256) + Fintype.card a.Us / 2 ^ 119 :=
  BranchTops.raid_bytes a.V0 a.hm a.T a.unif a.hU a.δ a.n a.m a.row a.built a.G a.c a.d0 a.b0 a.o0 a.Θ a.t a.costs a.idle a.Ws a.N a.Wf a.κ a.Tm
    a.prf a.prp a.key a.widths a.hT a.hN a.fields a.work a.salts a.words a.keyed
/-- **All premises of branch_theft hold together** on any schedule, at every row and every T up to the row's bound: two approval types, devices that
take a request, idle parties. -/
theorem theft_case (S : Rules) (d : ∀ b, S.dT b ≤ 32) {r : NRow} (row : r ∈ srows) (n : ℕ) (hn : (n : ℝ) ^ 10 ≤ 2 ^ r.bits) :
    ∃ a : Case, a.V0.R = S ∧ a.r = r ∧ a.Tm = n ∧ a.Keyed ∧ (∀ o Ys j, Nonempty (((a.X o).Pv Ys).at j).Req) ∧ a.I = Bool ∧ a.n = 0 := by
  obtain ⟨B, K', K1, K, E, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, T, -, -, π, -, -, dj, lo⟩ := NarrowNodeRig.full_low 1
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap B K).injective 2
  obtain ⟨-, ⟨ek⟩, ⟨rd⟩⟩ := ser_exists T.p 12
  obtain ⟨V, rfl⟩ := side_exists K S d
  obtain ⟨R, R0, Q, U, X, Zs, Ys, G, d0, b0, o0, Θ, t, cs, id, Wf, u, a, m, x, y, z⟩ :=
    BranchTops.raid_met T.p T.Pk T.Fk T.ord.choose_spec dj T.σ V (fun _ => z64) ek rd T.cs.1 T.cs.2 row n 0
  exact ⟨{ C := BranchTops.car' T.p, Kd := Bool, p := T.p, σ := T.σ, P := T.Pk, F := T.Fk, ν := .uniform _, rd := rd, R := R, R0 := R0
           Y := fun _ => (BranchTops.std' T.p T.σ V.fill).w, hm := _root_.id, hU := by simp, n := 0, m := 0, Ys := Ys, r := r, row := row
           built := fun o => (a o).2.2.1, c := (), N := 1, Wf := fun _ => Wf, κ := fun _ => .refl Bool, Tm := n, prf := 0, prp := 0, key := 0
           widths := fun o => (a o).2.2.2, hT := hn, hN := by norm_num, I := Bool, Q := fun o _ => Q o, U := U, T := X, unif := u, G := G, d0 := d0, b0 := b0
           o0 := o0, Θ := Θ, t := t, costs := cs, idle := id, fields := fun _ => Nat.zero_le _, work := m, salts := x, words := y, keyed := z, .. },
    rfl, rfl, rfl, ⟨Fintype.card_unit, rfl, rfl, rfl⟩, fun o => (a o).2.1, rfl, rfl⟩
/-- All premises of branch_spec. -/
structure Supply where
  C : Car
  (B K4 K1 Cp L Ω Bs Ks Kt Yy J Bk : Type)
  [i1 : Field B] [i2 : Algebra (ZMod 2) B] [i3 : Algebra (ZMod 2) C.K] [i4 : Algebra B C.K] [i5 : IsScalarTower (ZMod 2) B C.K] [i6 : Fintype B]
  [i7 : Field K4] [i8 : Algebra B K4] [i9 : Algebra K4 C.K] [i10 : IsScalarTower B K4 C.K] [i11 : Fintype K4] [i12 : Field K1] [i13 : Algebra B K1]
  [i14 : Algebra K1 C.K] [i15 : IsScalarTower B K1 C.K] [i16 : Fintype K1] [i17 : Fintype Cp] [i18 : Field L] [i19 : Fintype Ω]
  [j1 : Field Ks] [j2 : Fintype Ks] [j3 : Algebra Seal.F2 Ks] [j4 : Field Bs] [j5 : Fintype Bs] [j6 : Algebra Bs Ks] [j7 : Field Kt]
  [j8 : Fintype Kt] [j9 : Algebra Seal.F2 Kt] [j10 : CharP Kt 2] [j11 : Fintype Yy] [j12 : DecidableEq Yy] [j13 : Fintype J]
  ν : Law Ω
  (R R0 : Ω → Kit (bytes C))
  V : Ω → Side L
  Zs : Sponge B C.K Cp
  Ys : ∀ a, Bytes (R0 a).sys Zs
  D : Std C
  leaf : ∀ a id, D.node id = false ↔ (R a).leaf id
  G : ∀ a, Spec (framed (R a) D.w).sys
  X : ∀ a, BranchTops.Told (framed_is (R a) D.w) (V a).par (G a)
  Θ : ∀ a, BranchTops.Closer Bs Ks Kt Yy J (X a).toReads (G a) Bk
  r : NRow
  π : C.Ty → C.Hd → C.Sl → ℝ
  ap : C.Ty → Prop
  N : ℝ
  Tm : ℕ
  row : r ∈ srows
  built : ∀ a, (framed (R a) D.w).Built K4 K1 (Ys a) r π ap
  hT : (Tm : ℝ) ^ 10 ≤ 2 ^ r.bits
  hN : N ≤ 2 ^ 46
  fields : ∀ a, (X a).Fd ≤ 8 * Tm
  work : BranchTops.Mean (C := bytes C) (R := fun a => framed (R a) D.w) r (r.W r.cm) N Tm ν
    (fun a => ((X a).bare.reading (Θ a).seals (Θ a).call).game) (fun _ (k : Bool) => bif k then r.W 64 else r.W r.dg) fun _ => .refl Bool
attribute [instance] Supply.i1 Supply.i2 Supply.i3 Supply.i4 Supply.i5 Supply.i6 Supply.i7 Supply.i8 Supply.i9 Supply.i10 Supply.i11 Supply.i12 Supply.i13 Supply.i14 Supply.i15 Supply.i16 Supply.i17 Supply.i18 Supply.i19
  Supply.j1 Supply.j2 Supply.j3 Supply.j4 Supply.j5 Supply.j6 Supply.j7 Supply.j8 Supply.j9 Supply.j10 Supply.j11 Supply.j12 Supply.j13
/-- These are the premises: branch_spec. -/
theorem Supply.bound (a : Supply) : a.ν.E (fun o => (a.X o).p.val (fun _ => (a.G o).μ)
    (fun tr x => ind ((a.X o).bare.Broken tr ((a.Θ o).seals.v9 (tr ∘ (a.Θ o).call) id x))) fun _ => none) + 1 / 2 ^ 69 ≤ a.r.level :=
  BranchTops.spec_mean a.R a.V a.leaf a.G a.X a.Θ a.r a.π a.ap a.N a.Tm a.row a.built a.hT a.hN a.fields a.work
/-- **All premises of branch_spec hold together** on any schedule, for the same kit and idle parties. -/
theorem supply_case (S : Rules) (d : ∀ b, S.dT b ≤ 32) {r : NRow} (row : r ∈ srows) (n : ℕ) (hn : (n : ℝ) ^ 10 ≤ 2 ^ r.bits) :
    ∃ a : Supply, (∀ o, (a.V o).R = S) ∧ a.r = r ∧ a.Tm = n ∧ ∀ o, (a.X o).Q = 0 := by
  obtain ⟨B, K', K1, K, E, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, T, -, -, π, -, -, dj, lo⟩ := NarrowNodeRig.full_low 1
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap B K).injective 2
  obtain ⟨-, ⟨ek⟩, ⟨rd⟩⟩ := ser_exists T.p 12
  obtain ⟨V, rfl⟩ := side_exists K S d
  obtain ⟨R, R0, Q, U, X, Zs, Ys, G, d0, b0, o0, Θ, _, _, _, _, -, a, -⟩ :=
    BranchTops.raid_met T.p T.Pk T.Fk T.ord.choose_spec dj T.σ V (fun _ => z64) ek rd T.cs.1 T.cs.2 row n 0
  have s := srows_sealed r row
  have k := s.holds
  let Y := fun o : Hm K => (⟨(X o).toReads, .done ⟨[], [], [], [], [], (o0 o).job, fun _ => False, [], False⟩, 0, 0, V.R.least (Side.runs _) 0, d0 o,
    (X o).apart, trivial⟩ : BranchTops.Told _ _ (G o))
  have z := fun o => BranchTops.Game.idle (Wd := fun c : Bool => bif c then r.W 64 else r.W r.dg)
    ((a o).2.2.1.wb.1 ▸ lt_of_lt_of_le (by have := k.wb.1; positivity) k.wb.2.2.2.2.2.2.1 : 0 < (R o).wb) (k.W0 r.cm) (fun c => by cases c <;> exact k.W0 _)
    ((Y o).bare.reading (Θ o).seals (Θ o).call).game (fun _ => ⟨rfl, rfl, rfl⟩) (fun x => x.elim) n.zero_le
  exact ⟨{ C := BranchTops.car' T.p, ν := .uniform _, R := R, R0 := R0, Ys := Ys, D := BranchTops.std' T.p T.σ V.fill
           leaf := fun o j => iff_of_true rfl ((a o).1.2 j ▸ (U o j).device.leaf), G := G, X := Y, Θ := Θ, r := r, N := 1, Tm := n, row := row
           built := fun o => (a o).2.2.1, hT := hn, hN := by norm_num, fields := fun _ => Nat.zero_le _
           work := BranchTops.Mean.of (C := bytes (BranchTops.car' T.p)) s (fun o => (a o).2.2.1) (fun o => (z o).1) fun o => (z o).2.trans (by positivity)
           .. }, fun _ => rfl, rfl, rfl, fun _ => rfl⟩
end Branch
end LoggedLedger.Raids
#print axioms LoggedLedger.Raids.One.raid_case
#print axioms LoggedLedger.Raids.Branch.theft_case
#print axioms LoggedLedger.Raids.Branch.supply_case
