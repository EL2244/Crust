import PayingToy.PaidJoin
import Join.TiedBounds
/-! The closed statement. Case bundles the data and all premises of stage1_tied, with the reader of tables; Case.bound is that theorem. -/
open Classical
set_option linter.unusedSectionVars false
namespace GroupKit
open LoggedLedger TapeTheorems TapeTheorems.CompiledLine LoggedLedger.Frame WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.NarrowNodeRig PayingToy
structure Case where
  C : Car
  (B K4 K1 Cp Bs Ks K' Yy J L Bk : Type)
  [i1 : Field B] [i2 : Algebra NodeRounds.F2 B] [i3 : Algebra NodeRounds.F2 C.K] [i4 : Algebra B C.K] [i5 : IsScalarTower NodeRounds.F2 B C.K] [i6 : Fintype B]
  [i7 : Field K4] [i8 : Algebra B K4] [i9 : Algebra K4 C.K] [i10 : IsScalarTower B K4 C.K] [i11 : Fintype K4] [i12 : Field K1]
  [i13 : Algebra B K1] [i14 : Algebra K1 C.K] [i15 : IsScalarTower B K1 C.K] [i16 : Fintype K1] [i17 : Fintype Cp]
  [j1 : Field Ks] [j2 : Fintype Ks] [j3 : Algebra Seal.F2 Ks] [j4 : Field Bs] [j5 : Fintype Bs] [j6 : Algebra Bs Ks] [j7 : Field K']
  [j8 : Fintype K'] [j9 : Algebra Seal.F2 K'] [j10 : CharP K' 2] [j11 : Fintype Yy] [j12 : DecidableEq Yy] [j13 : Fintype J] [j14 : Field L]
  Z : Sponge B C.K Cp
  (R R0 : Kit (bytes C))
  V : Side L
  Y : Bytes R0.sys Z
  D : Std C
  G : Spec (framed R {D with node := fun _ => false}.w).sys
  X : Told (framed_is R {D with node := fun _ => false}.w) V.par G
  Θ : Closer Bs Ks K' Yy J X.toReads G Bk
  r : NRow
  kit : r.Holds
  K0 : r.K = 0
  π : C.Ty → C.Hd → C.Sl → ℝ
  ap : C.Ty → Prop
  built : (framed R {D with node := fun _ => false}.w).Built K4 K1 Y r π ap
  pay : ∀ id b l, X.typed id b l → ¬ ap id
  c : CRow
  row : c ∈ crows
  T : ℕ
  hT : (T : ℝ) ^ 10 ≤ 2 ^ c.bits
  fields : X.Fd ≤ 8 * T
  work : (X.bare.stage1 Θ.seals Θ.call (k := false) (no_node (built.sized kit) K0) fun _ _ _ _ => rfl).flat.Hyp X.Q T (c.W 60) (c.W 62)
  names : (X.bare.whole.reading Θ.seals Θ.call).game.M.law.P (X.bare.whole.reading Θ.seals Θ.call).game.ShortCol ≤ c.ch * T / 2 ^ 127
attribute [instance] Case.i1 Case.i2 Case.i3 Case.i4 Case.i5 Case.i6 Case.i7 Case.i8 Case.i9 Case.i10 Case.i11 Case.i12 Case.i13 Case.i14 Case.i15
  Case.i16 Case.i17 Case.j1 Case.j2 Case.j3 Case.j4 Case.j5 Case.j6 Case.j7 Case.j8 Case.j9 Case.j10 Case.j11 Case.j12 Case.j13 Case.j14
/-- The chance of an event on the last table and on the output after the tests 'whole' and V9. -/
noncomputable def Case.Pr (a : Case) (E : a.X.bare.X.Tab → Out (fm a.R {a.D with node := fun _ => false}.w) a.V.par → Prop) : ℝ :=
  a.X.p.val (fun _ => a.G.μ) (fun tr o => ind (E tr (a.Θ.seals.v9 (tr ∘ a.Θ.call) id (a.X.toReads.whole o)))) fun _ => none
/-- The bound of stage1_tied, from its premises bundled in a Case: the chance of Broken plus 2^-69 is at most the row's level. -/
theorem Case.bound (a : Case) : a.Pr a.X.bare.Broken + 1 / 2 ^ 69 ≤ a.c.level :=
  stage1_tied a.R a.V a.X a.Θ a.Θ.table a.kit a.K0 a.built a.pay _ a.row _ a.hT a.fields (cutBytes_eq a.V ▸ a.work) a.names
/-- m + 1 groups a stub; approvals are of the device's type; V accepts, but for chance 2^-8, a mint, 100 blocks and a real payment with change. -/
def Case.Pays (a : Case) (m : ℕ) : Prop := Fintype.card a.C.Sl = m + 1 ∧ (∀ id, a.X.appr id → a.ap id) ∧ a.X.G = a.V.fm ∧ ∃ D : Led a.V, D.Real ∧
  a.X.p.Outs (fun o => o.lg = D.lg ∧ o.claims = D.claims ∧ o.named = D.named ∧ o.files = []) ∧
  1 - 1 / 2 ^ 8 ≤ a.Pr (Ends a.X.bare (102, [(⟨101, D.f⟩, D.x)], minted 0 D.mint))
section
open TapeTheorems.NodeRounds
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] [CharP K 2]
theorem case_met {F : Full B K' K1 K ι E Gc Gs Cs Sp Tg} {V : Side K} (m : ℕ) {r : NRow} (k : r.Holds) (K0 : r.K = 0) {D : Led V} (re : D.Real)
    {ek} (dv : Dev F V ek) (m7 : m ≤ 7) (c : CRow) (row : c ∈ crows) (T : ℕ) (lo : 2 ^ 102 ≤ T) (hi : (T : ℝ) ^ 10 ≤ 2 ^ c.bits) :
    ∃ a : Case, a.c = c ∧ a.T = T ∧ a.V.H = V.H ∧ a.Pays m := by
  obtain ⟨G, X, Θ, _, e, ou, pr, ac⟩ := met m r D dv m7 fun _ => rfl
  obtain ⟨p1, p2, p3⟩ := pr c row T lo
  have e1 : ∀ id b l, X.typed id b l → ¬ id = false := fun id b l t n => by rw [e] at t; exact nomatch t.symm.trans n
  have e2 : ∀ id, X.appr id → id = false := fun id t => by rw [e] at t; exact t
  have e3 : X.G = V.fm := by rw [e]; rfl
  exact ⟨{ C := car F V m, B := B, K4 := K', K1 := K1, Cp := Fin 4, Bs := K', Ks := K, K' := K, Yy := ι, J := _, L := K, Bk := K, Z := _, R := _, R0 := _, V := V
           Y := bytesB F.sy F.P.p (std F V m) {kit F V m (q' D) D.w r with h := hB F.sy F.P.p} rfl, D := std F V m, G := G, X := X, Θ := Θ
           r := r, kit := k, K0 := K0, π := _, ap := _, built := built F V m _ _ r k m7 (hd0 m D) _, pay := e1
           c := c, row := row, T := T, hT := hi, fields := p1, work := p2
           names := p3.trans (by positivity) }, rfl, rfl, rfl, Fintype.card_fin _, e2, e3, D, re, ou, ac⟩
end
/-- **Non-vacuity at a toy.** At every row of stage 1, every T from 2^102 to the row's bound, 1 to 8 groups a stub, one being present. -/
theorem paid_met (m : ℕ) (m7 : m ≤ 7) (c : CRow) (row : c ∈ crows) (T : ℕ) (lo : 2 ^ 102 ≤ T) (hi : (T : ℝ) ^ 10 ≤ 2 ^ c.bits) :
    ∃ a : Case, a.c = c ∧ a.T = T ∧ a.V.H = toyH ∧ a.Pays m := by
  obtain ⟨B, K', K1, K, E, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, F, -, -, -, -, -, dj, -⟩ := full_low 1
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap B K).injective 2
  obtain ⟨-, ⟨ek⟩, ⟨rd⟩⟩ := ser_exists F.p 12
  obtain ⟨D, re, -⟩ := led_toy (L := K) ⟨fun k => F.Pk.fn (ek k), fun z => rd.symm (F.Fk.fn (ek z)), rd, 0, k0, k0⟩
  exact case_met m n0_60_1a_ok rfl re (ek := ek) ⟨fun _ => rfl, fun _ => rd.apply_symm_apply _, dj⟩ m7 c row T lo hi
/-- The toy at the figure of 120 bits, with up to eight groups on a stub: T = 2^120, probability 1/2. -/
theorem paid_120 : ∃ a : Case, a.T = 2 ^ 120 ∧ a.c.level = 1 / 2 ∧ a.Pays 7 := by
  obtain ⟨a, e, t, -, s⟩ := paid_met 7 le_rfl _ (.head _) (2 ^ 120) (by norm_num) (by
    rw [Nat.cast_pow, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  exact ⟨a, t, e ▸ rfl, s⟩
end GroupKit
#print axioms GroupKit.paid_met
#print axioms GroupKit.paid_120
#print axioms GroupKit.Case.bound
