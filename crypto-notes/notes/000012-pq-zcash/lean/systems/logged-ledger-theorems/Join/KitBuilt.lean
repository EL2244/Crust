import Join.RoundErrors
import Join.JointApprovalKind
import Join.SingleSlotSixRounds
/-! One list of what each type of the kit is. No error term is assumed: Kit.OK and Kit.Sized follow. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 2000
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car
variable {C : Car} {B K4 K1 Cp : Type} [Field B] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [IsScalarTower F2 B C.K] [Fintype B]
  [Field K4] [Algebra B K4] [Algebra K4 C.K] [IsScalarTower B K4 C.K] [Fintype K4]
  [Field K1] [Algebra B K1] [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Fintype Cp]
/-- Rows of k = 1,640, μ to a column row, multipliers of degree rb, t of 65,536 columns; at most 64 x 147 cells and 245 gates of degree at most 4. -/
structure Eight.Sizes {k1 k2} (N : Eight C F2 B K4 k1 k2) (μ rb t cb : ℕ) : Prop where
  pack : N.P.OK N.N0
  eq : N.P.μ = μ ∧ N.N0.k = 1640 ∧ N.N0.r = rb ∧ N.N0.Θ = μ * 1640 + 3 * rb - 1
  le : k1 ≤ 63 ∧ N.N0.m + N.nf ≤ 245 ∧ N.N0.d ≤ 4 ∧ N.N0.cb ≤ cb ∧ Fintype.card N.A2 ≤ 147 ∧ Fintype.card N.J ≤ 16 ∧
    Fintype.card N.P.Q' ≤ t ∧ 2 ^ 128 ≤ #N.N0.Th + 2 ^ 64
  /-- cov_draw gives Pack.OK.cov at this value -/
  e8 : N.P.e8 ≤ (1 + 1 / 2 ^ 10) * (N.N0.Θ / 65536) ^ t
theorem big4 : (65536).choose (2 * 1640 + 2 * 696 + 1) * 2 ^ 143 ≤
    (2 * 1640 + 3 * 696 - 1 - 696).choose (2 * 1640 + 696) * (2 ^ 31) ^ (696 + 1) := by
  simp only [← ClaimLayer.LayerProofs.ch_eq]; decide +kernel
theorem big1 : (65536).choose (1 * 1640 + 2 * 194 + 1) * 2 ^ 152 ≤
    (1 * 1640 + 3 * 194 - 1 - 194).choose (1 * 1640 + 194) * (2 ^ 63) ^ (194 + 1) := by
  simp only [← ClaimLayer.LayerProofs.ch_eq]; decide +kernel
theorem Eight.Sizes.errs {k1 k2} {N : Eight C F2 B K4 k1 k2} {μ rb t cb f z} (h : N.Sizes μ rb t cb) (hB : Fintype.card B = 2 ^ 16)
    (hK : Fintype.card C.K = 2 ^ 128) (hK' : Fintype.card K4 = 2 * f) (f0 : 0 < f) (r0 : 0 < rb)
    (big : (65536).choose (μ * 1640 + 2 * rb + 1) * 2 ^ z ≤ (μ * 1640 + 3 * rb - 1 - rb).choose (μ * 1640 + rb) * f ^ (rb + 1)) :
    N.e1 ≤ 1 / 2 ^ z ∧ (∀ {a b : ℕ}, a ≤ b → (a : ℝ) / Fintype.card C.K ≤ b / 2 ^ 128) ∧ N.N0.e3 ≤ 315 / 2 ^ 128 ∧
    N.N0.e4 ≤ 730 / 2 ^ 128 ∧ e7 N.N0 ≤ (1639 + 16 * rb : ℕ) / (2 ^ 128 - 2 ^ 64) := by
  obtain ⟨s0, s1, s2, s3⟩ := h.eq
  obtain ⟨u0, -, u2, -, u4, u5, -, u6⟩ := h.le
  have th : (2 ^ 128 - 2 ^ 64 : ℝ) ≤ #N.N0.Th := by rw [sub_le_iff_le_add]; exact_mod_cast u6
  have dv : ∀ {a b : ℕ}, a ≤ b → (a : ℝ) / Fintype.card C.K ≤ b / 2 ^ 128 := fun h => by
    rw [hK, Nat.cast_pow, Nat.cast_ofNat]; gcongr
  refine ⟨?_, dv, dv (b := 315) ?_, dv (b := 730) ?_, div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr ?_) (by norm_num) th⟩
  · rw [Eight.e1, s0, s1, s2, s3, hK', show (2 / ((2 * f : ℕ) : ℝ)) = 1 / f by push_cast; field_simp]
    exact frac_le _ _ _ _ z (Nat.choose_pos (by omega)) f0
      ((Nat.mul_le_mul_right _ (Nat.choose_le_choose _ ((card_le_univ _).trans_eq hB))).trans big)
  · exact Nat.mul_le_mul (show _ ≤ 5 by omega) (show _ ≤ 63 by rw [Fintype.card_fin]; omega)
  · exact Nat.mul_le_mul (show _ ≤ 5 by omega) (show _ ≤ 146 by omega)
  · have := Nat.mul_le_mul_right rb u5
    rw [s1, s2]; omega

open ApprovalProof Polynomial in
variable (C B) in
/-- The data of an approval at rowP: the plan, a circuit with blocks P and F, and how coins, messages and columns are read. -/
structure Signer where
  (E Gc Gs Cs Sp A K K' O : Type)
  [fE : Field E] [aB : Algebra E B] [aK : Algebra E C.K] [ch : CharP B 2] [tE : Fintype E] [tG : Fintype Gc] [nG : Nonempty Gc]
  [tS : Fintype Gs] [tC : Fintype Cs] [tP : Fintype Sp] [gA : AddCommGroup A] [tA : Fintype A] [tO : Fintype O]
  m : ℕ
  p : Plan E B C.K Gc Gs Cs Sp A rowP
  Z : Circ E C.K (Cs × Bool) Gc m
  P : Z.Block K (Fin m)
  F : Z.Block K' O
  Yf : C.Hd → C.Port → p.LayT m
  col : C.Sym → Col B (Fin rowP.η) (Fin p.nr) (Fin 8)
  w1 : C.Chal → p.Raw1
  w2 : C.Chal → Coin2 C.K (Fin rowP.s) (Fr B) (Fin 2)
  w3 : C.Chal → Plan.Raw3 rowP 4096
  mR : C.Msg → Fin rowP.η → B[X]
  my : C.Hd → C.Port → C.Chal → C.Msg → Cl (Fin 2) (Fr B) × Fin rowP.s → C.K
  mT : C.Hd → C.Port → C.Chal → C.Msg → Tail C.K (Fin rowP.s)
  mW : C.Hd → C.Port → C.Chal → C.Msg → C.Chal → C.Msg → Fin 8 → B[X]
  wit : (K → E) → (K' → E) → C.Wit
  μ : C.Hd → Fin m → O → C.K
  c : C.Port → Fin m → C.K
attribute [instance] Signer.fE Signer.aB Signer.aK Signer.tE Signer.tG Signer.nG Signer.tS Signer.tC Signer.tP Signer.gA Signer.tA
  Signer.tO
noncomputable def Signer.ap (A : Signer C B) : Ap C B C.K :=
  have := A.ch
  A.p.ap A.P A.F A.Yf A.col A.w1 A.w2 A.w3 A.mR A.my A.mT A.mW A.wit

namespace Kit
variable (R : Kit C) {R0 : Kit C} {Z : Sponge B C.K Cp} (Y : Bytes R0.sys Z) (r : NRow) (id : C.Ty)
/-- A payment: the seven-round protocol at one of the first two rows of rowsMain, axes of at most 64, 32, 1,081 points, up to 8 groups. -/
structure Pay (T : Tip C F2 B) (ρ : ClaimLayer.Row) : Prop where
  kind : R.kind id = .inl T.lf
  row : ρ ∈ ClaimLayer.rowsMain.take 2 ∧ ρ.t ≤ r.t ∧ ρ.μ * ρ.k₀ + 97 ≤ r.D ∧ T.er = r.e
  sizes : T.s = ρ.s ∧ T.dd = ρ.dd ∧ T.dl = 8 ∧ T.μ = ρ.μ ∧ T.k₀ = ρ.k₀ ∧ T.t = ρ.t ∧ T.As = ρ.As ∧ T.p = 15 ∧ T.e = 34
  τ : T.τ ≠ 0
  draw : Fintype.card (T.St × T.Pt) = 65536 ∧ ClaimLayer.Near T.draw (1 + 1 / 2 ^ 19)
  axes : ∀ hd q i, #((T.n hd q).D i) ≤ 1081 ∧ (T.n hd q).dg i ≤ ![315, 155, 5400] i
  coins : T.Coins (R.law id)
  ix : Set.InjOn T.ix (univ.map T.pt : Finset B) ∧ ∀ z, T.ix (T.pt z) < R.ℓ id
  par : R.ε id = εL ∧ R.b id = bL ∧ R.ℓ id ≤ 65536 ∧ #(R.slots id) ≤ 8
  /-- tables -/
  rows : ∀ hd q w, (T.n hd q).Wit w → R.Rel id hd q (T.wit hd w)
/-- An approval: the plain set, for c = P(k) + μ F(z). -/
structure Appr (A : Signer C B) : Prop where
  kind : R.kind id = .inl A.ap.lf
  ord : A.m ≤ 64 ∧ ∃ rk, A.Z.Ord rk
  coins : Unif (R.law id 0) A.w1 ∧ Unif (R.law id 1) A.w2 ∧ Unif (R.law id 2) A.w3
  par : R.ε id = εA ∧ R.ℓ id = 1024 ∧ #(R.slots id) ≤ 1
  /-- tables: Plan.Lays, which lays_closed gives for the specified closed forms -/
  lays : have := A.ch; A.p.Lays A.Yf (ApprovalProof.Circ.link A.P A.F A.μ A.c)
  rel : ∀ hd q k z, A.c q = A.P.fn k + ApprovalProof.full (A.μ hd) (A.F.fn z) → R.Rel id hd q (A.wit k z)
/-- What four and one share. -/
structure Nod (N : Eight C F2 B K4 (R.rd id).k1 (R.rd id).k2) (s : Shape) (sl : C.Sl → Fin N.N0.cb) : Prop where
  tr : N.N0.tr = Algebra.trace F2 B
  ev : ∀ cl c, R.ev cl c = N.ev cl
  ix : ∀ z, N.ix z < R.ℓ id
  par : R.ε id = s.ε ∧ R.b id = s.b ∧ R.ℓ id ≤ 65536 ∧ #(R.slots id) ≤ s.cb
  laid : ∀ hd, ∀ c ∈ R.slots id, Laid Y id R hd c (N.N hd) (sl c) (N.Γ hd c) fun Ω => R.emb id fun z => Ω z.1 z.2
structure Four (N : Eight C F2 B K4 (R.rd id).k1 (R.rd id).k2) : Prop extends R.Nod Y id N four N.sl where
  kind : R.kind id = .inr (N.nd (R.law id) (R.ε id))
  sizes : N.Sizes 2 696 32 4
  z : Function.Injective N.z
  pk : ∀ c b, b ∉ Set.range N.pi → N.N0.pk c b = 0
  coins : let law := R.law id
    Unif (law 0) N.c1 ∧ Unif (law 1) N.c2 ∧ (∀ i, 2 ≤ i → i ≤ 5 → Unif (law i) N.cK) ∧ Unif (law 6) N.c7 ∧ Unif (law 7) N.c8
structure Lone (N : One C B K1 (R.rd id).k1 (R.rd id).k2) : Prop extends R.Nod Y id N.toEight one fun _ => N.c0 where
  kind : R.kind id = .inr (N.nd (R.law id) (R.ε id))
  sizes : N.Sizes 1 194 23 1
  coins : let law := R.law id
    Unif (law 0) N.c1 ∧ Unif (law 1) N.d2 ∧ Unif (law 2) N.d3 ∧ Unif (law 3) N.cK ∧ Unif (law 4) N.d5 ∧ Unif (law 5) N.c8
variable (K4 K1) in
/-- The built kit. π is the declared weight; ap marks approvals; r holds the choices of the analysis. -/
structure Built (π : C.Ty → C.Hd → C.Sl → ℝ) (ap : C.Ty → Prop) : Prop where
  fields : Fintype.card B = 2 ^ 16 ∧ Fintype.card K4 = 2 ^ 32 ∧ Fintype.card K1 = 2 ^ 64 ∧ Fintype.card C.K = 2 ^ 128
  types : ∀ id, (¬ ap id ∧ ∃ (T : Tip C F2 B) (ρ : _), R.Pay r id T ρ) ∨ (ap id ∧ ∃ A : Signer C B, R.Appr id A) ∨
    (∃ N : Eight C F2 B K4 _ _, R.Four Y id N) ∨ ∃ N : One C B K1 _ _, R.Lone Y id N
  inj : (∀ id, Function.Injective (R.encLeaf id)) ∧ (∀ id k, Function.Injective (R.encNode id k)) ∧
    Function.Injective R.en ∧ ∀ id, Function.Injective (R.emb id)
  lk : 2 ^ 256 ≤ Fintype.card C.Link
  /-- native rules: weights, the cap, lists -/
  pi : R.Pi π r.a (32 / 33) (2 ^ 14)
  heads : ∀ id hd, ¬ R.leaf id → R.allowed id hd → ∑ s ∈ R.slots id, π id hd s ≤ 2 ^ 14 ∧ ∀ s ∈ R.slots id,
    (8 ≤ π id hd s ∧ ∃ j, R.leaf j ∧ ¬ ap j ∧ (R.types id hd s = [j] ∨ ∃ j', R.types id hd s = [j, j'] ∧ R.leaf j' ∧ ap j')) ∨
    (R.types id hd s = [] ∧ π id hd s = 0) ∨ ∃ j, R.types id hd s = [j] ∧ ¬ R.leaf j ∧ 9 ≤ π id hd s
  /-- the analysis: points of Read, the weight bound, work factors -/
  read : ∀ id hd s, (if ∃ j ∈ R.types id hd s, R.leaf j then r.dL else r.dN).Fits R id hd s ∧ Function.Injective (R.rl id hd s).z1 ∧
    Function.Injective (R.rl id hd s).z2 ∧ Function.Injective (R.rl id hd s).z3
  wd : ∀ id, ¬ R.leaf id → (R.rd id).k2 + 1 ≤ r.K
  wb : R.wb = r.wb ∧ r.W 64 ≤ R.W ∧ 0 < R.W'
variable {R Y r id} {π ap} (h : R.Built K4 K1 Y r π ap) (k : r.Holds)
include h k
theorem Built.pay {T : Tip C F2 B} {ρ} (p : R.Pay r id T ρ) : R.LeafOK id T ∧ T.lf.v ≤ r.D + 2 * r.e ∧
    1 + (T.lf.v : ℝ) / (T.lf.e + 1) ≤ r.wh := by
  obtain ⟨m, -, d, e⟩ := p.row
  have a : ρ ∈ ClaimLayer.rowsMain ∧ (ρ.b1 = 119500 ∧ ρ.b6 = 116000 ∧ ρ.b7 = 111500) ∧ ρ.ℓ = 65536 ∧ ρ.fb = 19 ∧ 0 < ρ.t ∧
      ρ.μ * ρ.k₀ + 97 + 2900 ≤ ρ.As := ⟨List.mem_of_mem_take m, by clear d p; revert ρ; decide⟩
  obtain ⟨e1, e2, e3⟩ := leaf_errors (Z := T.toSeven) a.2.1 p.axes
  obtain ⟨-, -, -, s1, s2, s3, s4, s5, s6⟩ := p.sizes
  have D : ClaimLayer.Delta (T.μ * T.k₀) T.p T.e = ρ.μ * ρ.k₀ + 97 := by rw [s1, s2, s5, s6]; rfl
  have v : T.lf.v ≤ r.D + 2 * r.e := by simp only [D, e]; omega
  have w : 1 + (T.lf.v : ℝ) / (T.lf.e + 1) ≤ r.wh := le_trans (by
    have : (T.lf.v : ℝ) ≤ r.D + 2 * r.e := by exact_mod_cast v
    rw [show T.lf.e = r.e from e]; gcongr) k.wb.2.2.2.2.1
  exact ⟨⟨p.kind, p.par.1 ▸ Seven.At.sound ⟨p.sizes, p.τ, a.2.2.1 ▸ p.draw.1, a.2.2.2.1 ▸ p.draw.2, e1, e2, e3⟩ (rowsMain_L.1 _ a.1)
    (ZMod.card 2) h.fields.1 h.fields.2.2.2, p.coins, s3 ▸ a.2.2.2.2.1, p.ix, by have := k.wb.2.2.1; omega,
    w.trans (h.wb.1 ▸ k.wb.2.2.2.2.2.1), p.rows⟩, v, w⟩
omit h in
theorem wh7 : 6.95 ≤ r.wh := by
  obtain ⟨-, d, e, -, w, -⟩ := k.wb
  have : (6593 : ℝ) ≤ r.D := by exact_mod_cast d
  have : (r.e : ℝ) ≤ 1450 := by exact_mod_cast e
  refine le_trans ?_ w
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]; linarith
theorem Built.appr {A : Signer C B} (p : R.Appr id A) : R.ApprOK id A.ap :=
  have := A.ch
  p.ord.2.elim fun _ o => A.p.apprOK _ _ _ _ _ _ _ _ _ _ _ _ o p.lays p.ord.1 (by decide) R id p.kind p.coins
    (p.par.1 ▸ A.p.errs_P.mono _ _ (by rintro (_ | _ | _) <;> exact le_rfl)) p.par.2.1.ge
    (ApprovalProof.wb_rows.1.trans ((wh7 k).trans (h.wb.1 ▸ k.wb.2.2.2.2.2.1))) p.rel
omit k in
theorem Built.four {N : Eight C F2 B K4 _ _} (p : R.Four Y id N) : EightOK R id Y N := by
  obtain ⟨a, dv, b, c, d⟩ := p.sizes.errs h.fields.1 h.fields.2.2.2 (f := 2 ^ 31) h.fields.2.1 (by norm_num) (by norm_num) big4
  obtain ⟨-, u1, u2, u3, -⟩ := p.sizes.le
  refine ⟨p.kind, h.inj.2.2.2 id, h.inj.2.2.1, ⟨⟨p.sizes.pack, p.sizes.eq.2.2.1.ge.trans' (by norm_num)⟩, p.z, p.pk, p.coins, ?_, ?_⟩,
    p.tr, p.ev, p.ix, p.laid⟩ <;> rw [p.par.1]
  · exact ⟨a, dv le_rfl, b, c, dv (b := 488) (by omega), dv (b := 12) (Nat.mul_le_mul (show _ ≤ 4 by omega) (show _ ≤ 3 by omega)),
      d.trans (by norm_num [LoggedLedger.four]), p.sizes.e8.trans (by rw [p.sizes.eq.2.2.2]; norm_num [LoggedLedger.four])⟩
  · intro i; simp only [LoggedLedger.four]; split <;> positivity
omit k in
theorem Built.one {N : One C B K1 _ _} (p : R.Lone Y id N) : OneOK R id Y N := by
  obtain ⟨a, dv, b, c, d⟩ := p.sizes.errs h.fields.1 h.fields.2.2.2 (f := 2 ^ 63) h.fields.2.2.1 (by norm_num) (by norm_num) big1
  obtain ⟨-, u1, -⟩ := p.sizes.le
  refine ⟨p.kind, h.inj.2.2.2 id, h.inj.2.2.1, ⟨⟨p.sizes.pack, p.sizes.eq.2.2.1.ge.trans' (by norm_num)⟩, p.coins, ?_, ?_⟩,
    p.tr, p.ev, p.ix, p.laid⟩ <;> rw [p.par.1]
  · exact ⟨a, dv le_rfl, b, c, max_le (dv (b := 4744) (by omega)) (d.trans (by norm_num [LoggedLedger.one])),
      p.sizes.e8.trans (by rw [p.sizes.eq.2.2.2]; norm_num [LoggedLedger.one])⟩
  · intro i; simp only [LoggedLedger.one]; split <;> positivity
theorem Built.ok : R.OK := by
  have o : ∀ id hd s, ∃ d : Rd, d.OK ∧ d.Fits R id hd s := fun id hd s => ⟨_, by split_ifs; exacts [k.rd.1, k.rd.2], (h.read id hd s).1⟩
  refine ⟨fun id => ?_, h.inj.1, h.inj.2.1, h.inj.2.2.2, (map_ofNat (algebraMap F2 C.K) 2).symm.trans (map_zero _), fun id hd s => ?_,
    fun id hd s => ?_, h.pi.wt, (k.W0 _).trans_le h.wb.2.1, h.wb.2.2⟩
  · rcases h.types id with ⟨-, _, _, p⟩ | ⟨-, _, p⟩ | ⟨_, p⟩ | ⟨_, p⟩
    exacts [(h.pay k p).1.ty, (h.appr k p).ty, (h.four p).ty, (h.one p).ty]
  · obtain ⟨d, ⟨⟨x1, x2, x3⟩, -⟩, -, l1, l2, l3⟩ := o id hd s
    obtain ⟨-, z1, z2, z3⟩ := h.read id hd s
    exact ⟨z1, z2, z3, l1 ▸ Nat.le_mul_of_pos_left _ (by omega), l2 ▸ Nat.le_mul_of_pos_left _ (by omega),
      l3 ▸ Nat.le_mul_of_pos_left _ (by omega)⟩
  · obtain ⟨d, ⟨-, -, x⟩, e, -⟩ := o id hd s
    rw [e]; exact x
theorem Built.sized : R.Sized r π ap := by
  refine ⟨h.pi, h.wb.1.le, h.wb.2.1, h.fields.2.2.2.ge, h.lk, fun id l => ?_, fun id n => ?_, fun id hd n al => ?_⟩
  · rcases h.types id with ⟨a, _, _, p⟩ | ⟨a, _, p⟩ | ⟨_, p⟩ | ⟨_, p⟩
    · simp only [if_neg a, p.kind, Sum.elim_inl, p.par.1, p.par.2.1]
      exact ⟨p.sizes.2.2.2.2.2.1.trans_le p.row.2.1, (h.pay k p).2.2, (h.pay k p).2.1, rfl, p.par.2.2.2, p.par.2.2.1,
        fun _ _ => ⟨le_rfl, le_rfl⟩⟩
    · simp only [if_pos a, p.kind, Sum.elim_inl, p.par.1]
      exact ⟨(by decide : 37 ≤ 40).trans k.wb.2.2.2.1, ApprovalProof.wb_rows.1.trans (wh7 k), (by decide : 101 ≤ 128), rfl, p.par.2.2,
        p.par.2.1.le, fun _ _ => ⟨le_rfl, Nat.zero_le _⟩⟩
    all_goals exact absurd l (by rw [leaf, p.kind]; simp)
  · rcases h.types id with ⟨-, _, _, p⟩ | ⟨-, _, p⟩ | ⟨_, p⟩ | ⟨_, p⟩
    · exact absurd (by rw [leaf, p.kind]; rfl) n
    · exact absurd (by rw [leaf, p.kind]; rfl) n
    all_goals
      obtain ⟨u0, -, -, -, -, -, u2, -⟩ := p.sizes.le
      have u1 := h.wd id n
      refine ⟨?_, p.par.2.2.1, by omega, _, by simp, ?_, p.par.2.2.2, fun _ _ => ⟨p.par.1.le _, p.par.2.1.ge _⟩⟩ <;>
        simp only [p.kind, Sum.elim_inr]
      exacts [by omega, rfl]
  · refine (h.heads id hd n al).imp_right fun x s hs => ?_
    have f := (h.read id hd s).1
    rcases x s hs with ⟨a, j, l, b, e⟩ | e
    · exact .inl ⟨a, by rwa [if_pos ⟨j, by rcases e with e | ⟨_, e, -⟩ <;> simp [e], l⟩] at f, j, l, b, e⟩
    · exact .inr ⟨by rwa [if_neg (by rcases e with e | ⟨j, e⟩ <;> simp [e])] at f, e⟩
end Kit
end LoggedLedger
