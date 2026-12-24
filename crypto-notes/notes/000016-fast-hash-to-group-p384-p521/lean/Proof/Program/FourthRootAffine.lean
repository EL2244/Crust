import Proof.Program.FourthRoot
import Proof.Program.InPower
/-! # fourth_root.c: the affine form with the inversion inside the power -/
namespace HashToGroup.Program
open Standards Sp800186 HashToGroup HashToGroup.FourthRoot HashToGroup.InPower
open Rfc9380 (CMOV)

variable {p : ℕ} [NeZero p] [GF.OddPrime p] {E : Weierstrass (GF p)} {L : ℕ} {w : Which} {S : Sem E L w}

variable (E) in
/-- The constants of the affine form. -/
structure FA (w : Which) (κ : Cst → GF p) (σ : GF p := CNEG 1 (w.pick false true)) : Prop extends FR E w κ,
    Constants E.b (FourthRoot.B E) (K E) (ETA E) (X0 E) (X1 E) σ (κ .FR_KP) SQRT2 (κ .FA_X0) (κ .FA_X1) (κ .FA_ETA)
      (κ .FA_W2) (κ .FA_W3) (κ .FA_MP) (κ .FA_MM) (σ * κ .FA_IP) (-(σ * κ .FA_IM)) where
  eta3 : κ .FA_ETA3 = ETA E ^ 3
  h2 : ETA E * κ .FA_H2 = 3 * X0 E
  h1 : ETA E ^ 2 * κ .FA_H1 = 3 * X0 E ^ 2 - 3
  h0 : ETA E ^ 3 * (κ .FA_H1 * κ .FA_H2 + κ .FA_H0) = X0 E ^ 3 - 3 * X0 E + E.b

theorem fa384 : FA E384 .p384 κ384 := by refine ⟨fr384, by constructor <;> decide +kernel, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem fa521 : FA E521 .p521 κ521 := by refine ⟨fr521, by constructor <;> decide +kernel, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 4096 in
theorem fourth_root_inverse_in_power [Admissible E] (hp : p % 16 = 15) (C : FA E w S.κ) {a b x y}
    (h : S.D .fourth_root_inverse_in_power [a, b] [x, y]) :
    (x.f, y.f) = (ALMOST E (half a.b, half b.b)).getD (0, 0) := by
  prog S.common h [S.prims, nonzero, triple, pow_m7d8, is_root, cneg]
  have hG : (ρ 13).f = (ρ 11).f * (ρ 4).f * ETA E ^ 3 := by rw [h13, h12, C.eta3]
  have st : Start E (half (ρ 0).b, half (ρ 1).b) (ρ 2).f (ρ 4).f (ρ 13).f := by
    refine ⟨h2, h3 ▸ h4, ?_⟩
    rw [hG, h11, h10, h9, h8, h7, h6, h5, g, numeral]
    linear_combination (ρ 4).f ^ 2 * (C.h0 + ETA E * (ρ 2).f ^ 2 * C.h1 + ETA E ^ 2 * (ρ 2).f ^ 4 * C.h2)
  have hx : (ρ 38).f = (ρ 2).f ^ 2 + S.κ .FA_X0 := by rw [h38, h5]
  have hN : (ρ 52).f = S.κ .FA_X1 * (ρ 2).f ^ 2 - S.κ .FA_ETA := by rw [h52, h51, h5, mul_comm]
  obtain ⟨σ, hσ⟩ : ∃ σ : GF p, σ = CNEG 1 (w.pick false true) := ⟨_, rfl⟩
  have sign (t : GF p) : CNEG t (w.pick false true) = σ * t := by rw [hσ, ← cneg_mul, one_mul]
  have K' := hσ ▸ C.toConstants
  rw [sign] at h53 h87
  clear h h2 h3 h4 h11 h13 h38 h52
  simp only [S.one, S.zero, C.k, small, Nat.cast_ofNat, numeral] at *
  -- the terms before the power
  obtain ⟨q, p0, p1, dp, m0, m1, dm⟩ : (ρ 37).f = q₀ E (ρ 13).f ∧ (ρ 42).f = hp0 (S.κ .FA_W2) (ρ 13).f (ρ 38).f ∧
      (ρ 45).f = hp1 (ρ 13).f (ρ 38).f ∧ (ρ 50).f = Dp (S.κ .FA_W2) (ρ 13).f (ρ 38).f ∧
      (ρ 60).f = hm0 (K E) σ (ρ 13).f ((ρ 2).f ^ 2) (ρ 52).f ∧ (ρ 64).f = hm1 σ (ρ 13).f ((ρ 2).f ^ 2) (ρ 52).f ∧
      (ρ 74).f = Dm (K E) σ (ρ 13).f ((ρ 2).f ^ 2) (ρ 52).f (ρ 2).f := by
    clear hG hx hN hσ sign
    simp only [*, q₀, Dp, Dm, hp0, hp1, hm0, hm1, n, numeral]
    and_intros <;> first | trivial | ring
  obtain ⟨r, hr⟩ : ∃ r, r = ((ρ 13).f * q₀ E (ρ 13).f ^ 2) ^ ((p - 7) / 8) * (ρ 13).f * q₀ E (ρ 13).f := ⟨_, rfl⟩
  have R := C.root hr
  have P := branch_p (r := r) hp st C.toFactor hσ K' hG hx hN rfl
  have M := branch_m (r := r) hp st C.toFactor hσ K' hG hx hN rfl
  rw [← dp, ← dm, ← h75] at P M
  by_cases hd : (ρ 75).f = 0
  · have : ALMOST E (half (ρ 0).b, half (ρ 1).b) = none := by
      generalize decide (_ = (ρ 13).f) = sq at R
      cases sq
      exacts [(M R).1 hd, (P R).1 hd]
    have i : (ρ 123).f = 0 := by rw [h123, h119, h117, h92, hd]; ring
    simp only [this, h165, h164, h163, h162, h160, h159, h158, h157, h156, h155, h154, h152, h151, h150, h149, i]
    simp
  obtain ⟨e, i⟩ := power (by omega) hd (q := q₀ E (ρ 13).f) (by rw [h80, h79, h78, h77, h76, q])
    (by rw [h82, h81, h77, h76, q]) h83
  rw [← hr] at e
  have z : (ρ 85).f = r ^ 2 * q₀ E (ρ 13).f := by rw [h85, h84, e, q]; ring
  rw [← z, ← h86] at R
  rw [← z, sign, ← h87, ← h88, h75] at P M
  have i : (ρ 92).f * (ρ 13).f * ((ρ 50).f * (ρ 74).f) = σ * (ρ 88).f := by
    rw [h92, h91, h90, h89, h77, h76, q, ← h75, i, h88, h87, z, e]
    linear_combination -(r ^ 2 * q₀ E (ρ 13).f) * K'.hσ
  have y : (ρ 94).f = CNEG r (odd (ρ 2).f) * q₀ E (ρ 13).f := by rw [h94, h93, h84, e, q, cneg_mul]
  have fin : ((ρ 160).f, (ρ 165).f) =
      finish (ρ 88).f (ρ 123).f ((ρ 136).f * (ρ 142).f) (ρ 113).f (ρ 146).f ((ρ 135).f * (ρ 138).f) := by
    simp only [finish, h165, h164, h163, h162, h161, h160, h159, h158, h157, h156, h155, h154, h153, h152, h151, h150,
      h149, h148, h147]
  rw [fin]
  rw [sign, ← h87, ← h88] at R
  clear fin hσ hG hx hN z e hr h37 h42 h45 h50 h60 h64 h74 h88 h92 h94 dp dm
  cases sq : (ρ 86).m <;> rw [sq] at R
  · rw [(M R).2 _ i, Option.getD_some]
    clear h86 i
    simp only [*, CMOV, if_true]
    congr 1 <;> ring
  · rw [(P R).2 _ i, Option.getD_some]
    clear h86 i
    simp only [*, CMOV, reduceCtorEq, if_false]
    congr 1 <;> ring

/-- Outside the exceptional set, it is the point of the fourth-root map. -/
theorem almost_eq_MAP [Admissible E] (hp : p % 16 = 15) {uv} (h : ALMOST E uv ≠ none) : ALMOST E uv = affine (MAP E uv) := by
  have t := Claim.FourthRoot.total E hp uv
  simp only [ALMOST] at h ⊢
  generalize points E _ = P at t h ⊢
  split at h
  · exact absurd rfl h
  · rw [if_neg ‹_›, t.1.affine_eq, t.2.1.affine_eq, t.2.2.1.affine_eq]; rfl

end HashToGroup.Program
