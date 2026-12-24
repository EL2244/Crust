import Proof.Sharp.DeriveBytes
import Proof.Sharp.Numbers
import Proof.Twin.Bytes

/-! # The claims that rest on Stepanov's bounds -/
namespace HashToGroup.Claim
open Standards Sp800186 HashToGroup.Game
open Sec1 (clog2)
open HashToGroup.Proof (Consts ConstsFourth k384 k521)

variable {p : ℕ} [NeZero p] [GF.OddPrime p] (E : Weierstrass (GF p)) [Admissible E] {L : ℕ}

open Classical in
private theorem success_eq {E : Weierstrass (GF p)} [E.Smooth] {C : HashToGroup.Proof.Curve} (T : Twin E C) (k : ConstsFourth C)
    (h2 : IsSquare k.sqrt2) (P : E.Point) : success (FourthRoot.TRY E P.1)
      = (Finset.card {c | (k.sampleFourth (T.ψ P) c).isSome} : ℝ) / (2 * C.p) := by
  rw [success_congr (T.φ.toEquiv.prodCongr (Equiv.refl Bool)) (a' := k.sampleFourth (T.ψ P)) fun ⟨s, bit⟩ => by
    rw [← Option.isSome_map (f := T.φ₂), T.fourthRoot_TRY_eq k h2]; rfl]
  simp [mul_comm]

private theorem n384 : HashToGroup.Proof.P384.n = P384.n := by decide +kernel
private theorem n521 : HashToGroup.Proof.P521.n = P521.n := by decide +kernel

/-! ## The distance, with a bound on character sums -/

/-- Stepanov's bound for a polynomial that is not a constant times a square. -/
theorem character_sum {q : ℕ} [Fact q.Prime] (hq : q ≠ 2) (f : Polynomial (ZMod q))
    (hf : ∀ c r, f ≠ Polynomial.C c * r ^ 2) :
    |((∑ x, quadraticChar (ZMod q) (f.eval x) : ℤ) : ℝ)| ≤ 6 * (f.natDegree + 1) * √q :=
  HashToGroup.Proof.Stepanov.abs_sum_chi_le hq fun ⟨c, r, e⟩ => hf c r e

/-- The points with x ≠ X0, by which of W₁ = (x − X0)/ETA and W₂ = ETA/(X1 − x) are squares. -/
theorem classes :
    let κ : ℤ := ∑ x, quadraticChar (GF p) ((x - X0 E) * (X1 E - x) * g E x)
    let size (a b : Bool) : ℤ := {P | E.OnCurve (some P) ∧ P.1 ≠ X0 E ∧
      IS_SQUARE ((P.1 - X0 E) / ETA E) = a ∧ IS_SQUARE (ETA E / (X1 E - P.1)) = b}.ncard
    4 * size true true = p - 3 + τ E + κ ∧ 4 * size false false = p + 1 - 3 * τ E + κ ∧
      4 * size true false = p - 3 - τ E - κ ∧ 4 * size false true = p - 3 - τ E - κ ∧
      |(κ : ℝ)| ≤ 36 * √p := by
  intro κ size
  let k : Consts (curve E) := .byRule _
  let T := twin E
  have hκ : κ = k.crossSum := Fintype.sum_equiv T.φ.toEquiv _ _ fun x => by
    have χ (a : GF p) : quadraticChar (GF p) a = quadraticChar _ (T.φ a) := by
      simp only [quadraticChar_apply, quadraticCharFun, map_eq_zero, ← T.isSquare_iff]
    rw [χ]; simp [T.φ_X0 k, T.φ_X1 k]
  have hs (a b : Bool) : size a b = (k.signClass (if a then 1 else -1) (if b then 1 else -1)).card := by
    have sg {u : (curve E).F} (hu : u ≠ 0) (a : Bool) :
        decide (IsSquare u) = a ↔ quadraticChar _ u = if a then 1 else -1 := by
      cases a <;> simp [-quadraticChar_apply, quadraticChar_one_iff_isSquare hu, quadraticChar_neg_one_iff_not_isSquare]
    have key (x y h) : (x ≠ X0 E ∧ IS_SQUARE ((x - X0 E) / ETA E) = a ∧ IS_SQUARE (ETA E / (X1 E - x)) = b) ↔
        T.ψ ⟨some (x, y), h⟩ ∈ k.signClass (if a then 1 else -1) (if b then 1 else -1) := by
      have h1 : k.x1 - T.φ x ≠ 0 := sub_ne_zero.2 (T.xOf_ψ x y h ▸ k.x_ne_x1 (T.ψ_ne_zero _ h)).symm
      refine Iff.trans ?_ Finset.mem_filter.symm
      simp only [Consts.signDirect, Consts.signOther, Finset.mem_univ, true_and,
        T.ψ_ne_zero, ne_eq, not_false_iff, T.xOf_ψ, T.eq_iff x, T.IS_SQUARE_eq, map_div₀, map_sub, T.φ_X0 k,
        T.φ_X1 k, T.φ_ETA k, k.isSquare_direct, k.isSquare_other, sg h1]
      exact and_congr_right fun h0 => by rw [sg (sub_ne_zero.2 h0)]
    rw [← Set.ncard_coe_finset]
    refine congrArg _ (Set.ncard_congr (fun P h => T.ψ ⟨some P, h.1⟩) (fun P h => (key _ _ _).1 h.2)
      (fun P Q _ _ e => Option.some.inj (congrArg Subtype.val (T.ψ.injective e))) fun R hR => ?_)
    obtain ⟨⟨_ | ⟨x, y⟩, h⟩, rfl⟩ := T.ψ.surjective R
    · exact absurd (T.ψ_none h) (Finset.mem_filter.1 hR).2.1
    · exact ⟨(x, y), ⟨h, (key x y h).2 hR⟩, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := k.card_signClasses
  simp only [hs, hκ, ← T.trace_eq]
  exact ⟨h1, h2, h3, h4, k.abs_crossSum_le⟩

/-- The distance is |τ|/4p up to 25/p, in both directions. -/
theorem bias_onPairs_sharp : |bias (onPairs E) - |(τ E : ℝ)| / (4 * p)| ≤ 25 / p := by
  rw [(twin E).bias_onPairs (.byRule _), ← (twin E).trace_eq, Consts.tv_mapMixed]
  exact Consts.abs_tv_mapCore_sub_le _

/-- What reading bytes can add or take away. -/
theorem bias_onBytes_sharp (hL : clog2 p ≤ 8 * L) :
    |bias (onBytes E L) - bias (onPairs E)| ≤ 2 * (1 - p / 2 ^ clog2 p) := by
  let _ : (curve E).Layout := ⟨L, hL⟩
  rw [(twin E).bias_onPairs (.byRule _), (twin E).bias_onBytes (L := L) rfl (.byRule _)]
  exact (HashToGroup.Proof.abs_tv_fromBytes_sub_le _).trans_eq (by rw [← HashToGroup.Proof.one_sub_eq]; rfl)

theorem bias_numbers_sharp :
    bias (onBytes E384 48) ∈ Set.Icc (2 ^ (-196.177 : ℝ)) (2 ^ (-196.176 : ℝ)) ∧
    bias (onBytes E521 66) ∈ Set.Icc (2 ^ (-264.494 : ℝ)) (2 ^ (-264.493 : ℝ)) := by
  rw [twin384.bias_onBytes (L := 48) rfl k384.toConsts, twin521.bias_onBytes (L := 66) rfl k521.toConsts,
    ← HashToGroup.Proof.tv_derive, ← HashToGroup.Proof.tv_derive]
  exact ⟨HashToGroup.Proof.tv_derive_sharp_384, HashToGroup.Proof.tv_derive_sharp_521⟩

/-! ## The fourth-root map, with bounds on character sums -/
namespace FourthRoot
open HashToGroup.FourthRoot

theorem bias_onPairs (h16 : p % 16 = 15) :
    bias (FourthRoot.onPairs E) ≤ √2 / √p + 2200 / p := by
  let k := ConstsFourth.byRule (curve E) h16
  rw [(twin E).bias_fourthRoot k (HashToGroup.Proof.isSquare_root (Admissible.p_mod E) _)]
  exact k.tv_mapFourth_le_sqrt_two

theorem bias_numbers :
    bias (FourthRoot.onBytes E384 48) ≤ 2 ^ (-191.499 : ℝ) ∧ bias (FourthRoot.onBytes E521 66) ≤ 2 ^ (-259.999 : ℝ) :=
  ⟨(twin384.bias_fourthRoot_onBytes (L := 48) rfl _ isSquare_sqrt2_384).trans_le
      HashToGroup.Proof.tv_bytesFourth_sharp_384,
   (twin521.bias_fourthRoot_onBytes (L := 66) rfl _ isSquare_sqrt2_521).trans_le
      HashToGroup.Proof.tv_bytesFourth_sharp_521⟩

theorem onto (h16 : p % 16 = 15) (hp : 2 ^ 19 ≤ p) (hL : clog2 p ≤ 8 * L) :
    Function.Surjective (FourthRoot.onPairs E) ∧ Function.Surjective (FourthRoot.onBytes E L) := by
  let _ : (curve E).Layout := ⟨L, hL⟩
  let k := ConstsFourth.byRule (curve E) h16
  have h2 : IsSquare k.sqrt2 := HashToGroup.Proof.isSquare_root (Admissible.p_mod E) _
  constructor <;> intro P <;> obtain ⟨uv, e⟩ := k.mapFourth_surjective hp ((twin E).ψ P)
  · obtain ⟨uv, rfl⟩ := (twin E).φ₂.surjective uv
    exact ⟨uv, (twin E).ψ.injective (((twin E).ψ_fourthRoot k h2 uv).trans e)⟩
  · obtain ⟨X, hX⟩ := (inputEquiv _).surjective (HashToGroup.Proof.join (HashToGroup.Proof.encode (uv, 0, 0)))
    refine ⟨X, (twin E).ψ.injective (((twin E).ψ_fourthRoot_onBytes k h2 X).trans ?_)⟩
    rw [hX, HashToGroup.Proof.deriveFourth, HashToGroup.Proof.halves_join, HashToGroup.Proof.fromBytes_encode, e]

/-- Every point has p + O(√p) preimages and a try succeeds with probability 1/2 + O(1/√p), the identity included. -/
theorem count_bounds (h16 : p % 16 = 15) (P : E.Point) :
    |(preimages (FourthRoot.onPairs E) P : ℝ) - p| ≤ 520 * √p + 479 ∧
      |success (FourthRoot.TRY E P.1) - 1 / 2| ≤ 260 / √p + 64 / p := by
  let k := ConstsFourth.byRule (curve E) h16
  have h2 : IsSquare k.sqrt2 := HashToGroup.Proof.isSquare_root (Admissible.p_mod E) _
  rw [success_eq (twin E) k h2, preimages_congr _ (twin E).ψ.toEquiv ((twin E).ψ_fourthRoot k h2)]
  exact ⟨k.abs_fibre_mapFourth_sub_le _, k.abs_success_sub_le _⟩

theorem pointwise_384 (P : E384.Point) :
    |(preimages (FourthRoot.onPairs E384) P : ℝ) / P384.p ^ 2 * P384.n - 1| ≤ 1 / 2 ^ 182 ∧
      |success (FourthRoot.TRY E384 P.1) - 1 / 2| ≤ 1 / 2 ^ 183 := by
  rw [success_eq twin384 k384 isSquare_sqrt2_384,
    preimages_congr _ twin384.ψ.toEquiv (twin384.ψ_fourthRoot k384 isSquare_sqrt2_384),
    ← congrArg (Nat.cast (R := ℝ)) twin384.p_eq, ← n384]
  exact ⟨HashToGroup.Proof.pointwiseR_384 _, HashToGroup.Proof.successR_384 _⟩

theorem pointwise_521 (P : E521.Point) :
    |(preimages (FourthRoot.onPairs E521) P : ℝ) / P521.p ^ 2 * P521.n - 1| ≤ 1 / 2 ^ 251 ∧
      |success (FourthRoot.TRY E521 P.1) - 1 / 2| ≤ 1 / 2 ^ 252 := by
  rw [success_eq twin521 k521 isSquare_sqrt2_521,
    preimages_congr _ twin521.ψ.toEquiv (twin521.ψ_fourthRoot k521 isSquare_sqrt2_521),
    ← congrArg (Nat.cast (R := ℝ)) twin521.p_eq, ← n521]
  exact ⟨HashToGroup.Proof.pointwiseR_521 _, HashToGroup.Proof.successR_521 _⟩

theorem invert_numbers :
    inverseBias (fun P : E384.Point => FourthRoot.INVERT E384 48 256 P.1) ≤ 2 ^ (-191.499 : ℝ) ∧
    inverseBias (fun P : E521.Point => FourthRoot.INVERT E521 66 320 P.1) ≤ 2 ^ (-259.999 : ℝ) :=
  ⟨(twin384.inverseBias_fourthRoot_INVERT (L := 48) rfl _ isSquare_sqrt2_384 _).trans_le HashToGroup.Proof.simulatorR_384,
   (twin521.inverseBias_fourthRoot_INVERT (L := 66) rfl _ isSquare_sqrt2_521 _).trans_le HashToGroup.Proof.simulatorR_521⟩

theorem indifferentiable (M : Type) [DecidableEq M] :
    Indifferentiable (M := M) (FourthRoot.onBytes E384 48)
      (samplerSim fun P coins => (FourthRoot.INVERT E384 48 256 P.1 coins).getD 0) (2 ^ (-191.499 : ℝ)) ∧
    Indifferentiable (M := M) (FourthRoot.onBytes E521 66)
      (samplerSim fun P coins => (FourthRoot.INVERT E521 66 320 P.1 coins).getD 0) (2 ^ (-259.999 : ℝ)) :=
  ⟨indifferentiable_of_sampler _ _ ((twin384.fourthRoot_jointDist_eq (L := 48) rfl _ isSquare_sqrt2_384 256).trans_le
      HashToGroup.Proof.jointDistFourth_384),
   indifferentiable_of_sampler _ _ ((twin521.fourthRoot_jointDist_eq (L := 66) rfl _ isSquare_sqrt2_521 320).trans_le
      HashToGroup.Proof.jointDistFourth_521)⟩

end FourthRoot
end HashToGroup.Claim
