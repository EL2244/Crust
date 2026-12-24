import Proof.Weil.Twisted
import Proof.Weil.Vanish
import Proof.Weil.Power
import Proof.Weil.Statement
import NistP.Spec.Count
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Ring.Finite

/-! # The bound on mixed character sums -/
namespace HashToGroup.Proof.Weil
open NistP WeierstrassCurve

theorem group_sum {α β : Type*} {s : Set α} (hs : s.Finite) (T : Finset β) (t : α → β) (ht : ∀ a ∈ s, t a ∈ T)
    (Ψ : β → ℂ) (F : α → ℤ) :
    ∑ᶠ a ∈ s, Ψ (t a) * (F a : ℂ) = ∑ b ∈ T, Ψ b * ((∑ᶠ a ∈ {a ∈ s | t a = b}, F a : ℤ) : ℂ) := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ hs,
    ← Finset.sum_fiberwise_of_maps_to (g := t) (t := T) (fun a ha => ht a (hs.mem_toFinset.1 ha))]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hf : {a ∈ s | t a = b}.Finite := hs.subset fun _ h => h.1
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr ?_ fun a ha => ?_
  · ext a; simp
  · rw [(hf.mem_toFinset.1 ha).2]

namespace Data
variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] [DecidableEq K] [IsAlgClosed K] (d : Data K p)

theorem bound (Ψ : d.P → ℂ) (h0 : Ψ 0 = 1)
    (hadd : ∀ P Q, d.fr P = P → d.fr Q = Q → Ψ (P + Q) = Ψ P * Ψ Q) (hn : ∀ P, ‖Ψ P‖ ≤ 1) :
    ‖∑ᶠ P ∈ fix d.fr 1, Ψ P * (chi p (d.xf P) : ℂ)‖ ≤ 2 * √(p : ℝ) := by
  classical
  have hfin : ∀ k, 0 < k → (fix d.fr k).Finite := fun k hk => d.fix_finite hk
  set w : Multiset d.P → ℂ := fun D => Ψ D.sum * (d.chiD D : ℂ) with hw
  have hwm : ∀ D E, D.map d.fr = D → E.map d.fr = E → w (D + E) = w D * w E := by
    intro D E hD hE
    simp only [hw, Multiset.sum_add, hadd _ _ (d.sum_fixed hD) (d.sum_fixed hE), d.chiD_add hD hE]
    push_cast; ring
  set T1 := (hfin 1 one_pos).toFinset
  have hT1 : ∀ D : Multiset d.P, D.map d.fr = D → D.sum ∈ T1 := fun D hD =>
    (hfin 1 one_pos).mem_toFinset.2 (d.sum_fixed hD)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  choose C hC using d.twisted
  have key := bound_of_newton (fun n => ∑ᶠ D ∈ stab d.fr n, w D)
    (fun k => ∑ᶠ x ∈ fix d.fr k, w (orb d.fr k x)) ?_ ?_
    (fun n => newton d.fr_injective hfin w hwm n) (√(p : ℝ)) (∑ σ ∈ T1, (C σ : ℝ)) (Real.sqrt_pos.2 hp0) ?_
  · convert key using 5 with P
    simp [hw, orb, chiD]
  · have : stab d.fr 0 = {0} := by
      ext D; simp only [stab, Set.mem_setOf_eq, Multiset.card_eq_zero, Set.mem_singleton_iff]
      exact ⟨fun h => h.2, fun h => by simp [h]⟩
    simp [this, hw, h0, d.chiD_zero]
  · intro n hn3
    simp only [hw]
    rw [group_sum (stab_finite d.fr_injective hfin n) T1 Multiset.sum (fun D hD => hT1 D hD.1) Ψ d.chiD]
    exact Finset.sum_eq_zero fun σ _ => by rw [d.vanish hn3 σ]; simp
  · intro j hj
    simp only [hw]
    rw [group_sum (hfin (2 * j) (by omega)) T1 (fun P => (orb d.fr (2 * j) P).sum)
      (fun P hP => hT1 _ (orb_stable hP).1) Ψ (fun P => d.chiD (orb d.fr (2 * j) P)), Real.sq_sqrt hp0.le,
      Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    rw [norm_mul, Complex.norm_intCast]
    have h1 := hC σ j hj
    have h2 : |((∑ᶠ P ∈ {P ∈ fix d.fr (2 * j) | (orb d.fr (2 * j) P).sum = σ},
        d.chiD (orb d.fr (2 * j) P) : ℤ) : ℝ)| ≤ (C σ : ℝ) * (p : ℝ) ^ j := by exact_mod_cast h1
    calc _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (hn σ) (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h2

end Data

section Transfer
variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]

theorem chi_algebraMap (hp : p ≠ 2) (z : ZMod p) :
    chi p (algebraMap (ZMod p) K z) = quadraticChar (ZMod p) z := by
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  unfold chi
  by_cases hz : z = 0
  · simp [hz]
  · rw [if_neg (by simpa using hz), quadraticChar_eq_pow_of_char_ne_two hc hz, ZMod.card, ← map_pow]
    by_cases h1 : z ^ (p / 2) = 1
    · rw [if_pos h1, if_pos (by rw [h1, map_one])]
    · rw [if_neg h1, if_neg (fun h => h1 ((algebraMap (ZMod p) K).injective (by rw [h, map_one])))]

end Transfer

/-- The bound for a short Weierstrass curve over a prime field whose cubic has no root. -/
theorem charSum_le {p : ℕ} [Fact p.Prime] (hp : 3 < p) {a b : ZMod p} (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hr : ∀ x : ZMod p, x ^ 3 + a * x + b ≠ 0) [Fintype (Pt a b)] (c : ZMod p) (ψ : AddChar (Pt a b) ℂ) :
    ‖∑ P : Pt a b, (xchi c P : ℂ) * ψ P‖ ≤ 2 * √(p : ℝ) + 1 := by
  classical
  let K := AlgebraicClosure (ZMod p)
  let φ := algebraMap (ZMod p) K
  haveI : CharP K p := charP_of_injective_algebraMap φ.injective p
  have hφ : ∀ z : ZMod p, φ z ^ p = φ z := fun z => by rw [← map_pow, ZMod.pow_card]
  let d : Data K p :=
    { a := φ a, b := φ b, c := φ c, three_lt := hp, ha := hφ a, hb := hφ b, hc := hφ c
      disc := by
        intro h; apply hd; apply φ.injective; simpa [map_ofNat] using h
      noroot := by
        intro x hx h
        obtain ⟨z, rfl⟩ := mem_range_of_pow (p := p) hx
        apply hr z; apply φ.injective; simpa using h }
  let ι : Pt a b → d.P := mapFun φ rfl rfl
  have hι : Function.Injective ι := mapFun_injective _ _ _
  have hrange : Set.range ι = fix d.fr 1 := by
    ext Q
    constructor
    · rintro ⟨P, rfl⟩
      cases P with
      | zero => rfl
      | some x y h =>
        have h1 : IsAff (ι (.some x y h)) (φ x) (φ y) := isAff_mapFun φ rfl rfl ⟨h, rfl⟩
        have h2 := d.isAff_iterate h1 1
        rw [pow_one, hφ, hφ] at h2
        exact h2.point_eq h1
    · intro hQ
      cases Q with
      | zero => exact ⟨0, rfl⟩
      | some x y h =>
        have h1 : IsAff (Affine.Point.some x y h : d.P) x y := ⟨h, rfl⟩
        have h2 := d.isAff_iterate h1 1
        have hQ' : d.fr^[1] (Affine.Point.some x y h) = .some x y h := hQ
        rw [hQ', pow_one] at h2
        obtain ⟨ex, ey⟩ := h1.unique h2
        obtain ⟨x0, rfl⟩ := mem_range_of_pow (p := p) ex.symm
        obtain ⟨y0, rfl⟩ := mem_range_of_pow (p := p) ey.symm
        have e : (short a b).map φ = short (φ a) (φ b) := by
          ext <;> simp [short, WeierstrassCurve.map]
        have h0 : (short a b).Nonsingular x0 y0 :=
          (Affine.map_nonsingular (short a b) φ.injective x0 y0).1 (e ▸ h)
        exact ⟨.some x0 y0 h0, rfl⟩
  let Ψ : d.P → ℂ := Function.extend ι ψ 0
  have hΨ : ∀ P, Ψ (ι P) = ψ P := fun P => hι.extend_apply _ _ P
  have hψ : ∀ P, ‖ψ P‖ = 1 := fun P => AddChar.norm_apply ψ P
  have key := d.bound Ψ (by rw [show (0 : d.P) = ι 0 from rfl, hΨ, ψ.map_zero_eq_one]) ?_ ?_
  · rw [← hrange, finsum_mem_range hι, finsum_eq_sum_of_fintype] at key
    have e : ∑ P : Pt a b, Ψ (ι P) * (chi p (d.xf (ι P)) : ℂ) = ∑ P : Pt a b, (xchi c P : ℂ) * ψ P + 1 := by
      have : (1 : ℂ) = ∑ P : Pt a b, if P = 0 then 1 else 0 := by simp
      rw [this, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [hΨ]
      cases P with
      | zero =>
        have : d.xf (ι .zero) = 1 := rfl
        rw [this, chi_one, if_pos (Affine.Point.zero_def).symm, ← Affine.Point.zero_def, ψ.map_zero_eq_one]
        simp [Affine.Point.zero_def, xchi]
      | some x y h =>
        have : d.xf (ι (.some x y h)) = φ (x - c) := by rw [map_sub]; rfl
        rw [this, chi_algebraMap (by omega), if_neg (Affine.Point.some_ne_zero h), add_zero, mul_comm]
        simp only [xchi]
    rw [e] at key
    calc _ = ‖(∑ P : Pt a b, (xchi c P : ℂ) * ψ P + 1) - 1‖ := by simp
      _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := by rw [norm_one]; linarith
  · intro P Q hP hQ
    obtain ⟨P, rfl⟩ : P ∈ Set.range ι := hrange ▸ hP
    obtain ⟨Q, rfl⟩ : Q ∈ Set.range ι := hrange ▸ hQ
    rw [show ι P + ι Q = ι (P + Q) from (mapFun_add _ _ _ P Q).symm, hΨ, hΨ, hΨ, ψ.map_add_eq_mul]
  · intro P
    by_cases h : P ∈ Set.range ι
    · obtain ⟨P, rfl⟩ := h; rw [hΨ, hψ]
    · rw [show Ψ P = 0 from Function.extend_apply' _ _ _ h]; simp

end HashToGroup.Proof.Weil

namespace HashToGroup.Proof
open NistP

/-- Weil's bound for `χ(x(P) - c) ψ(P)` on the curve. -/
theorem weil (C : Curve) : CharBound C (2 * √(C.p : ℝ) + 1) := fun c ψ =>
  Weil.charSum_le C.three_lt_p C.disc_ne Curve.cubic_ne_zero c ψ

end HashToGroup.Proof
