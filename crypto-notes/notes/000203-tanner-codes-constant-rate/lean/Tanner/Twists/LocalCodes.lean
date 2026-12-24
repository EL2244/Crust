import Shared.Algebra.Fields.Basic
import Shared.Algebra.MvPolynomial.Functions
import Shared.Algebra.MvPolynomial.SchwartzZippel
import Tanner.Hypergraph
import Tanner.Twists.Digits

/-!
# The local codes (Lemma C.2)

A word of the local code `Λₖ` has one factor of low degree for each binary digit outside the part `k`. The Frobenius
map rotates the digits. A rotation that brings a run of `L` unused digits into the leading positions cuts the degree
to about `q / 2 ^ L`, and one rotation does this for `r` twists at once. The distance is then the Schwartz–Zippel
lemma.
-/

noncomputable section

namespace Tanner.Twists
open Finset

variable {F σ τ : Type} [Field F] {e r L : ℕ}

/-! ## Products and Frobenius twists -/

section
variable {Ω T : Type}

/-- If the words of `C` read along `φ` lie in `D`, the same holds for the twisted codes. -/
theorem comp_mem_frobeniusTwist {C : LinearCode F Ω} {D : LinearCode F T} (φ : T → Ω) (h : ∀ f ∈ C, f ∘ φ ∈ D)
    (n : ℕ) : ∀ f ∈ frobeniusTwist C n, f ∘ φ ∈ frobeniusTwist D n := by
  refine (Submodule.span_le (p := (frobeniusTwist D n).comap (LinearMap.funLeft F F φ))).2 ?_
  rintro _ ⟨f, hf, rfl⟩
  exact Submodule.subset_span ⟨f ∘ φ, h f hf, rfl⟩

/-- If the words of each `C p` read along `φ` lie in `D p`, the same holds for the products. -/
theorem comp_mem_prod {C : Fin r → LinearCode F Ω} {D : Fin r → LinearCode F T} (φ : T → Ω)
    (h : ∀ p, ∀ f ∈ C p, f ∘ φ ∈ D p) : ∀ f ∈ ∏ p, C p, f ∘ φ ∈ ∏ p, D p := by
  show ∏ p, C p ≤ (∏ p, D p).comap (LinearMap.funLeft F F φ)
  rw [prod_eq_span, prod_eq_span, Submodule.span_le]
  rintro _ ⟨f, hf, rfl⟩
  exact Submodule.subset_span ⟨fun p => f p ∘ φ, fun p => h p _ (hf p), rfl⟩

/-- Degrees add in a product. -/
theorem prod_le_lowDegreeIn {C : Fin r → LinearCode F Ω} {v : Ω → σ → F} {d : ℕ}
    (h : ∀ p, C p ≤ lowDegreeIn v d) : ∏ p, C p ≤ lowDegreeIn v (r * d) := by
  rw [prod_eq_span, Submodule.span_le]
  rintro _ ⟨f, hf, rfl⟩
  exact (HasDegreeLEIn.prod (d := fun _ => d) fun p _ => h p (hf p)).mono (by simp)

end

/-! ## The field with `2 ^ e` elements -/

/-- The digits of an exponent are cyclic: `x ^ 2 ^ a` depends only on `a` modulo `e`. -/
theorem pow_two_pow_congr [Fintype F] (hF : Fintype.card F = 2 ^ e) {a b : ℕ} (h : (a : ZMod e) = b) (x : F) :
    x ^ 2 ^ a = x ^ 2 ^ b := by
  have reduce (a : ℕ) : x ^ 2 ^ a = x ^ 2 ^ (a % e) := by
    rw [← FiniteField.pow_card_pow (a / e) (x ^ 2 ^ (a % e)), hF, ← pow_mul 2, ← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [reduce a, reduce b, (ZMod.natCast_eq_natCast_iff ..).1 h]

/-! ## The local codes -/

variable [NeZero e] {J : ZMod e → ZMod 3} {k : ZMod 3}

variable (F σ J k) in
/-- The local code `Λₖ` on `F ^ σ`. -/
def localCode : LinearCode F (σ → F) :=
  Submodule.span F {f | ∃ Q : ZMod e → (σ → F) → F,
    (∀ y, HasDegreeLE (Q y) 12) ∧ f = fun x => ∏ y with J y ≠ k, Q y x ^ 2 ^ y.val}

/-- The local codes are closed under affine substitutions. -/
theorem comp_mem_localCode {φ : (τ → F) → σ → F} (affine : ∀ i, HasDegreeLE (fun x => φ x i) 1) :
    ∀ f ∈ localCode F σ J k, f ∘ φ ∈ localCode F τ J k := by
  refine (Submodule.span_le (p := (localCode F τ J k).comap (LinearMap.funLeft F F φ))).2 ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact Submodule.subset_span ⟨fun y x => Q y (φ x), fun y => (hQ y).comp_affine affine, rfl⟩

/-- After the rotation that brings a run of `L` unused digits to the front, the used digits form a small number. -/
theorem sum_rotated_digits_le {s y₀ : ZMod e} (run : ∀ l ∈ Icc 1 L, J (y₀ - (l : ℕ) - s) = k) :
    ∑ y with J y ≠ k, 2 ^ (y + s - y₀).val ≤ 2 ^ e / 2 ^ L := by
  have low (y) (used : J y ≠ k) : (y + s - y₀).val + L < e := by
    have small := (y + s - y₀).val_lt
    by_contra! leading
    refine used (Eq.trans (congrArg J ?_) (run (e - (y + s - y₀).val) (mem_Icc.2 (by omega))))
    rw [Nat.cast_sub small.le, ZMod.natCast_self, ZMod.natCast_zmod_val]
    ring
  refine (Nat.le_div_iff_mul_le (Nat.two_pow_pos L)).2 ?_
  calc (∑ y with J y ≠ k, 2 ^ (y + s - y₀).val) * 2 ^ L
    _ = ∑ a ∈ image (fun y => (y + s - y₀).val + L) {y | J y ≠ k}, 2 ^ a := by
      rw [sum_mul, sum_image fun y _ y' _ h => by simpa using ZMod.val_injective e (Nat.add_right_cancel h)]
      simp only [pow_add]
    _ ≤ 2 ^ e := (Nat.geomSum_lt le_rfl (forall_mem_image.2 fun y hy => low y (mem_filter.1 hy).2)).le

variable [Fintype F] (hF : Fintype.card F = 2 ^ e)
include hF

/-- One twist of a local code has low degree in the variables `xᵢ ^ 2 ^ y₀`. -/
theorem frobeniusTwist_localCode_le {s : ℕ} {y₀ : ZMod e} (run : ∀ l ∈ Icc 1 L, J (y₀ - (l : ℕ) - s) = k) :
    frobeniusTwist (localCode F σ J k) s ≤ lowDegreeIn (fun x i => x i ^ 2 ^ y₀.val) (2 ^ e / 2 ^ L * 12) := by
  have := charP_of_card_eq_prime_pow hF
  refine Submodule.span_le.2 ?_
  rintro _ ⟨f, hf, rfl⟩
  show HasDegreeLEIn _ _ _
  induction hf using Submodule.span_induction with
  | zero => exact (HasDegreeLEIn.const 0).congr (by simp)
  | add f g _ _ hf hg => exact (hf.add hg).congr fun x => (map_add (iterateFrobenius F 2 s) _ _).symm
  | smul c f _ hf => exact (hf.const_mul _).congr fun x => (mul_pow ..).symm
  | mem f hf =>
    obtain ⟨Q, hQ, rfl⟩ := hf
    have factor (y : ZMod e) : HasDegreeLEIn (fun (x : σ → F) i => x i ^ 2 ^ y₀.val)
        (fun x => (Q y x ^ 2 ^ y.val) ^ 2 ^ s) (2 ^ (y + s - y₀).val * 12) :=
      (((hQ y).map (iterateFrobenius F 2 y₀.val)).pow _).congr fun x => by
        rw [iterateFrobenius_def, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        exact pow_two_pow_congr hF (by simp only [Nat.cast_add, ZMod.natCast_zmod_val]; ring) _
    refine ((HasDegreeLEIn.prod fun y _ => factor y).congr fun x => prod_pow ..).mono ?_
    rw [← sum_mul]
    exact Nat.mul_le_mul_right 12 (sum_rotated_digits_le run)

/-- **Lemma C.2, the degree.** A product of `r` twists has degree at most `12 r q / 2 ^ L` in suitable variables. -/
theorem product_localCode_le (hJ : SharesRuns J r L) (k : ZMod 3) (s : Fin r → ℕ) : ∃ y₀ : ℕ,
    ∏ p, frobeniusTwist (localCode F σ J k) (s p) ≤
      lowDegreeIn (fun x i => x i ^ 2 ^ y₀) (r * (2 ^ e / 2 ^ L * 12)) := by
  obtain ⟨y₀, runs⟩ := hJ k fun p => s p
  exact ⟨y₀.val, prod_le_lowDegreeIn fun p => frobeniusTwist_localCode_le hF (runs p)⟩

omit hF in
/-- The Schwartz–Zippel lemma after a bijective change of variables. -/
theorem relDistance_lowDegreeIn [Fintype σ] [DecidableEq σ] {v : (σ → F) → σ → F} (hv : v.Injective) (d : ℕ) :
    RelDistanceAtLeast (lowDegreeIn v d) (1 - d / Fintype.card F) := by
  classical
  rintro f ⟨p, degree, hp⟩ nonzero
  have few := MvPolynomial.schwartz_zippel (fun h : p = 0 => nonzero (funext fun x => by simp [hp, h])) degree
  have zeros : #{x | f x = 0} = #{x | MvPolynomial.eval x p = 0} :=
    card_bijective v (Finite.injective_iff_bijective.1 hv) (by simp [hp])
  have total : (#{x | f x = 0} + hammingNorm f : ℝ) = Fintype.card (σ → F) := by
    exact_mod_cast card_filter_add_card_filter_not (s := univ) (f · = 0)
  rw [← zeros, div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)] at few
  linarith

/-- **Lemma C.2, the distance.** A product of `r` twists of a local code has relative distance `1 - 12 r / 2 ^ L`. -/
theorem relDistance_product_localCode [Fintype σ] [DecidableEq σ] (hJ : SharesRuns J r L) (k : ZMod 3)
    (s : Fin r → ℕ) :
    RelDistanceAtLeast (∏ p, frobeniusTwist (localCode F σ J k) (s p)) (1 - 12 * r / 2 ^ L) := by
  have := charP_of_card_eq_prime_pow hF
  obtain ⟨y₀, low⟩ := product_localCode_le (σ := σ) hF hJ k s
  have injective : Function.Injective fun (x : σ → F) i => x i ^ 2 ^ y₀ :=
    (iterateFrobenius F 2 y₀).injective.comp_left
  refine fun f hf nonzero => le_trans ?_ (relDistance_lowDegreeIn injective _ f (low hf) nonzero)
  refine mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ 1) (Nat.cast_nonneg _)
  rw [div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (by positivity), hF]
  have bound := Nat.mul_le_mul_left (12 * r) (Nat.div_mul_le_self (2 ^ e) (2 ^ L))
  exact_mod_cast le_of_eq_of_le (by ring) bound

end Tanner.Twists
