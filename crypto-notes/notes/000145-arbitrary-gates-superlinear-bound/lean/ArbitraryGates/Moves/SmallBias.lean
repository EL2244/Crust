import ArbitraryGates.Background.Characters
import Shared.Algebra.Fields.Existence
import Shared.Algebra.Polynomial.Roots

/-! # A quadratic map of small bias (Lemma 10.6)

One map serves both as the generator of the masks and as the expander that is built into the wiring. Its seed is a pair
`(x, y)` of elements of the field of order `2 ^ q`, and its value consists of the bits of x y, x² y, x⁴ y, and so on.
The paper takes `x = y`; with two elements the map is bilinear, which shortens the proof.

A sum of some of the bits is linear in `y`, so it is balanced unless it vanishes for all `y`. This happens only if `x`
is a root of a polynomial of low degree. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096

namespace Hops
variable {Γ Ξ : Type} {n q R : ℕ}

/-- The direction `ξ` leads from the cell `u` to the cell `u + φ ξ`. The pairs `(φ ξ, ξ)` have bias at most `δ`. And `φ`
has degree two, so it sums to zero over the eight corners of a cube: every edge can be replaced by seven edges, of which
three are ours to choose. -/
structure IsExpander [AddCommGroup Γ] [AddCommGroup Ξ] [Strings Γ] [Strings Ξ] (φ : Ξ → Γ) (δ : ℝ) : Prop where
  bias : SmallBias (fun ξ => (φ ξ, ξ)) δ
  cube : ∀ ξ a b c, φ a + φ b + φ c + φ (a + b + c) + φ (ξ + a + b) + φ (ξ + a + c) + φ (ξ + b + c) = φ ξ

theorem IsExpander.smallBias [AddCommGroup Γ] [AddCommGroup Ξ] [Strings Γ] [Strings Ξ] [LinearBits Ξ] {φ : Ξ → Γ}
    {δ : ℝ} (expander : IsExpander φ δ) : SmallBias φ δ := fun test nonzero => by
  simpa only [character_pair, zero_character, mul_one] using
    expander.bias (test, 0) fun zero => nonzero (congrArg Prod.fst zero)

open Polynomial in
/-- A nonzero combination of x, x², x⁴, … has few roots. -/
theorem pr_root_le {K : Type} [Field K] [Fintype K] {c : Fin R → K} (l : Fin R) (nonzero : c l ≠ 0) :
    (unif K).pr (fun x => ∑ l, c l * x ^ 2 ^ l.val = 0) ≤ 2 ^ R / Fintype.card K := by
  classical
  let p : K[X] := ∑ l : Fin R, monomial (2 ^ l.val) (c l)
  have coefficient : p.coeff (2 ^ l.val) = c l := by
    simp only [p, finsetSum_coeff, coeff_monomial, (Nat.pow_right_injective le_rfl).eq_iff, Fin.val_inj, sum_ite_eq',
      mem_univ, ite_true]
  have degree : p.natDegree ≤ 2 ^ R :=
    natDegree_sum_le_of_forall_le _ _ fun l _ => (natDegree_monomial_le _).trans (Nat.pow_le_pow_right two_pos l.2.le)
  have roots := (card_filter_eval_eq_zero_le (p := p)
    (fun zero => nonzero (by rw [← coefficient, zero, coeff_zero])) univ).trans degree
  simp only [p, eval_finsetSum, eval_monomial] at roots
  rw [pr_unif]
  exact div_le_div_of_nonneg_right (by exact_mod_cast roots) (Nat.cast_nonneg _)

/-- There is a bilinear map in which every nonempty sum of bits has a small kernel. -/
theorem exists_bilinear (pos : 0 < q) (fits : n ≤ R * q) : ∃ form : Word q → Word q → Word n,
    (∀ x x' y, form (x + x') y = form x y + form x' y) ∧ (∀ x y y', form x (y + y') = form x y + form x y') ∧
    ∀ test : Word n, test ≠ 0 → (unif (Word q)).pr (fun x => ∀ y, test ⬝ᵥ form x y = 0) ≤ 2 ^ R / 2 ^ q := by
  obtain ⟨K, _, _, _, degree⟩ := FiniteField.exists_extension (K := F2) pos.ne'
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap F2 K).injective 2
  obtain ⟨name⟩ : Nonempty (Fin n ↪ Fin R × Fin q) := Embedding.nonempty_of_card_le (by simpa using fits)
  have basis := Module.finBasisOfFinrankEq F2 K degree
  obtain ⟨e, expand⟩ : ∃ e : Word q ≃ₗ[F2] K, ∀ x, e x = ∑ i, x i • basis i := ⟨_, basis.equivFun_symm_apply⟩
  obtain ⟨digit, one, isOne⟩ : ∃ (digit : K →ₗ[F2] F2) (z : K), digit z = 1 :=
    ⟨basis.coord ⟨0, pos⟩, basis ⟨0, pos⟩, by simp⟩
  refine ⟨fun x y j => digit (basis (name j).2 * e x ^ 2 ^ (name j).1.val * e y), fun x x' y => funext fun j => ?_,
    fun x y y' => funext fun j => ?_, fun test nonzero => ?_⟩
  · simp only [map_add, add_pow_char_pow, mul_add, add_mul, Pi.add_apply]
  · simp only [map_add, mul_add, Pi.add_apply]
  -- The sum of the bits in `test` is one bit of p(x) y, for a nonzero polynomial p with the coefficients `c`.
  let c (l : Fin R) : K := e fun i => extend name test 0 (l, i)
  have collect (x y : K) :
      test ⬝ᵥ (fun j => digit (basis (name j).2 * x ^ 2 ^ (name j).1.val * y)) =
        digit ((∑ l, c l * x ^ 2 ^ l.val) * y) := by
    simp only [c, expand, sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul, dotProduct]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_of_injective name name.injective _ _ (fun k unused => ?_) fun j => ?_
    · rw [Prod.mk.eta, extend_apply' _ _ _ unused, Pi.zero_apply, zero_mul]
    · rw [Prod.mk.eta, name.injective.extend_apply]
  obtain ⟨j, used⟩ := ne_iff.1 nonzero
  have roots := pr_root_le (c := c) (name j).1 fun zero => used <| by
    simpa only [Prod.mk.eta, name.injective.extend_apply, Pi.zero_apply] using
      congrFun (e.injective (zero.trans (map_zero e).symm)) (name j).2
  rw [← pr_unif_comp (law_bijective e.bijective), ← Fintype.card_of_bijective e.bijective, card_word,
    Nat.cast_pow] at roots
  refine (Law.pr_mono _ fun x vanishes => by_contra fun noRoot => ?_).trans roots
  have := vanishes (e.symm ((∑ l, c l * e x ^ 2 ^ l.val)⁻¹ * one))
  rw [collect, e.apply_symm_apply, mul_inv_cancel_left₀ noRoot, isOne] at this
  exact one_ne_zero this

/-- A linear function is balanced, unless it vanishes. -/
theorem ex_bitSign_linear {f : Word q → F2} (linear : ∀ y y', f (y + y') = f y + f y') :
    (unif _).ex (fun y => bitSign (f y)) = if ∀ y, f y = 0 then 1 else 0 := by
  split_ifs with zero
  · simp [zero]
  obtain ⟨y, one⟩ := not_forall.1 zero
  have flip := ex_unif_comp (law_add_left y) fun y => bitSign (f y)
  simp only [linear, bitSign_add, (F2.eq_zero_or_one (f y)).resolve_left one, bitSign_one, Law.ex_const_mul] at flip
  linarith

/-- **Lemma 10.6.** Directions of `2 * q` bits are enough for an expander on up to `2 ^ (R * q)` cells. -/
theorem exists_expander (pos : 0 < q) (fits : n ≤ R * q) :
    ∃ φ : Word q × Word q → Word n, IsExpander φ (2 ^ R / 2 ^ q) := by
  obtain ⟨form, left, right, kernel⟩ := exists_bilinear pos fits
  let φ (ξ : Word q × Word q) := form ξ.1 ξ.2
  refine ⟨φ, ?_, fun ξ a b c => ?_⟩
  · rintro ⟨test, η⟩ nonzero
    obtain rfl | nontrivial := eq_or_ne test 0
    · simp only [character_pair ((0 : Word n), η), zero_character, one_mul]
      rw [ex_character, ind_neg fun zero : η = 0 => nonzero (Prod.ext rfl zero), abs_zero]
      positivity
    have sign {k : ℕ} (x y : Word k) : character x y = bitSign (x ⬝ᵥ y) := by
      simp only [character_pi, character_bit, dotProduct, bitSign_sum]
    have inner (x : Word q) : |(unif _).ex fun y => character (test, η) (φ (x, y), x, y)| =
        if ∀ y, test ⬝ᵥ form x y + η.2 ⬝ᵥ y = 0 then 1 else 0 := by
      simp only [φ, character_pair, sign, mul_left_comm _ (bitSign (η.1 ⬝ᵥ x)), Law.ex_const_mul]
      simp only [← bitSign_add]
      rw [ex_bitSign_linear fun y y' => by rw [right, dotProduct_add, dotProduct_add]; ring]
      split_ifs <;> simp [abs_bitSign]
    rw [ex_unif_pair]
    refine (Law.abs_ex_le _ _).trans (le_trans ?_ (kernel test nontrivial))
    simp only [inner, ← Law.pr_eq]
    -- The values of `x` at which the sum is not balanced form a coset of the kernel, if there are any.
    by_cases some : ∃ x, ∀ y, test ⬝ᵥ form x y + η.2 ⬝ᵥ y = 0
    · obtain ⟨x, vanishes⟩ := some
      rw [← pr_unif_comp (law_add_right x)]
      simp only [left, dotProduct_add, add_assoc, vanishes, add_zero, le_refl]
    · exact (Law.pr_eq_zero _ (not_exists.1 some)).trans_le (Law.pr_nonneg _ _)
  · rw [← LinearBits.add_add_cancel_right (φ ξ) (φ (ξ + a + b + c) + φ a + φ b + φ c)]
    simp only [φ, Prod.fst_add, Prod.snd_add, left, right]
    abel

end Hops

/-- Seeds of `4 * y` bits generate long words of bias `1 / 2 ^ y`. -/
theorem exists_smallBias {w y : ℕ} (fits : w ≤ y * (2 * y)) : ∃ generator : Word (2 * y) × Word (2 * y) → Word w,
    SmallBias generator (1 / 2 ^ y) := by
  obtain rfl | pos := y.eq_zero_or_pos
  · exact ⟨fun _ => 0, fun _ _ => by simp⟩
  obtain ⟨φ, expander⟩ := Hops.exists_expander (by omega) fits
  rw [← two_pow_mul_half_pow y y, mul_one_div, ← two_mul]
  exact ⟨φ, expander.smallBias⟩

end ArbitraryGates
