import ModThree.Definitions
import ModThree.Background.Means
import Shared.Algebra.MvPolynomial.Cube

/-! # Strings of bits: weights, monomials, blocks, and fixing some of the bits -/

noncomputable section

namespace ModThree

open Finset Module
open scoped BigOperators

variable {ι κ μ R : Type}

@[simp] theorem bit_true [Zero R] [One R] : (bit true : R) = 1 := rfl
@[simp] theorem bit_false [Zero R] [One R] : (bit false : R) = 0 := rfl
@[simp, norm_cast] theorem natCast_bit [Semiring R] (b : Bool) : ((bit b : ℕ) : R) = bit b := by cases b <;> simp
@[simp, norm_cast] theorem intCast_bit [Ring R] (b : Bool) : ((bit b : ℤ) : R) = bit b := by cases b <;> simp
@[simp] theorem bitSign_bit (b : Bool) : bitSign (bit b : ZMod 2) = bitSign b := by cases b <;> simp

theorem exists_powerOfTwo {d : ℕ} (hd : 1 ≤ d) : ∃ D : ℕ, D.isPowerOfTwo ∧ d < D ∧ D ≤ 2 * d :=
  ⟨_, ⟨d.log2 + 1, rfl⟩, Nat.lt_log2_self, by have := Nat.log2_self_le (n := d) (by omega); omega⟩

/-- Renaming the variables does not raise the degree. -/
theorem degree_rename [CommRing R] {P : (ι → Bool) → R} {d : ℕ} (hP : HasCubeDegreeLE P d) (name : ι → κ) :
    HasCubeDegreeLE (fun x : κ → Bool => P fun i => x (name i)) d :=
  HasDegreeLEIn.comp_affine hP fun i => hasCubeDegreeLE_bit (name i)

/-! ## Weights -/

section
variable [Fintype ι] [Fintype κ] [Fintype μ]

theorem weight_eq_card (x : ι → Bool) : weight x = #{i | x i = true} := by simp [weight, hammingNorm, Bool.zero_eq_false]

theorem weight_eq_sum (x : ι → Bool) : weight x = ∑ i, bit (x i) := (weight_eq_card x).trans (card_filter _ _)

theorem cast_weight [CommSemiring R] (x : ι → Bool) : (weight x : R) = ∑ i, bit (x i) := by
  simp [weight_eq_sum]

theorem countsModulo_comp (D : ℕ) (g : ℕ → R) : CountsModulo D fun x : ι → Bool => g (weight x % D) :=
  Function.FactorsThrough.rfl.comp_left g

theorem card_filter_card (Q : ℕ → Prop) [DecidablePred Q] :
    #{S : Finset ι | Q #S} = ∑ w ∈ range (Fintype.card ι + 1), if Q w then (Fintype.card ι).choose w else 0 := by
  rw [card_filter, ← powerset_univ, sum_powerset_apply_card fun w => if Q w then 1 else 0]
  simp

theorem card_filter_card_lt (m : ℕ) : #{S : Finset ι | #S < m} = ∑ w ∈ range m, (Fintype.card ι).choose w := by
  rw [card_filter_card (· < m), ← sum_filter]
  exact sum_subset (fun w => by simp) fun w _ _ => Nat.choose_eq_zero_of_lt (by simp_all)

theorem card_filter_weight [DecidableEq ι] (Q : ℕ → Prop) [DecidablePred Q] : #{x : ι → Bool | Q (weight x)} =
    ∑ w ∈ range (Fintype.card ι + 1), if Q w then (Fintype.card ι).choose w else 0 := by
  rw [← card_filter_card, card_filter, card_filter]
  let ones : (ι → Bool) ≃ Finset ι :=
    ⟨fun x => ({i | x i = true} : Finset ι), fun S i => i ∈ S, fun x => by simp, fun S => by simp⟩
  exact Fintype.sum_equiv ones _ _ fun x => by simp [ones, weight_eq_card]

/-! ## Fixing some of the bits -/

/-- The input that has `z` on the bits `μ` and `x` on the bits `κ`. -/
def splice (split : μ ⊕ κ ≃ ι) (z : μ → Bool) (x : κ → Bool) : ι → Bool := fun i => Sum.elim z x (split.symm i)

theorem exists_split (h : Fintype.card κ ≤ Fintype.card ι) : ∃ m, Nonempty (Fin m ⊕ κ ≃ ι) :=
  ⟨Fintype.card ι - Fintype.card κ, ⟨Fintype.equivOfCardEq (by simp [h])⟩⟩

theorem expect_splice [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [AddCommMonoid R] [Module ℚ≥0 R] (split : μ ⊕ κ ≃ ι)
    (F : (ι → Bool) → R) : 𝔼 y, F y = 𝔼 z, 𝔼 x, F (splice split z x) := by
  rw [← expect_product', univ_product_univ, eq_comm]
  exact Fintype.expect_equiv ((Equiv.sumArrowEquivProdArrow μ κ Bool).symm.trans (split.arrowCongr (.refl _))) _ _ fun _ => rfl

theorem weight_splice (split : μ ⊕ κ ≃ ι) (z : μ → Bool) (x : κ → Bool) :
    weight (splice split z x) = weight z + weight x := by
  simp [weight_eq_sum, ← split.sum_comp, splice]

end

theorem degree_splice [CommRing R] {P : (ι → Bool) → R} {d : ℕ} (hP : HasCubeDegreeLE P d) (split : μ ⊕ κ ≃ ι)
    (z : μ → Bool) : HasCubeDegreeLE (fun x => P (splice split z x)) d :=
  HasDegreeLEIn.comp_affine hP fun i => by
    unfold cubePoint splice
    rcases split.symm i with j | j
    exacts [.const (bit (z j)), hasCubeDegreeLE_bit j]

/-! ## Blocks -/

variable {k : ℕ}

/-- The bits of block `i`. -/
def block {β : Fin k → Type} (i : Fin k) (x : (Σ i, β i) → Bool) : β i → Bool := fun j => x ⟨i, j⟩

/-- An input consists of its first block and the other blocks. -/
def splitFirst (β : Fin (k + 1) → Type) : ((Σ i, β i) → Bool) ≃ (β 0 → Bool) × ((Σ i : Fin k, β i.succ) → Bool) :=
  (Equiv.piCurry fun _ _ => Bool).trans <| (Fin.consEquiv fun i => β i → Bool).symm.trans <|
    .prodCongr (.refl _) (Equiv.piCurry fun _ _ => Bool).symm

theorem weight_eq_sum_blocks {β : Fin k → Type} [∀ i, Fintype (β i)] (x : (Σ i, β i) → Bool) :
    weight x = ∑ i, weight (block i x) := by
  simp only [weight_eq_sum, Fintype.sum_sigma, block]

/-! ## The monomials `x^S` and `y^S` -/

variable {K : Type} [Field K]

/-- The monomial `x^S`. -/
def monomial (S : Finset ι) (x : ι → Bool) : K := ∏ i ∈ S, bit (x i)

theorem monomial_mul [DecidableEq ι] (S T : Finset ι) : (monomial S * monomial T : _ → K) = monomial (S ∪ T) := by
  ext x
  simp only [Pi.mul_apply, monomial, bit, prod_boole, mem_union]
  split_ifs <;> simp <;> grind

variable (ι K) in
/-- Every function is a combination of the monomials in exactly one way. -/
def monomialBasis [Fintype ι] [DecidableEq ι] : Basis (Finset ι) K ((ι → Bool) → K) :=
  basisOfLinearIndependentOfCardEqFinrank (b := monomial) rangesOverCube_cubePoint.linearIndependent (by simp)

@[simp] theorem monomialBasis_apply [Fintype ι] [DecidableEq ι] (S : Finset ι) : monomialBasis ι K S = monomial S :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank ..) S

/-- The sign `(-1)ᵇ = 1 - 2b` of a bit, in any field. -/
def sign (b : Bool) : K := if b then -1 else 1

@[simp] theorem sign_true : (sign true : K) = -1 := rfl
@[simp] theorem sign_false : (sign false : K) = 1 := rfl
@[simp] theorem sign_mul_self (b : Bool) : (sign b * sign b : K) = 1 := by cases b <;> simp
theorem sign_eq (b : Bool) : (sign b : K) = 1 - 2 * bit b := by cases b <;> norm_num

/-- The monomial `y^S` in the variables `yᵢ = 1 - 2xᵢ`. -/
def signMonomial (S : Finset ι) (x : ι → Bool) : K := ∏ i ∈ S, sign (x i)

theorem degree_signMonomial (S : Finset ι) : HasCubeDegreeLE (signMonomial S : _ → K) #S :=
  (HasDegreeLEIn.prod fun i _ => hasCubeDegreeLE_comp_apply sign i).mono (by simp)

variable [Fintype ι]

theorem sign_parity (x : ι → Bool) : (sign (parity x) : K) = (-1) ^ weight x := by
  simp only [neg_one_pow_eq_ite, sign, parity, decide_eq_true_eq, ← Nat.not_even_iff_odd, ite_not]

theorem signMonomial_univ (x : ι → Bool) : (signMonomial univ x : K) = sign (parity x) := by
  rw [sign_parity, weight_eq_sum, ← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun i _ => by cases x i <;> simp

/-- `y^S = (1 - 2f) y^S̄`, where `f` is parity. -/
theorem signMonomial_eq_compl [DecidableEq ι] (S : Finset ι) (x : ι → Bool) :
    (signMonomial S x : K) = sign (parity x) * signMonomial Sᶜ x := by
  rw [← signMonomial_univ, signMonomial, signMonomial, ← prod_mul_prod_compl S, mul_assoc, signMonomial, ← prod_mul_distrib]
  simp

/-- If `2 ≠ 0`, the monomials `y^S` span all functions. -/
theorem eq_top_of_signMonomial_mem (two : (2 : K) ≠ 0) {U : Submodule K ((ι → Bool) → K)}
    (h : ∀ S, signMonomial S ∈ U) : U = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨c, hc⟩ := (hasCubeDegreeLE_iff_exists_sum_sign two).1 (hasCubeDegreeLE_card g)
  rw [show g = ∑ S : Finset ι with #S ≤ Fintype.card ι, c S • signMonomial S from
    funext fun x => by rw [hc, Finset.sum_apply]; rfl]
  exact U.sum_mem fun S _ => U.smul_mem _ (h S)

/-- To bound how often a polynomial equals parity, we may fix all bits but those of `κ`, and write outputs as signs. -/
theorem dens_eq_parity_le [DecidableEq ι] [Fintype κ] [DecidableEq κ] [DecidableEq K] {d : ℕ} {γ : ℝ} {P : (ι → Bool) → K}
    (hP : HasCubeDegreeLE P d) (room : Fintype.card κ ≤ Fintype.card ι)
    (bound : ∀ Q : (κ → Bool) → K, HasCubeDegreeLE Q d → dens {x | Q x = sign (parity x)} ≤ γ) :
    dens {x | P x = bit (parity x)} ≤ γ := by
  obtain ⟨m, ⟨split⟩⟩ := exists_split room
  rw [dens_eq_expect, expect_splice split]
  refine expect_le univ_nonempty fun z _ => le_trans ?_
    (bound _ (((HasDegreeLEIn.const 1).sub ((degree_splice hP split z).const_mul 2)).const_mul (sign (parity z))))
  rw [← dens_eq_expect, NNRat.cast_le]
  refine dens_le_dens (monotone_filter_right _ fun x _ right => ?_)
  rw [right, ← sign_eq, sign_parity (splice _ _ _), weight_splice, pow_add, ← sign_parity, ← sign_parity, ← mul_assoc,
    sign_mul_self, one_mul]

end ModThree
