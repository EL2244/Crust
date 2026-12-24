import RandomizedEncodings.Filter.Digits
import RandomizedEncodings.Filter.Coefficients
import Shared.LinearAlgebra.Subspaces

/-!
# Monomials from few powers of linear forms

Let the binary expansion of `a` have its ones at the places `𝒦`. In characteristic two, each monomial of `⟨η, β⟩ ^ a`
hands each place to one of the variables, and its coefficient is the same monomial in `η`. So the `a`th powers of linear
forms span the same space as these monomials, and any sum of such monomials is a combination of at most `|V| ^ |𝒦|`
powers. This is the paragraph "The monomials of Θ" in the proof of Lemma 10.4.
-/

noncomputable section

namespace RandomizedEncodings.PowerFilter

open Finset Submodule

variable {F V 𝒦 : Type} [Field F] [CharP F 2] [Fintype V] [Fintype 𝒦] {place : 𝒦 → ℕ}

/-- The monomial that hands the summand `2 ^ place κ` of the exponent to the variable `π κ`. -/
def assigned (place : 𝒦 → ℕ) (π : 𝒦 → V) (β : V → F) : F := ∏ κ, β (π κ) ^ 2 ^ place κ

/-- The power of a linear form. -/
def formPower (a : ℕ) (η β : V → F) : F := (∑ v, η v * β v) ^ a

theorem formPower_eq [DecidableEq 𝒦] (η : V → F) :
    formPower (∑ κ, 2 ^ place κ) η = ∑ π : 𝒦 → V, assigned place π η • assigned (F := F) place π := by
  funext β
  simp only [formPower, ← prod_pow_eq_pow_sum, sum_pow_char_pow, mul_pow, Fintype.prod_sum, prod_mul_distrib,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, assigned]

variable [Fintype F]

theorem assigned_mem_span (distinct : place.Injective) (small : ∑ κ, 2 ^ place κ < Fintype.card F) (π : 𝒦 → V) :
    assigned place π ∈ span F (Set.range (formPower (F := F) (V := V) (∑ κ, 2 ^ place κ))) := by
  classical
  let e (π : 𝒦 → V) (v : V) : ℕ := ∑ κ with π κ = v, 2 ^ place κ
  have e_lt (π : 𝒦 → V) (v : V) : e π v < Fintype.card F := (sum_le_sum_of_subset (subset_univ _)).trans_lt small
  have unique : Function.Injective fun s : Finset 𝒦 => ∑ κ ∈ s, 2 ^ place κ := by
    simpa [Function.comp_def] using (geomSum_injective le_rfl).comp (Finset.map_injective ⟨place, distinct⟩)
  have e_inj (π' : 𝒦 → V) : e π' = e π ↔ π' = π := ⟨fun h => funext fun κ => by
    simpa using Finset.ext_iff.1 (unique (congrFun h (π κ))) κ, congrArg e⟩
  have monomial (π : 𝒦 → V) (η : V → F) : assigned place π η = ∏ v, η v ^ e π v := by
    rw [assigned, ← prod_fiberwise univ π]
    refine prod_congr rfl fun v _ => ?_
    rw [← prod_pow_eq_pow_sum]
    exact prod_congr rfl fun κ hκ => by rw [(mem_filter.1 hκ).2]
  refine (mem_span_range_iff_exists_fun F).2 ⟨fun η => ∏ v, coeffWeight (e π v) (η v), ?_⟩
  simp only [formPower_eq, smul_sum, smul_smul]
  rw [sum_comm]
  simp only [← sum_smul, monomial, sum_prod_coeffWeight (e_lt π) (e_lt _), e_inj]
  simp

theorem exists_few_powers (distinct : place.Injective) (small : ∑ κ, 2 ^ place κ < Fintype.card F) {I : Type}
    [Fintype I] (π : I → 𝒦 → V) : ∃ (Y : Finset (V → F)) (c : Y → F), #Y ≤ Fintype.card V ^ Fintype.card 𝒦 ∧
      ∀ β : V → F, ∑ η : Y, c η * formPower (∑ κ, 2 ^ place κ) η.1 β = ∑ i, assigned place (π i) β := by
  classical
  obtain ⟨Y, -, -, hspan, hcard⟩ := exists_finset_extension_span_eq (K := F)
    (formPower (F := F) (V := V) (∑ κ, 2 ^ place κ)) (s := ∅) linearIndependent_empty_type
  have hmem := Submodule.sum_mem _ fun i (_ : i ∈ univ) => assigned_mem_span distinct small (π i)
  rw [← hspan] at hmem
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun F).1 hmem
  refine ⟨Y, c, ?_, fun β => by simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc β⟩
  rw [hcard, ← Fintype.card_fun]
  refine (finrank_mono (span_le.2 ?_)).trans (finrank_range_le_card (R := F) (assigned (F := F) (V := V) place))
  rintro _ ⟨η, rfl⟩
  rw [formPower_eq]
  exact (mem_span_range_iff_exists_fun F).2 ⟨_, rfl⟩

/-! ## The `h` highest bits of each digit in base `2 ^ h * 2 ^ l` -/

variable {h l j : ℕ}

/-- The place of the `t`th of the high bits in the digit `d`, for `κ = (d, t)`. -/
def highBit (h l j : ℕ) (κ : Fin j × Fin h) : ℕ := κ.2 + l + (h + l) * κ.1

theorem highBit_injective : (highBit h l j).Injective :=
  (Fin.val_injective.comp finProdFinEquiv.injective).comp (Function.injective_id.prodMap (Fin.addNatEmb l).injective)

theorem sum_highBit_digit (d : Fin j) :
    ∑ t, 2 ^ highBit h l j (d, t) = (2 ^ h * 2 ^ l - 2 ^ l) * (2 ^ h * 2 ^ l) ^ (d : ℕ) := by
  simp [highBit, pow_add, pow_mul, ← sum_mul, Fin.sum_univ_eq_sum_range (2 ^ ·), Nat.geomSum_eq, Nat.sub_mul]

theorem sum_highBit : ∑ κ, 2 ^ highBit h l j κ = ofDigits (2 ^ h * 2 ^ l) fun _ : Fin j => 2 ^ h * 2 ^ l - 2 ^ l := by
  simp only [Fintype.sum_prod_type, sum_highBit_digit, ofDigits]

/-- A sum of monomials, each of which hands the high bits of the digit `d` to the variable `g i d`, is a combination of
few powers of linear forms. -/
theorem exists_lines (hF : Fintype.card F = (2 ^ h * 2 ^ l) ^ j) {I : Type} [Fintype I] (g : I → Fin j → V) :
    ∃ (Y : Finset (V → F)) (c : Y → F), #Y ≤ Fintype.card V ^ (j * h) ∧ ∀ β : V → F,
      ∑ η : Y, c η * formPower (ofDigits (2 ^ h * 2 ^ l) fun _ : Fin j => 2 ^ h * 2 ^ l - 2 ^ l) η.1 β =
        ∑ i, ∏ d : Fin j, (β (g i d) ^ (2 ^ h * 2 ^ l) ^ (d : ℕ)) ^ (2 ^ h * 2 ^ l - 2 ^ l) := by
  obtain ⟨Y, c, hY, hc⟩ := exists_few_powers (F := F) (highBit_injective (h := h) (l := l))
    (hF ▸ sum_highBit.trans_lt (ofDigits_lt fun _ => by simp)) fun i κ => g i κ.1
  refine ⟨Y, c, by simpa using hY, fun β => ?_⟩
  rw [← sum_highBit, hc]
  simp only [assigned, Fintype.prod_prod_type, prod_pow_eq_pow_sum, sum_highBit_digit, pow_mul']

end RandomizedEncodings.PowerFilter
