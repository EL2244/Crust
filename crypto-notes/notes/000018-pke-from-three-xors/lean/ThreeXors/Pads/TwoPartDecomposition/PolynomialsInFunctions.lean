import Mathlib
import Foundations.Bits.Degree
import Foundations.Extra

/-! # Polynomials in a space of functions

`Poly d U` is the space of polynomials of degree at most `d` in the members of a space `U` of Boolean functions. For the
bits of a string x it is the paper's P_d(x) (Section 17.2). It is spanned by the products of at most `d` distinct
generators of `U` (`Poly.span_range`). Degrees add under products and multiply under substitution. -/

open scoped Classical

noncomputable section

namespace Pke.NormalForm

variable {Ω ι : Type}

/-- The space of polynomials of degree at most `d` in the elements of `U`. -/
def Poly (d : ℕ) (U : Submodule F2 (Ω → F2)) : Submodule F2 (Ω → F2) := (1 ⊔ U) ^ d

/-- The linear forms in the bits of the string `u`, as functions on `Ω`. -/
def bitsOf (u : Ω → ι → F2) : Submodule F2 (Ω → F2) := Submodule.span F2 (Set.range fun i x => u x i)

theorem Poly.one_mem (d : ℕ) (U : Submodule F2 (Ω → F2)) : (1 : Ω → F2) ∈ Poly d U := by
  have h : (1 : Ω → F2) ∈ (1 ⊔ U : Submodule F2 (Ω → F2)) := Submodule.mem_sup_left (Submodule.one_le.1 le_rfl)
  simpa [Poly] using Submodule.pow_mem_pow _ h d

theorem Poly.mul_le {a b : ℕ} (U : Submodule F2 (Ω → F2)) : Poly a U * Poly b U ≤ Poly (a + b) U :=
  (pow_add _ _ _).ge

theorem Poly.mul_mem {a b : ℕ} {U : Submodule F2 (Ω → F2)} {f g : Ω → F2} (hf : f ∈ Poly a U)
    (hg : g ∈ Poly b U) : f * g ∈ Poly (a + b) U :=
  Poly.mul_le U (Submodule.mul_mem_mul hf hg)

theorem Poly.mono {d d' : ℕ} {U U' : Submodule F2 (Ω → F2)} (hd : d ≤ d') (hU : U ≤ U') :
    Poly d U ≤ Poly d' U' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  intro f hf
  have h : f ∈ Poly d U' := pow_le_pow_left' (sup_le_sup_left hU 1) d hf
  simpa using Poly.mul_mem h (Poly.one_mem k U')

theorem Poly.le_poly {d : ℕ} (hd : 1 ≤ d) (U : Submodule F2 (Ω → F2)) : U ≤ Poly d U := by
  refine le_trans ?_ (Poly.mono hd le_rfl)
  rw [Poly, pow_one]
  exact le_sup_right

/-- The degree of a product is at most the sum of the degrees. -/
theorem Poly.prod_mem {U : Submodule F2 (Ω → F2)} (s : Finset ι) (d : ι → ℕ) (f : ι → Ω → F2)
    (hf : ∀ i ∈ s, f i ∈ Poly (d i) U) : ∏ i ∈ s, f i ∈ Poly (∑ i ∈ s, d i) U := by
  induction s using Finset.cons_induction with
  | empty => simpa using Poly.one_mem 0 U
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact Poly.mul_mem (hf a (Finset.mem_cons_self a s)) (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

/-- Degrees multiply under substitution. -/
theorem Poly.poly_le {a b : ℕ} {U V : Submodule F2 (Ω → F2)} (h : U ≤ Poly a V) :
    Poly b U ≤ Poly (a * b) V := by
  have h' : 1 ⊔ U ≤ Poly a V := sup_le (Submodule.one_le.2 (Poly.one_mem a V)) h
  calc Poly b U ≤ Poly a V ^ b := pow_le_pow_left' h' b
    _ = Poly (a * b) V := (pow_mul _ a b).symm

/-- If the members of `U` are affine in each of the two spaces `V` and `W`, then `Poly d U ≤ Poly d V * Poly d W`. -/
theorem Poly.le_mul {U V W : Submodule F2 (Ω → F2)} (h : U ≤ V ⊔ W ⊔ V * W) (d : ℕ) :
    Poly d U ≤ Poly d V * Poly d W := by
  simp only [Poly]
  rw [← mul_pow]
  refine pow_le_pow_left' (sup_le ?_ (h.trans (sup_le (sup_le ?_ ?_) ?_))) d
  · simpa only [mul_one] using mul_le_mul' (le_sup_left : 1 ≤ 1 ⊔ V) (le_sup_left : 1 ≤ 1 ⊔ W)
  · simpa only [mul_one] using mul_le_mul' (le_sup_right : V ≤ 1 ⊔ V) (le_sup_left : 1 ≤ 1 ⊔ W)
  · simpa only [one_mul] using mul_le_mul' (le_sup_left : 1 ≤ 1 ⊔ V) (le_sup_right : W ≤ 1 ⊔ W)
  · exact mul_le_mul' le_sup_right le_sup_right

/-- The products of at most `d` distinct members of a family span the polynomials of degree at most `d` in its
span. -/
theorem Poly.span_range (d : ℕ) (g : ι → Ω → F2) :
    Poly d (Submodule.span F2 (Set.range g)) =
      Submodule.span F2 {f | ∃ S : Finset ι, S.card ≤ d ∧ f = ∏ i ∈ S, g i} := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  -- One more factor either is new or, since g i * g i = g i, changes nothing.
  · induction d with
    | zero =>
      rw [Poly, pow_zero, Submodule.one_le]
      exact Submodule.subset_span ⟨∅, le_rfl, rfl⟩
    | succ d ih =>
      rw [Poly, pow_succ]
      refine (mul_le_mul_left ih _).trans ?_
      rw [Submodule.one_eq_span, ← Submodule.span_union, Submodule.span_mul_span]
      refine Submodule.span_mono ?_
      rintro _ ⟨_, ⟨S, hS, rfl⟩, _, rfl | ⟨i, rfl⟩, rfl⟩
      · exact ⟨S, hS.trans d.le_succ, mul_one _⟩
      · refine ⟨insert i S, (Finset.card_insert_le i S).trans (Nat.succ_le_succ hS), ?_⟩
        by_cases hi : i ∈ S
        · have hg : g i * g i = g i := funext fun x => F2.mul_self _
          simp only [Finset.insert_eq_of_mem hi]
          rw [← Finset.prod_erase_mul S g hi, mul_assoc, hg]
        · simp only [Finset.prod_insert hi, mul_comm]
  · rintro _ ⟨S, hS, rfl⟩
    refine Poly.mono (d := ∑ _i ∈ S, 1) (by simpa using hS) le_rfl (Poly.prod_mem S _ g fun i _ => ?_)
    exact Poly.le_poly le_rfl _ (Submodule.subset_span ⟨i, rfl⟩)

theorem bit_mem_bitsOf (u : Ω → ι → F2) (i : ι) : (fun x => u x i) ∈ bitsOf u :=
  Submodule.subset_span ⟨i, rfl⟩

theorem bitsOf_le {u : Ω → ι → F2} {A : Submodule F2 (Ω → F2)} (h : ∀ i, (fun x => u x i) ∈ A) : bitsOf u ≤ A :=
  Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i)

/-- Each bit of a bilinear expression is a sum of products of bits of its arguments. -/
theorem bilin_mem {I J L : Type} [Fintype I] [Fintype J] (B : (I → F2) →ₗ[F2] (J → F2) →ₗ[F2] (L → F2))
    {t : Ω → I → F2} {u : Ω → J → F2} {A : Submodule F2 (Ω → F2)}
    (h : ∀ i j, ((fun x => t x i) * fun x => u x j) ∈ A) (l : L) : (fun x => B (t x) (u x) l) ∈ A := by
  classical
  have e : (fun x => B (t x) (u x) l) =
      ∑ i, ∑ j, B (Pi.single i 1) (Pi.single j 1) l • ((fun x => t x i) * fun x => u x j) := by
    ext x
    conv_lhs => rw [pi_eq_sum_univ' (t x), pi_eq_sum_univ' (u x)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
      Pi.mul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  exact A.sum_mem fun i _ => A.sum_mem fun j _ => A.smul_mem _ (h i j)

theorem monom_mem_poly (u : Ω → ι → F2) {S : Finset ι} {d : ℕ} (h : S.card ≤ d) :
    (fun x => monom S (u x)) ∈ Poly d (bitsOf u) := by
  rw [bitsOf, Poly.span_range]
  exact Submodule.subset_span ⟨S, h, funext fun x => by simp [monom]⟩

/-- A function of degree at most `d` of a string is a polynomial of degree at most `d` in the bits of the string. -/
theorem comp_mem_poly [Fintype ι] {d : ℕ} {f : (ι → F2) → F2} (hf : DegLE f d) (u : Ω → ι → F2) :
    (fun x => f (u x)) ∈ Poly d (bitsOf u) := by
  classical
  obtain ⟨c, high, eq⟩ := hf.exists_coeff
  rw [show (fun x => f (u x)) = ∑ S, c S • fun x => monom S (u x) from funext fun x => by simp [eq]]
  refine sum_mem fun S _ => ?_
  by_cases hS : S.card ≤ d
  exacts [Submodule.smul_mem _ _ (monom_mem_poly u hS), by simp [high S (not_le.1 hS)]]

section Bilinear
variable {I J L M : Type} [Fintype I] [Fintype J] [AddCommGroup M] [Module F2 M]

/-- The bilinear map taking prescribed values on pairs of unit vectors. -/
def bilinOf (c : I → J → M) : (I → F2) →ₗ[F2] (J → F2) →ₗ[F2] M :=
  Fintype.linearCombination F2 fun i => Fintype.linearCombination F2 (c i)

theorem bilinOf_apply (c : I → J → L → F2) (t : I → F2) (u : J → F2) :
    bilinOf c t u = fun l => ∑ i, ∑ j, t i * (u j * c i j l) := by
  ext l
  simp [bilinOf, Fintype.linearCombination_apply, Finset.mul_sum]

end Bilinear

end Pke.NormalForm
