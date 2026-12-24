import BlockCiphers.SumsOfProducts.NumberOnTheForehead.SpansAndSubalgebras
import Foundations.Math.Linear
import Foundations.Math.PolyFun

/-! If a space lies in a sum of multiples of spaces, then linear maps split its elements into summands
(`exists_split`). For a vector that depends polynomially on a parameter, polynomials of low degree in its value at
zero are interpolated from its values at the nonzero elements of a finite field (`aff_pow_le_iSup`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Forehead

variable {K R ι J : Type} [Field K] [CommRing R] [Algebra K R] {U U' : Submodule K R}

/-- If a linear relation relates every element of `U` to something, then on `U` it contains a linear map. -/
theorem exists_linear_choice (L : Submodule K (R × (J → R))) (h : U ≤ L.map (LinearMap.fst K R (J → R))) :
    ∃ π : J → R →ₗ[K] R, ∀ u ∈ U, (u, fun j => π j u) ∈ L := by
  obtain ⟨g, hg⟩ := exists_apply_eq_of_mem_range ((LinearMap.fst K R (J → R)).domRestrict L)
  refine ⟨fun j => .proj j ∘ₗ .snd K R (J → R) ∘ₗ L.subtype ∘ₗ g, fun u hu => ?_⟩
  have hu : (g u).1.1 = u := hg u (by simpa only [LinearMap.range_domRestrict] using h hu)
  exact (Prod.ext hu rfl : (g u).1 = (u, (g u).1.2)) ▸ (g u).2

/-- Splitting of a space that is contained in a sum of multiples of spaces. -/
theorem exists_split [Fintype J] (a : J → R) (W : J → Submodule K R) (h : U ≤ ⨆ j, (K ∙ a j) * W j) :
    ∃ π : J → R →ₗ[K] R, ∀ u ∈ U, (∀ j, π j u ∈ W j) ∧ u = ∑ j, a j * π j u := by
  classical
  let total : (J → R) →ₗ[K] R := ∑ j, LinearMap.mulLeft K (a j) ∘ₗ .proj j
  let L := (Submodule.pi Set.univ W).map (total.prod .id)
  have hL : U ≤ L.map (LinearMap.fst K R (J → R)) := h.trans <| iSup_le fun j x hx => by
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_span_singleton_mul.1 hx
    refine ⟨_, ⟨Pi.single j w, Submodule.le_comap_single_pi W hw, rfl⟩, ?_⟩
    simp [total, Pi.single_apply]
  obtain ⟨π, hπ⟩ := exists_linear_choice L hL
  refine ⟨π, fun u hu => ?_⟩
  obtain ⟨w, hw, eq⟩ := hπ u hu
  obtain ⟨hu, rfl⟩ : total w = u ∧ w = fun j => π j u := Prod.ext_iff.1 eq
  exact ⟨fun j => hw j trivial, by simpa [total] using hu.symm⟩

/-- For a polynomial over an algebra, the value at zero is interpolated from the values at the nonzero elements
of the finite base field. -/
theorem _root_.Pke.IsPolyFun.apply_zero_mem [Fintype K] {d : ℕ} {f : R → R} (hf : IsPolyFun d f)
    (hd : d + 1 < Fintype.card K) (h : ∀ θ : Kˣ, f (algebraMap K R θ) ∈ U) : f 0 ∈ U := by
  classical
  obtain ⟨p, hp, hf⟩ := hf
  have hsum : ∑ θ : K, f (algebraMap K R θ) = 0 := by
    simp only [hf, Polynomial.eval_eq_sum_range]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [← map_pow, ← Finset.mul_sum, ← map_sum]
    rw [FiniteField.sum_pow_lt_card_sub_one K i (by have := Finset.mem_range.1 hi; omega), map_zero, mul_zero]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ 0, map_zero] at hsum
  rw [eq_neg_of_add_eq_zero_left hsum]
  exact neg_mem (sum_mem fun θ _ => h (Units.mk0 θ.1 θ.2))

theorem isPolyFun_prod {v : R → ι → R} {d e : ℕ} (hv : ∀ i, IsPolyFun d fun θ => v θ i) {l : Multiset ι}
    (hl : l.card ≤ e) : IsPolyFun (e * d) fun θ => (l.map (v θ)).prod := by
  refine .mono ?_ (Nat.mul_le_mul_right d hl)
  clear hl
  induction l using Multiset.induction with
  | empty => simpa using IsPolyFun.const 0 (1 : R)
  | cons i l ih => simpa [add_mul, add_comm d] using (hv i).mul ih

/-- Interpolation at zero for a vector that depends polynomially on a parameter, using all nonzero elements of
the field as values of the parameter. -/
theorem aff_pow_le_iSup [Fintype K] {v : R → ι → R} {d e : ℕ} (hv : ∀ i, IsPolyFun d fun θ => v θ i)
    (he : e * d + 1 < Fintype.card K) : aff K (v 0) ^ e ≤ ⨆ θ : Kˣ, aff K (v (algebraMap K R θ)) ^ e := by
  refine (one_mul _).ge.trans (mul_aff_pow_le fun u hu l hl => ?_)
  obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hu
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ ((isPolyFun_prod hv hl).apply_zero_mem he fun θ =>
    Submodule.mem_iSup_of_mem θ (prod_mem_aff_pow hl))

end Pke.Keys.Forehead
