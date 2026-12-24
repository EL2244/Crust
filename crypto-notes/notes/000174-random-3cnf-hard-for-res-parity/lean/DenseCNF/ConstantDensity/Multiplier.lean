import DenseCNF.ConstantDensity.Deletion
import DenseCNF.ConstantDensity.WideLines
import Shared.ProofSystems.ParityResolution.Basic
/-!
# From a small refutation to one of low degree (Section 12.2)

We multiply every line by a polynomial `f` that vanishes wherever a wide line is false. This gives a polynomial calculus
derivation of `f` in low degree. Summing over the variables of a top monomial then turns `f` into 1.
-/
noncomputable section
namespace DenseCNF.Sparse
open ProofSystems PolynomialCalculus Finset
variable {n r d : ℕ} {Φ : CNF (Fin n)} {lines : List (LinearClause (Fin n))} {f : Poly (Fin n)}
  {𝒯 : Finset (Finset (Fin n))} {T T' : Finset (Fin n)}

/-! ## Multiplying a refutation by `f` -/

/-- Every line, multiplied by `f`, has a derivation of low degree. -/
theorem derives_mul_falsity (width : Φ.WidthAtMost 3) (hr : 0 < r)
    (derivation : Derivation (ParityResolution.Infers Φ.toLinear) lines) (degree : HasCubeDegreeLE f d)
    (kills : ∀ C ∈ lines, r < codim C → f ∈ vanishing C) : ∀ C ∈ lines, Derives 𝔽₂ Φ (d + 3 * r) (f * falsity C) := by
  -- Where `f` is 1, the wide lines are never false, so there every line is a polynomial of degree `r`.
  have low (C) (hC : C ∈ lines) : ∃ g : Poly (Fin n), HasCubeDegreeLE g r ∧ f * falsity C = f * g := by
    by_cases wide : r < codim C
    · refine ⟨0, HasDegreeLEIn.const 0, funext fun x => ?_⟩
      simpa [falsity] using mem_vanishing.1 (kills C hC wide) x
    · exact ⟨_, HasDegreeLEIn.mono (degree_le_codim C) (not_lt.1 wide), rfl⟩
  refine derivation.forall_mem_within fun premises C infers hC earlier ih => ?_
  cases infers with
  | clause given =>
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 given
    have := width A hA
    exact ((Derives.of_mem hA (by omega)).mul (degree_falsity A) degree (by omega)).congr fun x => by
      by_cases h : A.Holds x <;> simp [falsity, Clause.falsity, h]
  | @implied A B _ implies =>
    obtain ⟨a, ha, fa⟩ := low A (earlier (by simp))
    obtain ⟨b, hb, fb⟩ := low B (earlier (by simp))
    obtain ⟨c, hc, fc⟩ := low C hC
    -- Where `C` is false, either `A` is false, or `A` is true and `B` is false.
    have split : f * falsity C = c * (f * falsity A) + c * (1 - a) * (f * falsity B) := by
      have cases : falsity C = falsity C * falsity A + falsity C * (1 - falsity A) * falsity B := funext fun x => by
        by_cases A.Holds x <;> by_cases B.Holds x <;> simp_all [falsity]
      linear_combination f * cases + (falsity A + (1 - falsity A) * falsity B) * fc - c * falsity B * fa
    have degreeA : HasCubeDegreeLE (f * falsity A) (d + r) := fa ▸ HasDegreeLEIn.mul degree ha
    have degreeB : HasCubeDegreeLE (f * falsity B) (d + r) := fb ▸ HasDegreeLEIn.mul degree hb
    rw [split]
    exact ((ih A (by simp)).mul degreeA hc (by omega)).add
      ((ih B (by simp)).mul degreeB (HasDegreeLEIn.mul hc ((HasDegreeLEIn.const 1).sub ha)) (by omega))

/-! ## Turning `f` into 1 -/

/-- The sum of a polynomial over all values of the variables of `T`. -/
def sumOver (T : Finset (Fin n)) : Poly (Fin n) →ₗ[𝔽₂] Poly (Fin n) :=
  ∑ ones ∈ T.powerset, LinearMap.funLeft 𝔽₂ 𝔽₂ fun x => T.piecewise (fun v => decide (v ∈ ones)) x

theorem sumOver_apply (x : Fin n → Bool) :
    sumOver T f x = ∑ ones ∈ T.powerset, f (T.piecewise (fun v => decide (v ∈ ones)) x) := by
  simp only [sumOver, LinearMap.sum_apply, Finset.sum_apply, LinearMap.funLeft_apply]

theorem sumOver_term_self : sumOver T (term 𝔽₂ T) = 1 := by
  ext x
  rw [sumOver_apply, sum_eq_single_of_mem T (mem_powerset_self T)]
  · simp +contextual [term, piecewise]
  · intro ones sub ne
    obtain ⟨v, hv, zero⟩ := exists_of_ssubset ((mem_powerset.1 sub).ssubset_of_ne ne)
    simpa [term] using ⟨v, hv, by simp [hv, zero]⟩

/-- Modulo 2, a monomial sums to 0 over a variable that it lacks. -/
theorem sumOver_term_of_not_subset (h : ¬T ⊆ T') : sumOver T (term 𝔽₂ T') = 0 := by
  obtain ⟨v, hv, lacks⟩ := not_subset.1 h
  ext x
  rw [sumOver_apply, congrArg powerset (insert_erase hv).symm, sum_powerset_insert (notMem_erase v T)]
  refine (by decide : ∀ a b : 𝔽₂, a = b → a + b = 0) _ _ (sum_congr rfl fun ones _ => ?_)
  simp only [term, piecewise]
  grind

/-- The linear combinations of the monomials whose sets of variables are in `𝒯`. -/
def combinations (𝒯 : Finset (Finset (Fin n))) : Space (Poly (Fin n)) :=
  Submodule.span 𝔽₂ (Set.range fun T : 𝒯 => term 𝔽₂ T.1)

theorem dim_combinations : dim (combinations 𝒯) = #𝒯 :=
  (finrank_span_eq_card (linearIndependent_term.comp _ Subtype.val_injective)).trans (Fintype.card_coe 𝒯)

theorem combinations_le_polys (sizes : ∀ T ∈ 𝒯, #T = d) : combinations 𝒯 ≤ polys (Fin n) d :=
  Submodule.span_le.2 (Set.range_subset_iff.2 fun T => sizes T T.2 ▸ degree_term T.1)

/-- A nonzero homogeneous polynomial sums to 1 over the variables of any of its monomials. -/
theorem exists_sumOver_eq_one (sizes : ∀ T ∈ 𝒯, #T = d) (hf : f ∈ combinations 𝒯) (nonzero : f ≠ 0) :
    ∃ T ∈ 𝒯, sumOver T f = 1 := by
  obtain ⟨coeff, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hf
  obtain ⟨T, -, hT⟩ := exists_ne_zero_of_sum_ne_zero nonzero
  have one : coeff T = 1 := (by decide : ∀ a : 𝔽₂, a ≠ 0 → a = 1) _ (left_ne_zero_of_smul hT)
  refine ⟨T, T.2, ?_⟩
  rw [map_sum, Fintype.sum_eq_single T, one, one_smul, sumOver_term_self]
  intro T' ne
  rw [map_smul, sumOver_term_of_not_subset, smul_zero]
  exact fun sub => ne (Subtype.ext (eq_of_subset_of_card_le sub (by rw [sizes T T.2, sizes T' T'.2])).symm)

/-- **Lemma 12.2.** If a 3-CNF has a refutation with `S` lines, and `𝒯` is a family of more than
`S * (n - r + d).choose d` sets of `d` variables, then deleting one of these sets leaves a CNF with a polynomial
calculus refutation of degree `d + 3 r`. -/
theorem exists_low_degree (width : Φ.WidthAtMost 3) (hr : 0 < r)
    (refutes : ParityResolution.Refutation Φ.toLinear lines) (sizes : ∀ T ∈ 𝒯, #T = d)
    (many : lines.length * (n - r + d).choose d < #𝒯) : ∃ T ∈ 𝒯, Derives 𝔽₂ (delete T Φ) (d + 3 * r) 1 := by
  have low := combinations_le_polys sizes
  obtain ⟨f, hf, nonzero, kills⟩ := exists_multiplier lines low (many.trans_eq dim_combinations.symm)
  have derived : Derives 𝔽₂ Φ (d + 3 * r) f :=
    (derives_mul_falsity width hr refutes.1 (low hf) kills [] refutes.2).congr (by simp [falsity])
  obtain ⟨T, hT, one⟩ := exists_sumOver_eq_one sizes hf nonzero
  have restricted (a) : Derives 𝔽₂ (delete T Φ) (d + 3 * r) fun x => f (T.piecewise a x) :=
    derives_restrict derived (fun C hC => (width C hC).trans (by omega)) a fun C hC => .inr (List.mem_map_of_mem hC)
  refine ⟨T, hT, (Derives.sum (s := T.powerset) fun ones _ => restricted (· ∈ ones)).congr fun x => ?_⟩
  rw [← one, sumOver_apply, Finset.sum_apply]

end DenseCNF.Sparse
