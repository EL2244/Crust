import DegreeFalls.Curve.Interpolation.AnyValue
import DegreeFalls.Curve.Interpolation.Horace
import DegreeFalls.Curve.Walks

/-!
# The interpolation problem (Section 6.2)

Consider polynomials of bounded degree in each variable that vanish wherever two variables of different colours are at
the same chosen point of the curve. Proposition 6.4 says that a solution in all variables but one extends to a solution
in all of them. The budgets (6.1) provide the degrees that it asks for. There are three steps.

1. No walk through transcendental points closes up (`Walks.lean`), so ties between such points form a forest.
2. Therefore the Horace method extends solutions from transcendental values (`Interpolation/Horace.lean`).
3. By partial fractions they then extend from every value but those of the chosen points
   (`Interpolation/AnyValue.lean`).

The example is built over a field with transcendental elements. The last section brings the proposition down to the
algebraic closure of `𝔽₂`.
-/

namespace DegreeFalls.Curve
open Finset Function MvPolynomial

variable {K V : Type} [Field K] [IsAlgClosed K] [Algebra 𝔽₂ K] [CharP K 2]

/-- **Step 1.** Ties between transcendental points form a forest. -/
theorem isForest_transcendental {k : Colour → ℕ} (hk : ∀ χ, Odd (k χ) ∧ 3 ≤ k χ) :
    IsForest (phi k) {u : K | Transcendental 𝔽₂ u} where
  ne_zero χ hu zero := (transcendental_phi_iff (Nat.le_of_succ_le (hk χ).2)).2 hu (zero ▸ isAlgebraic_zero)
  closed := transcendental_of_phi_eq (Nat.le_of_succ_le (hk _).2)
  injective walk := walk.injective hk

variable [Fintype V] [DecidableEq V]

/-- **Step 2.** If every variable has enough degree for all its pairs and for one tie, then solutions extend from a
transcendental value of any variable. -/
theorem extends_of_transcendental {k : Colour → ℕ} (hk : ∀ χ, Odd (k χ) ∧ 3 ≤ k χ) {P : Finset K}
    (hP : ∀ p ∈ P, IsAlgebraic 𝔽₂ p ∧ ∀ χ, phi k χ p ≠ 0) {colour : V → Colour} {e : V → ℕ}
    (budget : ∀ v, #P / k (colour v) + ∑ v' with colour v' ≠ colour v, k (colour v') ≤ e v) (v₀ : V) {a : K}
    (ha : Transcendental 𝔽₂ a) : Extends e (loci k colour P) {η | η v₀ = a} := by
  have two_le (χ : Colour) : 2 ≤ k χ := Nat.le_of_succ_le (hk χ).2
  let 𝓟 : Problem K V :=
    { cover χ := cover (hk χ).1 (two_le χ), colour, points := P, generic := {u | Transcendental 𝔽₂ u}
      forest := isForest_transcendental hk
      notMem_generic p hp := not_not.2 (hP p hp).1
      ne_zero p hp := (hP p hp).2 }
  have generic : 𝓟.IsGeneric v₀ a := by
    obtain ⟨u, rfl⟩ := (𝓟.φ v₀).exists_eq (t := a) fun zero => ha (zero ▸ isAlgebraic_zero)
    exact ⟨u, (transcendental_phi_iff (two_le (colour v₀))).1 ha, rfl⟩
  exact 𝓟.extends_of_one_fixed generic budget

variable [Algebra.Transcendental 𝔽₂ K]

omit [IsAlgClosed K] [CharP K 2] [Fintype V] in
/-- **Step 3.** Solutions then extend from every value at which the variable is at none of the chosen points. -/
theorem extends_of_new {k : Colour → ℕ} {P : Finset K} {colour : V → Colour} {e : V → ℕ} {v₀ : V} {ξ : K}
    (generic : ∀ a : K, Transcendental 𝔽₂ a → Extends e (loci k colour P) {η | η v₀ = a})
    (new : ∀ p ∈ P, phi k (colour v₀) p ≠ ξ) : Extends e (loci k colour P) {η | η v₀ = ξ} := by
  classical
  refine .of_infinite (B := P.image (phi k (colour v₀))) infinite_transcendental ?_ generic (by simpa using new)
  rintro η ⟨v, v', ne, p, hp, eq, eq'⟩ away a
  have other {v} (eq : η v = phi k (colour v) p) : update η v₀ a v = phi k (colour v) p := by
    rwa [update_of_ne]
    rintro rfl
    exact away (eq ▸ mem_image_of_mem _ hp)
  exact ⟨v, v', ne, p, hp, other eq, other eq'⟩

/-- **Proposition 6.4.** Let every variable have enough degree for all its pairs and for one tie. A polynomial that
vanishes on the loci within the hyperplane `v₀ = ξ` agrees there with one that vanishes on all the loci. -/
theorem exists_extension {k : Colour → ℕ} (hk : ∀ χ, Odd (k χ) ∧ 3 ≤ k χ) {P : Finset K}
    (hP : ∀ p ∈ P, IsAlgebraic 𝔽₂ p ∧ ∀ χ, phi k χ p ≠ 0) {colour : V → Colour} {e : V → ℕ}
    (budget : ∀ v, #P / k (colour v) + ∑ v' with colour v' ≠ colour v, k (colour v') ≤ e v)
    {v₀ : V} {ξ : K} (new : ∀ p ∈ P, phi k (colour v₀) p ≠ ξ) {Ψ : MvPolynomial V K} (deg : ∀ v, degreeOf v Ψ ≤ e v)
    (vanishes : ∀ η ∈ loci k colour P, η v₀ = ξ → eval η Ψ = 0) :
    ∃ F : MvPolynomial V K, (∀ v, degreeOf v F ≤ e v) ∧ (∀ η ∈ loci k colour P, eval η F = 0) ∧
      ∀ η : V → K, η v₀ = ξ → eval η F = eval η Ψ := by
  have extension := extends_of_new (fun _ => extends_of_transcendental hk hP budget v₀) new
  obtain ⟨F, deg_F, zero, agrees⟩ := extension _ (.of_mvPolynomial deg) vanishes
  obtain ⟨p, deg_p, eq⟩ := deg_F.exists_mvPolynomial
  exact ⟨p, deg_p, fun η hη => (eq η).trans (zero η hη), fun η hη => (eq η).trans (agrees η hη)⟩

/-! ## The same over the algebraic closure of `𝔽₂` -/

section descent
variable {k₀ : Type} [Field k₀] [Algebra k₀ K]

omit [IsAlgClosed K] [Algebra 𝔽₂ K] [CharP K 2] [Algebra.Transcendental 𝔽₂ K] [Fintype V] [DecidableEq V] in
/-- A polynomial that vanishes where some variables have given values does so over a larger field too. -/
private theorem eval_map_eq_zero [Infinite k₀] {Ψ : MvPolynomial V k₀} {A : Set V} {c : V → k₀}
    (zero : ∀ η : V → k₀, (∀ v ∈ A, η v = c v) → eval η Ψ = 0) {η : V → K}
    (hη : ∀ v ∈ A, η v = algebraMap k₀ K (c v)) : eval η (map (algebraMap k₀ K) Ψ) = 0 := by
  classical
  let g (v : V) : MvPolynomial V k₀ := if v ∈ A then C (c v) else X v
  have substituted : bind₁ g Ψ = 0 := MvPolynomial.funext fun η₀ => by
    rw [← coe_aeval_eq_eval, map_zero, RingHom.coe_coe, aeval_bind₁]
    exact zero _ fun v hv => by simp [g, hv]
  have same : η = fun v => aeval η (g v) := funext fun v => by
    by_cases hv : v ∈ A <;> simp [g, hv, hη]
  rw [eval_map, ← aeval_def, same, ← aeval_bind₁, substituted, map_zero]

omit [IsAlgClosed K] [Algebra 𝔽₂ K] [CharP K 2] [Algebra.Transcendental 𝔽₂ K] [Fintype V] [DecidableEq V] in
/-- A linear retraction onto the smaller field, applied to the coefficients, keeps the degrees and the values. -/
private theorem exists_descent (F : MvPolynomial V K) :
    ∃ F₀ : MvPolynomial V k₀, (∀ v, degreeOf v F₀ ≤ degreeOf v F) ∧
      ∀ (η : V → k₀) (c : k₀), eval (fun v => algebraMap k₀ K (η v)) F = algebraMap k₀ K c → eval η F₀ = c := by
  classical
  obtain ⟨π, hπ⟩ := (Algebra.linearMap k₀ K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap k₀ K).injective)
  refine ⟨∑ m ∈ F.support, monomial m (π (F.coeff m)), fun v => ?_, fun η c value => ?_⟩
  · refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun m hm => degreeOf_le_iff.2 fun m' hm' => ?_)
    rw [mem_singleton.1 (support_monomial_subset hm')]
    exact monomial_le_degreeOf v hm
  · have retract : π (algebraMap k₀ K c) = c := LinearMap.congr_fun hπ c
    rw [← retract, ← value, eval_eq (f := F), map_sum, map_sum]
    refine sum_congr rfl fun m _ => ?_
    simp only [eval_monomial, Finsupp.prod, ← map_pow, ← map_prod]
    rw [mul_comm (F.coeff m), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

end descent

/-- **Proposition 6.4 over the algebraic closure of `𝔽₂`,** which contains the points, the value and the
coefficients. -/
theorem exists_extension_closure {k : Colour → ℕ} (hk : ∀ χ, Odd (k χ) ∧ 3 ≤ k χ) {P : Finset (AlgebraicClosure 𝔽₂)}
    (hP : ∀ p ∈ P, ∀ χ, phi k χ p ≠ 0) {colour : V → Colour} {e : V → ℕ}
    (budget : ∀ v, #P / k (colour v) + ∑ v' with colour v' ≠ colour v, k (colour v') ≤ e v)
    {v₀ : V} {ξ : AlgebraicClosure 𝔽₂} (new : ∀ p ∈ P, phi k (colour v₀) p ≠ ξ)
    {Ψ : MvPolynomial V (AlgebraicClosure 𝔽₂)} (deg : ∀ v, degreeOf v Ψ ≤ e v)
    (vanishes : ∀ η ∈ loci k colour P, η v₀ = ξ → eval η Ψ = 0) :
    ∃ F : MvPolynomial V (AlgebraicClosure 𝔽₂), (∀ v, degreeOf v F ≤ e v) ∧
      (∀ η ∈ loci k colour P, eval η F = 0) ∧ ∀ η, η v₀ = ξ → eval η F = eval η Ψ := by
  classical
  let K := AlgebraicClosure (RatFunc 𝔽₂)
  have : Algebra.Transcendental 𝔽₂ K :=
    ⟨_, (transcendental_algebraMap_iff (algebraMap (RatFunc 𝔽₂) K).injective).2 RatFunc.transcendental_X⟩
  let ι : AlgebraicClosure 𝔽₂ →ₐ[𝔽₂] K := IsAlgClosed.lift
  let := ι.toRingHom.toAlgebra
  have value (χ p) : phi k χ (ι p) = ι (phi k χ p) := (map_phi ι.toRingHom k χ p).symm
  obtain ⟨F, deg_F, zero, agrees⟩ := exists_extension (P := P.image ι) (colour := colour) (e := e) (v₀ := v₀)
    (ξ := ι ξ) (Ψ := map (algebraMap _ K) Ψ) hk
    (forall_mem_image.2 fun p hp => ⟨.algHom ι (Algebra.IsAlgebraic.isAlgebraic p), fun χ => by
      rw [value, map_ne_zero]; exact hP p hp χ⟩)
    (by rwa [card_image_of_injective (f := ι) _ ι.injective])
    (forall_mem_image.2 fun p hp => by rw [value]; exact ι.injective.ne (new p hp))
    (fun v => degreeOf_le_iff.2 fun m hm => degreeOf_le_iff.1 (deg v) m (support_map_subset _ _ hm)) <| by
      rintro η ⟨v, v', ne, _, mem, eq, eq'⟩ at_ξ
      obtain ⟨p, hp, rfl⟩ := mem_image.1 mem
      rw [value] at eq eq'
      have other {v} (eq : η v = ι (phi k (colour v) p)) : v ≠ v₀ := by
        rintro rfl
        exact new p hp (ι.injective (eq.symm.trans at_ξ))
      refine eval_map_eq_zero (A := {v, v', v₀}) (c := update (fun v => phi k (colour v) p) v₀ ξ) (fun η₀ h => ?_) ?_
      · refine vanishes η₀ ⟨v, v', ne, p, hp, ?_, ?_⟩ ?_
        · rw [h v (by simp), update_of_ne (other eq)]
        · rw [h v' (by simp), update_of_ne (other eq')]
        · rw [h v₀ (by simp), update_self]
      · rintro _ (rfl | rfl | rfl)
        · rwa [update_of_ne (other eq)]
        · rwa [update_of_ne (other eq')]
        · rwa [update_self]
  obtain ⟨F₀, deg_F₀, values⟩ := exists_descent (k₀ := AlgebraicClosure 𝔽₂) F
  refine ⟨F₀, fun v => (deg_F₀ v).trans (deg_F v), ?_, fun η hη => values η _ ?_⟩
  · rintro η ⟨v, v', ne, p, hp, eq, eq'⟩
    refine values η 0 ((zero _ ⟨v, v', ne, ι p, mem_image_of_mem _ hp, ?_, ?_⟩).trans (map_zero _).symm)
    exacts [(congrArg ι eq).trans (value _ p).symm, (congrArg ι eq').trans (value _ p).symm]
  · rw [agrees _ (congrArg ι hη), eval_map, eval₂_comp]
    rfl

end DegreeFalls.Curve
