import RankBarrier.Amplification
import RankBarrier.Limits.Grid
import RankBarrier.Limits.Parameters
import Shared.Algebra.MvPolynomial.Lines

/-!
# Choosing the matrix after the circuit (Corollaries 8.2 and 8.4)

All the easy polynomials come from one polynomial map. A matrix has high rank at some value of the parameters, so it has
high rank outside the zeros of one minor. A generic value of the parameters therefore serves a whole list of matrices, and a
random value serves any matrix.
-/

namespace RankBarrier

open MvPolynomial

variable {F ι κ : Type} [Field F] {n d a e : ℕ} {δ v θ : ℝ} {W : Set (AddMonoidAlgebra F ι)}
  {Easy : AddMonoidAlgebra F ι → Prop}

/-- If the field is not a union of finite sets indexed by `J`, then nonzero polynomials indexed by `J` have a common
non-zero. The coordinates are chosen one at a time. -/
theorem exists_common_nonzero [Fintype κ] {J : Type} (large : ∀ bad : J → Set F, (∀ j, (bad j).Finite) → ⋃ j, bad j ≠ .univ)
    (Γ : J → MvPolynomial κ F) (ξ₀ : J → κ → F) (ne : ∀ j, eval (ξ₀ j) (Γ j) ≠ 0) : ∃ ξ, ∀ j, eval ξ (Γ j) ≠ 0 := by
  classical
  suffices ∀ s : Finset κ, ∃ ξ : κ → F, ∀ j, eval (fun i => if i ∈ s then ξ i else ξ₀ j i) (Γ j) ≠ 0 by simpa using this .univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simpa using ne⟩
  | insert i s hi ih =>
    obtain ⟨ξ, hξ⟩ := ih
    let point (j : J) (i : κ) := if i ∈ s then ξ i else ξ₀ j i
    have line (j : J) : restrictAxis (point j) i (Γ j) ≠ 0 := fun h =>
      hξ j (by simpa [h] using (eval_restrictAxis (point j) i (Γ j) (point j i)).symm)
    obtain ⟨τ, hτ⟩ := (Set.ne_univ_iff_exists_notMem _).1 (large _ fun j => Polynomial.finite_setOfPred_isRoot (line j))
    refine ⟨Function.update ξ i τ, fun j zero => hτ (Set.mem_iUnion.2 ⟨j, (eval_restrictAxis _ _ _ _).trans ?_⟩)⟩
    refine Eq.trans (congrArg (eval · (Γ j)) (_root_.funext fun l => ?_)) zero
    by_cases h : l = i <;> simp [h, point]

theorem IsPolyMap.coeff {Φ : (κ → F) → AddMonoidAlgebra F ι} (h : IsPolyMap e Φ) (u : ι) :
    HasDegreeLE (fun ξ => (Φ ξ).coeff u) e :=
  h.hasDegreeLE ⟨⟨(·.coeff u), fun _ _ => rfl⟩, fun _ _ => rfl⟩

/-- If some value of the parameters attains the fraction `θ` of the rank, random values lose little more. -/
theorem PolyMatrix.Attains.le_expectedRank [Fintype κ] {N : PolyMatrix F ι a} {Φ : (κ → F) → AddMonoidAlgebra F ι}
    {ξ₀ : κ → F} (h : N.Attains W θ (Φ ξ₀)) (hθ : 0 ≤ θ) (degree : IsPolyMap e Φ) {A : Finset F} (hA : A.Nonempty) :
    ∀ g ∈ W, θ * (1 - a * e / A.card) * N.rank g.coeff ≤ N.expectedRank Φ A := fun g hg => by
  classical
  rw [mul_comm θ, mul_assoc]
  rcases le_total (1 - a * e / A.card : ℝ) 0 with neg | pos
  · exact (mul_nonpos_of_nonpos_of_nonneg neg (mul_nonneg hθ (Nat.cast_nonneg _))).trans
      (Finset.expect_nonneg fun _ _ => Nat.cast_nonneg _)
  · have grid := (N.isPolyMap degree.coeff).le_average_rank hA ξ₀
    rw [Nat.cast_mul] at grid
    exact (mul_le_mul_of_nonneg_left (h g hg) pos).trans grid

variable [Infinite F] [AddMonoid ι] {X : ∀ (K : Type) [Field K], Set (AddMonoidAlgebra K ι)}

/-- **One polynomial map defeats every matrix.** Parameters from a subfield `L` give sums of elements of the cone over `L`. -/
theorem IsEasyCone.exists_generator (cone : IsEasyCone a δ W Easy (X F) v) (family : IsPolynomialFamily e X)
    (h : Statements.Standing n d a δ) {L : Type} [Field L] (φ : L →+* F) :
    ∃ (k : ℕ) (Φ : (Fin k → F) → AddMonoidAlgebra F ι), IsPolyMap e Φ ∧
      (∀ ξ, Φ (φ ∘ ξ) ∈ AddMonoidAlgebra.mapRingHom ι φ '' sums (kappa F a δ * v) (X L)) ∧
      ∀ N : PolyMatrix F ι a, ∃ ξ, N.Attains W (1 - δ) (Φ ξ) := by
  have zero : 0 ∈ X F := by
    obtain ⟨S, -, rfl⟩ := cone.subspace
    obtain ⟨x, hx, -⟩ := cone.ratio 0 0 0 0 S.zero_mem
    simpa using cone.isCone 0 x hx
  obtain ⟨κ, _, Φ, degree, covers, rational⟩ := (family L F φ).sums zero (kappa F a δ * v)
  let index := Fintype.equivFin κ
  refine ⟨_, fun ξ => Φ (ξ ∘ index), (degree.comp fun i => hasDegreeLE_apply (index i)).mono (mul_one e).le,
    fun ξ => rational (ξ ∘ index), fun N => ?_⟩
  have cone' : IsEasyCone a δ W (· ∈ Set.range Φ) (X F) v := { cone with easy := covers }
  obtain ⟨_, -, ⟨ξ, rfl⟩, attains⟩ := cone'.barrier h.a_pos h.δ_pos h.δ_lt_one N
  exact ⟨ξ ∘ index.symm, by simpa [Function.comp_def] using attains⟩

/-- **Corollaries 8.2 and 8.4,** for any easy cone with parameters. -/
theorem IsEasyCone.lists_and_random (cone : IsEasyCone a δ W Easy (X F) v) (family : IsPolynomialFamily e X)
    (h : Statements.Standing n d a δ) : ListBarrier a δ W Easy ∧ RandomBarrier e a δ W Easy := by
  obtain ⟨k, Φ, degree, outputs, defeats⟩ := cone.exists_generator family h (.id F)
  choose ξ₀ attains using defeats
  have easy (ξ : Fin k → F) : Φ ξ ∈ W ∧ Easy (Φ ξ) := by
    obtain ⟨f, hf, eq⟩ := outputs ξ
    obtain rfl : f = Φ ξ := AddMonoidAlgebra.ext (Finsupp.ext fun u => (congrArg (·.coeff u) eq :))
    obtain ⟨S, -, rfl⟩ := cone.subspace
    exact ⟨sums_subset cone.subset hf, cone.easy _ hf⟩
  refine ⟨fun list small => ?_,
    k, Φ, easy, degree.coeff, fun N _ => (attains N).le_expectedRank (sub_nonneg.2 h.δ_lt_one.le) degree⟩
  have large (bad : list → Set F) (finite : ∀ N, (bad N).Finite) : ⋃ N, bad N ≠ .univ := fun all => by
    rcases small with few | ⟨_, uncountable⟩
    · have := few.to_subtype
      exact Set.infinite_univ (all ▸ Set.finite_iUnion finite)
    · have : Countable (Set.univ : Set F) := all ▸ Set.countable_iUnion fun N => (finite N).countable
      exact uncountable (Equiv.Set.univ F).surjective.countable
  choose Γ ne _ order using fun N : PolyMatrix F ι a => (N.isPolyMap degree.coeff).exists_minor (ξ₀ N)
  obtain ⟨ξ, generic⟩ := exists_common_nonzero large (Γ ·.1) (ξ₀ ·.1) (ne ·.1)
  refine ⟨Φ ξ, (easy ξ).1, (easy ξ).2, fun N hN g hg => (attains N g hg).trans (Nat.cast_le.2 (not_lt.1 fun lt => ?_))⟩
  exact generic ⟨N, hN⟩ (vanishesToOrder_one_iff.1 ((order N ξ).mono (Nat.sub_pos_of_lt lt)))

end RankBarrier
