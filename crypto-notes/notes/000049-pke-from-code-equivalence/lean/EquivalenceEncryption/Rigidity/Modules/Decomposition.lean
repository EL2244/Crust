import EquivalenceEncryption.Rigidity.Modules.Basic
import EquivalenceEncryption.Rigidity.Modules.Polynomials

/-! # Ranks and homomorphisms, read off from a decomposition into cyclic modules -/

noncomputable section
namespace EquivalenceEncryption.Rigidity
open Module Polynomial
open scoped Classical
variable {F U V ι : Type} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V] [Fintype ι]
  {A : V →ₗ[F] V} {B : U →ₗ[F] U} {g : ι → V} {ρ : F[X]}

/-- The combination of the vectors `g i` with the polynomial coefficients `f i`. -/
def combination (A : V →ₗ[F] V) (g : ι → V) : (ι → F[X]) →ₗ[F] V where
  toFun f := ∑ i, aeval A (f i) (g i)
  map_add' f h := by simp [Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.smul_sum]

theorem combination_apply (f : ι → F[X]) : combination A g f = ∑ i, aeval A (f i) (g i) := rfl

theorem aeval_combination (h : F[X]) (f : ι → F[X]) : aeval A h (combination A g f) = combination A g fun i => h * f i := by
  simp only [combination_apply, map_sum, aeval_mul_apply]

theorem combination_single (i : ι) (f : F[X]) : combination A g (Pi.single i f) = aeval A f (g i) := by
  rw [combination_apply, Finset.sum_eq_single i] <;> simp +contextual

theorem map_combination {τ : V →ₗ[F] U} (h : τ ∈ Hom A B) (f : ι → F[X]) :
    τ (combination A g f) = combination B (fun i => τ (g i)) f := by
  simp only [combination_apply, map_sum, map_aeval h]

/-- The direct sum of the spaces `F[X] / (d i)` has dimension `∑ deg (d i)`. -/
theorem finrank_range_of_ker (P : (ι → F[X]) →ₗ[F] V) (d : ι → F[X]) (nonzero : ∀ i, d i ≠ 0)
    (kernel : ∀ f, P f = 0 ↔ ∀ i, d i ∣ f i) : finrank F (LinearMap.range P) = ∑ i, (d i).natDegree := by
  let reduce : (ι → F[X]) →ₗ[F] ∀ i, AdjoinRoot (d i) :=
    LinearMap.pi fun i => (AdjoinRoot.mkₐ (d i)).toLinearMap.comp (LinearMap.proj i)
  have onto : Function.Surjective reduce := fun y => by
    choose f hf using fun i => AdjoinRoot.mk_surjective (y i)
    exact ⟨f, funext hf⟩
  have same : LinearMap.ker P = LinearMap.ker reduce := Submodule.ext fun f =>
    (kernel f).trans ((forall_congr' fun i => AdjoinRoot.mk_eq_zero.symm).trans (funext_iff (f := reduce f) (g := 0)).symm)
  have (i : ι) : Module.Finite F (AdjoinRoot (d i)) := (AdjoinRoot.powerBasis (nonzero i)).finite
  rw [← P.quotKerEquivRange.finrank_eq, (Submodule.quotEquivOfEq _ _ same).finrank_eq,
    (reduce.quotKerEquivOfSurjective onto).finrank_eq, finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ => (AdjoinRoot.powerBasis (nonzero i)).finrank

/-- The module as the direct sum of the cyclic modules `⟨generator i⟩ ≅ F[X] / (prime i ^ exponent i)`. -/
structure Decomposition (A : V →ₗ[F] V) : Type 1 where
  Summand : Type
  [fintype : Fintype Summand]
  prime : Summand → F[X]
  exponent : Summand → ℕ
  generator : Summand → V
  irreducible : ∀ i, MonicIrreducible (prime i)
  spans : Function.Surjective (combination A generator)
  combination_eq_zero_iff : ∀ f, combination A generator f = 0 ↔ ∀ i, prime i ^ exponent i ∣ f i

attribute [instance] Decomposition.fintype

/-- This is the structure theorem for torsion modules over the principal ideal domain `F[X]`. -/
theorem nonempty_decomposition [FiniteDimensional F V] (A : V →ₗ[F] V) : Nonempty (Decomposition A) := by
  obtain ⟨ι, _, π, irreducible, e, ⟨φ⟩⟩ := equiv_directSum_of_isTorsion (AEval.isTorsion_of_finiteDimensional F V A)
  have ψ : (∀ i, F[X] ⧸ F[X] ∙ π i ^ e i) ≃ₗ[F[X]] AEval F V A := (φ.trans (DirectSum.linearEquivFunOnFintype ..)).symm
  let g (i : ι) : V := (AEval.of F V A).symm (ψ (Pi.single i (Submodule.Quotient.mk 1)))
  have value (f : ι → F[X]) : combination A g f = (AEval.of F V A).symm (ψ fun i => Submodule.Quotient.mk (f i)) := by
    rw [← Finset.univ_sum_single fun i => (Submodule.Quotient.mk (f i) : F[X] ⧸ F[X] ∙ π i ^ e i), map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => (AEval.of_symm_smul A (f i) _).symm.trans ?_
    rw [← ψ.map_smul, ← Pi.single_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  refine ⟨ι, fun i => normalize (π i), e, g, fun i => ?_, fun v => ?_, fun f => ?_⟩
  · exact ⟨monic_normalize (irreducible i).ne_zero, (associated_normalize _).irreducible (irreducible i)⟩
  · choose f hf using fun i => Submodule.Quotient.mk_surjective _ (ψ.symm (AEval.of F V A v) i)
    exact ⟨f, by simp only [value, hf, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]⟩
  · rw [value, LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff, _root_.funext_iff]
    exact forall_congr' fun i => (Submodule.Quotient.mk_eq_zero _).trans
      (Ideal.mem_span_singleton.trans (associated_normalize _).pow_pow.dvd_iff_dvd_left)

namespace Decomposition
variable (D : Decomposition A)

theorem order (i : D.Summand) : aeval A (D.prime i ^ D.exponent i) (D.generator i) = 0 := by
  rw [← combination_single, D.combination_eq_zero_iff]
  exact fun j => by by_cases h : j = i <;> simp [h]

/-- A homomorphism may send the generators to any vectors of the right orders. -/
theorem exists_hom (u : D.Summand → U) (order : ∀ i, aeval B (D.prime i ^ D.exponent i) (u i) = 0) :
    ∃ τ ∈ Hom A B, ∀ i, τ (D.generator i) = u i := by
  obtain ⟨s, hs⟩ := (combination A D.generator).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 D.spans)
  have value (f) : (combination B u).comp s (combination A D.generator f) = combination B u f := by
    rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub]
    refine Finset.sum_eq_zero fun i _ => aeval_eq_zero_of_dvd ((D.combination_eq_zero_iff _).1 ?_ i) (order i)
    rw [map_sub, sub_eq_zero]
    exact LinearMap.congr_fun hs _
  refine ⟨(combination B u).comp s, fun v => ?_, fun i => by simpa [combination_single] using value (Pi.single i 1)⟩
  obtain ⟨f, rfl⟩ := D.spans v
  have shifted := value fun i => X * f i
  rwa [← aeval_combination, ← aeval_combination, aeval_X, aeval_X, ← value f] at shifted

theorem rank_eq (hρ : MonicIrreducible ρ) (a : ℕ) : finrank F (LinearMap.range (aeval A (ρ ^ a))) =
    ∑ i, (D.exponent i - if D.prime i = ρ then a else 0) * (D.prime i).natDegree := by
  have rank := finrank_range_of_ker ((aeval A (ρ ^ a)).comp (combination A D.generator))
    (fun i => D.prime i ^ (D.exponent i - if D.prime i = ρ then a else 0)) (fun i => (D.irreducible i).pow_ne_zero _) fun f => by
      rw [LinearMap.comp_apply, aeval_combination, D.combination_eq_zero_iff]
      refine forall_congr' fun i => ?_
      split_ifs with same
      · rw [same, hρ.pow_dvd_pow_mul]
      · exact ⟨((D.irreducible i).isCoprime hρ same).pow.dvd_of_dvd_mul_left, fun dvd => dvd.mul_left _⟩
  rw [LinearMap.range_comp, LinearMap.range_eq_top.2 D.spans, Submodule.map_top] at rank
  simpa only [natDegree_pow] using rank

theorem finrank_eq : finrank F V = ∑ i, D.exponent i * (D.prime i).natDegree := by
  have rank := D.rank_eq (monicIrreducible_linear 0) 0
  rw [pow_zero, map_one, Module.End.one_eq_id, LinearMap.range_id, finrank_top] at rank
  simpa using rank

theorem nullity_eq [FiniteDimensional F V] (hρ : MonicIrreducible ρ) (a : ℕ) :
    nullity A (ρ ^ a) = (∑ i, if D.prime i = ρ then min a (D.exponent i) else 0) * ρ.natDegree := by
  have sum := rank_add_nullity A (ρ ^ a)
  rw [D.rank_eq hρ, D.finrank_eq] at sum
  refine Nat.add_left_cancel (sum.trans ?_)
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with same
  · rw [same, ← add_mul]
    congr 1
    omega
  · simp

theorem homDim_eq [FiniteDimensional F U] (B : U →ₗ[F] U) : homDim A B = ∑ i, nullity B (D.prime i ^ D.exponent i) := by
  let images : Hom A B →ₗ[F] ∀ i, LinearMap.ker (aeval B (D.prime i ^ D.exponent i)) :=
    { toFun τ i := ⟨τ.1 (D.generator i), by rw [LinearMap.mem_ker, ← map_aeval τ.2, D.order, map_zero]⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have injective : Function.Injective images := fun σ τ same => Subtype.ext <| LinearMap.ext <| D.spans.forall.2 fun f => by
    rw [map_combination σ.2, map_combination τ.2]
    exact congrArg (fun u => combination B (fun i => (u i).1) f) same
  have surjective : Function.Surjective images := fun u => by
    obtain ⟨τ, hτ, value⟩ := D.exists_hom (B := B) (fun i => u i) fun i => (u i).2
    exact ⟨⟨τ, hτ⟩, funext fun i => Subtype.ext (value i)⟩
  exact (LinearEquiv.ofBijective images ⟨injective, surjective⟩).finrank_eq.trans (finrank_pi_fintype F)

end Decomposition
end EquivalenceEncryption.Rigidity
