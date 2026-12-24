import DegreeFalls.Transfer.CutOut
import Shared.Algebra.Counting.RandomMatrix
import Shared.Algebra.MvPolynomial.SchwartzZippel
import Shared.LinearAlgebra.RankNormalForm
import Shared.Probability.Basic

/-!
# The large field inside a random binary list (Lemma 5.2)

A random list of `M` independent vectors in `𝔽₂^ν` can be drawn from the kernel of a random vector `h`, whose entries
range over `2 ^ (ν - M)` elements of a large field. We use `s` conjugates of `h` fewer than are needed to cut out the
list. That lowers the degree of our condition on `h` by the factor `2ˢ`, so the Schwartz–Zippel lemma applies.
-/

namespace DegreeFalls
noncomputable section
open Finset Module Submodule

attribute [local instance] DFunLike.finite

/-- A probability can be computed by first applying a random symmetry. -/
private theorem pr_eq_ex_pr {Ω Γ : Type} [Finite Ω] [Nonempty Ω] [Finite Γ] [Nonempty Γ] (act : Γ → Ω ≃ Ω)
    (A : Ω → Prop) : (unif Ω).pr A = (unif Ω).ex fun ω => (unif Γ).pr fun γ => A (act γ ω) :=
  calc (unif Ω).pr A = (unif Γ).ex fun γ => (unif Ω).pr fun ω => A (act γ ω) := by simp [pr_unif_equiv]
    _ = _ := Law.ex_comm _ _ _

/-- By symmetry, a random independent list is bad at most as often as the kernel of a random linear map contains a bad
independent list. -/
private theorem pr_le_pr_kernel {E S : Type} [AddCommGroup E] [Module 𝔽₂ E] [Finite E] [AddCommGroup S] [Module 𝔽₂ S]
    [Finite S] {M : ℕ} (room : M + finrank 𝔽₂ S ≤ finrank 𝔽₂ E) (Bad : (Fin M → E) → Prop)
    (independent : ∀ f, Bad f → LinearIndependent 𝔽₂ f) :
    (unif (Fin M → E)).pr Bad ≤ (unif (E →ₗ[𝔽₂] S)).pr fun h => ∃ f, Bad f ∧ ∀ i, h (f i) = 0 := by
  rw [pr_eq_ex_pr (fun γ : E ≃ₗ[𝔽₂] E => MulAction.toPerm γ) Bad,
    pr_eq_ex_pr fun γ : E ≃ₗ[𝔽₂] E => (γ.arrowCongr (.refl 𝔽₂ S)).toEquiv]
  refine Law.ex_le_const _ fun f => Law.const_le_ex _ fun h => ?_
  by_cases hf : LinearIndependent 𝔽₂ f
  · have : M ≤ finrank 𝔽₂ (LinearMap.ker h) := by
      have := h.finrank_range_add_finrank_ker
      have := (LinearMap.range h).finrank_le
      omega
    obtain ⟨f', hf'⟩ := exists_linearIndependent_of_le_finrank this
    obtain ⟨γ₀, hγ₀⟩ := hf.exists_linearEquiv_apply_eq (hf'.map' _ (LinearMap.ker h).ker_subtype)
    rw [← pr_unif_equiv (Equiv.mulRight γ₀)]
    exact Law.pr_mono _ fun γ bad => ⟨_, bad, fun i => by simp [hγ₀]⟩
  · exact Law.pr_mono _ fun γ bad => (hf (.of_comp γ.toLinearMap (independent _ bad))).elim

variable {K ν ι ι' : Type} [Field K] [Algebra 𝔽₂ K]

/-- The binary list `f` is linearly independent, and lies in the span of the list `g` over the large field. -/
def LiesIn (f : ι → ν → 𝔽₂) (g : ι' → ν → K) : Prop :=
  LinearIndependent 𝔽₂ f ∧ ∀ i, ofBinary K (f i) ∈ span K (Set.range g)

variable [Fintype ν]

/-- The Schwartz–Zippel lemma, for the vector of a random linear map into a finite subspace of the field. -/
private theorem pr_vanishes_le [DecidableEq ν] (S : Submodule 𝔽₂ K) [Fintype S] {Q : (ν → K) → K} {d : ℕ}
    (deg : HasDegreeLE Q d) (nonzero : Q ≠ 0) :
    (unif ((ν → 𝔽₂) →ₗ[𝔽₂] S)).pr (fun h => Q (fun j => h (Pi.single j 1)) = 0) ≤ d / Fintype.card S := by
  classical
  obtain ⟨q, deg, hq⟩ := deg
  refine (pr_unif_equiv (LinearEquiv.piRing 𝔽₂ S ν 𝔽₂).toEquiv fun x => Q (fun j => x j) = 0).trans_le ?_
  have zeros := MvPolynomial.schwartz_zippel_totalDegree_real (p := q)
    (fun zero => nonzero (funext fun x => by simp [hq, zero])) (univ.image (Subtype.val : S → K))
  rw [card_image_of_injective _ Subtype.val_injective, card_univ] at zeros
  refine le_trans ?_ (zeros.trans (by gcongr))
  rw [pr_unif, Fintype.card_fun, Nat.cast_pow]
  gcongr ?_ / _
  refine Nat.cast_le.2 (card_le_card_of_injOn (fun x j => x j) (fun x hx => ?_)
    fun x _ y _ e => funext fun j => Subtype.ext (congrFun e j))
  simpa [hq] using hx

/-- **Lemma 5.2.** Let a polynomial `P` of degree `d` be nonzero at an example of `M + s` vectors. Except with
probability `(d + 2) / 2ˢ`, a list of `M` uniform binary vectors is independent and lies in the span of a list at which
`P` is nonzero. The paper's two cases for the example are `isCutOut_ofBinary` and `isCutOut_frobeniusSequence`. -/
theorem IsCutOut.pr_not_liesIn_le [Infinite K] [CharP K 2] {M s c d : ℕ} {g₀ : ι → ν → K} (cut : IsCutOut c g₀)
    (card : M + s + c = Fintype.card ν) {P : (ι → ν → K) → K} (deg : HasDegreeLEIn Function.uncurry P d)
    (nonzero : P g₀ ≠ 0) :
    (unif (Fin M → ν → 𝔽₂)).pr (fun f => ¬ ∃ g, P g ≠ 0 ∧ LiesIn f g) ≤ (d + 2) / 2 ^ s := by
  classical
  obtain ⟨Q, degQ, nonzeroQ, hQ⟩ := cut.exists_polynomial deg nonzero
  obtain ⟨β, hβ⟩ := exists_independent K (s + c)
  let S := span 𝔽₂ (Set.range β)
  have dim : finrank 𝔽₂ S = s + c := by rw [finrank_span_eq_card hβ, Fintype.card_fin]
  have : Fintype S := fintypeOfFintype (Basis.span hβ)
  have dependent : (unif (Fin M → ν → 𝔽₂)).pr (fun f => ¬ LinearIndependent 𝔽₂ f) ≤ 1 / 2 ^ s := by
    refine pr_not_linearIndependent_le.trans ?_
    simp only [ZMod.card, Fintype.card_fin, finrank_fintype_fun_eq_card, ← card, Nat.cast_ofNat]
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)
  have independent := calc
    (unif (Fin M → ν → 𝔽₂)).pr (fun f => LinearIndependent 𝔽₂ f ∧ ¬ ∃ g, P g ≠ 0 ∧ LiesIn f g)
      ≤ _ := pr_le_pr_kernel (S := S) (by rw [dim, finrank_fintype_fun_eq_card]; omega) _ fun _ bad => bad.1
    _ ≤ (unif ((ν → 𝔽₂) →ₗ[𝔽₂] S)).pr fun h => Q (fun j => h (Pi.single j 1)) = 0 := by
      refine Law.pr_mono _ fun h ⟨f, ⟨hf, bad⟩, kernel⟩ => by_contra fun ne => bad ?_
      obtain ⟨g, hg, le⟩ := hQ _ ne
      exact ⟨g, hg, hf, fun i => le (ofBinary_mem_cutOut (S.subtype ∘ₗ h) (by simp [kernel]) c)⟩
    _ ≤ ((d + 1) * 2 ^ c : ℕ) / Fintype.card S := pr_vanishes_le S degQ nonzeroQ
    _ = (d + 1) / 2 ^ s := by
      rw [card_eq_pow_finrank (K := 𝔽₂), dim, ZMod.card, pow_add]
      push_cast
      field_simp
  refine ((Law.pr_le_add _ fun f bad => ?_).trans (add_le_add dependent independent)).trans_eq (by ring)
  tauto

end
end DegreeFalls
