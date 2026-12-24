import PlainMinRank.Relations.Definitions
import Shared.Probability.RandomLinear

/-!
# Computing with homogeneous relations

The paper takes care, at every step, that one known coefficient of the secret is 1. Here the secret is only kept nonzero, and a
coefficient 1 is obtained once, at the end (`noisyRelation`). So no systematic bases or random changes of basis are needed.
-/

noncomputable section
namespace PlainMinRank
open Complexity
open scoped Matrix

variable {ι G V W : Type} [Fintype ι] [Fintype G] [AddCommGroup V] [Module F2 V] [AddCommGroup W] [Module F2 W]

/-- Taking the combination with given coefficients, as a linear map on lists. -/
def combination (ψ : ι → F2) : (ι → V) →+ V := .mk' (codeword · ψ) fun A B => codeword_add_left A B ψ

theorem combination_surjective {ψ : ι → F2} (h : ψ ≠ 0) : Function.Surjective (combination (V := V) ψ) := fun x => by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact ⟨Pi.single i x, by simp [combination, codeword, Pi.single_apply, F2.eq_one_of_ne_zero hi]⟩

theorem codeword_pairs (A : ι → V) (B : ι → W) (ψ : ι → F2) :
    codeword (fun i => (A i, B i)) ψ = (codeword A ψ, codeword B ψ) :=
  Prod.ext (map_codeword (.fst V W) _ ψ) (map_codeword (.snd V W) _ ψ)

theorem codeword_vecMul (A : G → V) (M : Matrix ι G F2) (ψ : ι → F2) :
    codeword A (ψ ᵥ* M) = codeword (fun i => codeword A (M i)) ψ := by
  rw [Matrix.vecMul_eq_sum, codeword_sum]
  exact Finset.sum_congr rfl fun _ _ => codeword_smul ..

namespace Tests.HomogeneousRelation
variable [Finite V] [Finite W] {𝒟 : Tests} {ε ε' : ℝ} {K K' : ℕ} {noise noise' : Set V}

theorem mono (h : 𝒟.HomogeneousRelation ε K noise) (hε : ε ≤ ε') (hK : K ≤ K') (sub : ∀ E ∈ noise, E ∈ noise') :
    𝒟.HomogeneousRelation ε' K' noise' :=
  let ⟨ι, _, card, h⟩ := h
  ⟨ι, _, card.trans hK, (h.mono hε).weaken fun _ ⟨ψ, ne, mem⟩ => ⟨ψ, ne, sub _ mem⟩⟩

theorem image {noise' : Set W} (h : 𝒟.HomogeneousRelation ε K noise) (π : V →+ W) (onto : Function.Surjective π)
    (maps : ∀ E ∈ noise, π E ∈ noise') : 𝒟.HomogeneousRelation ε K noise' := by
  obtain ⟨ι, _, card, h⟩ := h
  refine ⟨ι, inferInstance, card, h.image (π.compLeft ι) onto.comp_left fun T ⟨ψ, ne, mem⟩ => ⟨ψ, ne, ?_⟩⟩
  exact Set.mem_of_eq_of_mem (map_codeword π T ψ).symm (maps _ mem)

/-- A relation among lists, whose noise itself satisfies a relation, is a relation among all their elements. -/
theorem flatten (h : 𝒟.HomogeneousRelation ε K {S : G → V | ∃ π, π ≠ 0 ∧ codeword S π ∈ noise}) :
    𝒟.HomogeneousRelation ε (K * Fintype.card G) noise := by
  obtain ⟨ι, _, card, h⟩ := h
  refine ⟨ι × G, inferInstance, by simpa using Nat.mul_le_mul_right _ card,
    h.image (.mk' (fun T x => T x.1 x.2) fun _ _ => rfl) (fun T => ⟨fun i g => T (i, g), rfl⟩) ?_⟩
  rintro T ⟨ψ, ne, π, ne', mem⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  obtain ⟨g, hg⟩ := Function.ne_iff.1 ne'
  refine ⟨fun x => π x.2 * ψ x.1, Function.ne_iff.2 ⟨(i, g), mul_ne_zero hg hi⟩, Set.mem_of_eq_of_mem ?_ mem⟩
  simp only [codeword, Fintype.sum_prod_type, Finset.sum_apply, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

/-- **Sharing the secret.** Any pseudorandom element, even one that is designed with the noise in view, can be made the
combination of a second list with the same secret. -/
theorem extend {noise' : Set (V × W)} (h : 𝒟.HomogeneousRelation ε K noise)
    (next : ∀ E ∈ noise, 𝒟.PseudorandomIn ε' {x | (E, x) ∈ noise'}) : 𝒟.HomogeneousRelation (ε' + ε) K noise' := by
  obtain ⟨ι, _, card, h⟩ := h
  refine ⟨ι, inferInstance, card, (h.combine (ρ' := unif (ι → W)) (fun T T' i => (T i, T' i)) ?_).congr ?_⟩
  · rintro T ⟨ψ, ne, mem⟩
    refine ((next _ mem).lift _ (combination_surjective ne)).weaken fun T' mem' => ⟨ψ, ne, Set.mem_of_eq_of_mem ?_ mem'⟩
    exact codeword_pairs T T' ψ
  · exact (law_prod fun (T : (ι → V) × (ι → W)) i => (T.1 i, T.2 i)).symm.trans
      (law_bijective (Equiv.arrowProdEquivProdArrow ι (fun _ => V) fun _ => W).symm.bijective)

/-- Take `n` independent copies, and add one more uniform element `U` to a random half of all their elements. Then each of the `n`
relations contains `U` with probability one half. -/
theorem noisyRelation (h : 𝒟.HomogeneousRelation ε K noise) (zero : 0 ∈ noise) (n : ℕ) (length : n * K ≤ K') :
    𝒟.NoisyRelation (1 / 2 ^ n + n * ε) K' noise := by
  classical
  obtain ⟨ι, _, card, h⟩ := h
  have mixed := (h.iid (Fin n)).process (δ := 1 / 2 ^ n) (y₀ := 0) ((unif V).prod (unif (Fin n → ι → F2)))
    (T := {Z : (Fin n → ι → V) × V | ∃ E ∈ noise, Z.2 + E ∈ code fun x : Fin n × ι => Z.1 x.1 x.2})
    (fun T c => (T + fun j i => c.2 j i • c.1, c.1)) ⟨0, zero, by simp⟩ fun T inside => by
      choose ψ ne mem using inside
      have miss : ((unif (Fin n → ι → F2)).pr fun c => ∀ j, ψ j ⬝ᵥ c j = 0) = 1 / 2 ^ n := by
        rw [unif_pi, Law.pr_pi_forall (E := fun j c => ψ j ⬝ᵥ c = 0)]
        simp [pr_eq_of_unif (law_dotProduct (ne _))]
      rw [Law.pr_prod, ← miss]
      refine Law.ex_le_const _ fun U => Law.pr_mono _ fun c bad j => by_contra fun hit => bad ⟨_, mem j, ?_⟩
      refine code_le (A := fun i => T j i + c j i • U) (fun i => self_mem_code (fun x : Fin n × ι => T x.1 x.2 + c x.1 x.2 • U)
        (j, i)) ⟨ψ j, ?_⟩
      simp only [codeword, smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul]
      rw [← dotProduct, F2.eq_one_of_ne_zero hit, one_smul, add_comm]
  rw [Fintype.card_fin, ← unif_fun] at mixed
  have shift (c : Fin n → ι → V) (U : V) : ((unif _).map fun T => (T + c, U)) = law fun T => (T, U) :=
    law_comp (law_add_right c) fun T => (T, U)
  replace mixed := mixed.congr (ρ' := unif _) (by simp only [shift]; same_law)
  obtain ⟨e⟩ : Nonempty (Fin n × ι ↪ Fin K') :=
    Function.Embedding.nonempty_of_card_le (by simpa using (Nat.mul_le_mul_left n card).trans length)
  obtain ⟨P, near, inside⟩ := Mimics.lift (W := (Fin K' → V) × V) mixed
    (.mk' (fun Z => (fun j i => Z.1 (e (j, i)), Z.2)) fun _ _ => rfl)
    fun Z => ⟨(Function.extend e (fun x => Z.1 x.1 x.2) 0, Z.2), by simp [e.injective.extend_apply]⟩
  refine ⟨P, near, fun Z hZ => ?_⟩
  obtain ⟨E, hE, mem⟩ := inside Z hZ
  exact ⟨E, hE, code_le (fun x => self_mem_code Z.1 (e x)) mem⟩

end Tests.HomogeneousRelation
end PlainMinRank
