import ProofStages
/-! Lemma 2: every linear map over the fixed field splits into an even and an odd twisted form. -/
open Finset Polynomial
namespace AesProofSig

section
variable {F S L : Type} [Field F] [Fintype F] [Field S] [Fintype S] [Field L] [Fintype L] [Algebra F S] [Algebra S L]
  [Algebra F L] [IsScalarTower F S L] (ψ : L ≃+* L) (hψ : ∀ x, ψ x = x ^ Fintype.card F)
include hψ
lemma psi_pow (j : ℕ) (x : L) : (ψ ^ j) x = x ^ Fintype.card F ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', RingAut.mul_apply, ih, hψ, pow_succ, pow_mul]
lemma tw_unique (c : ℕ → L) (h : ∀ y : S, ∑ j ∈ range (Module.finrank F S), c j * (ψ ^ j) (algebraMap S L y) = 0)
    (i) (hi : i < Module.finrank F S) : c i = 0 := by
  classical
  have q : 1 < Fintype.card F := Fintype.one_lt_card
  have z : (∑ j ∈ range (Module.finrank F S), monomial (Fintype.card F ^ j) (c j) : L[X]) = 0 := by
    by_contra ne
    have := few_roots _ ne (Fintype.card F ^ (Module.finrank F S - 1)) (natDegree_sum_le_of_forall_le _ _ fun j hj =>
      (natDegree_monomial_le _).trans (Nat.pow_le_pow_right (by omega) (by have := mem_range.1 hj; omega)))
      (univ.image (algebraMap S L)) fun r hr => by
        obtain ⟨y, _, rfl⟩ := mem_image.1 hr
        simpa only [eval_finsetSum, eval_monomial, psi_pow ψ hψ] using h y
    rw [card_image_of_injective _ (algebraMap S L).injective, card_univ, Module.card_eq_pow_finrank (K := F) (V := S)] at this
    exact absurd this (not_le.2 (Nat.pow_lt_pow_right q (by omega)))
  have := congrArg (coeff · (Fintype.card F ^ i)) z
  simp only [finsetSum_coeff, coeff_monomial, coeff_zero] at this
  rwa [sum_eq_single i (fun j _ e => if_neg fun r => e (Nat.pow_right_injective q r))
    (fun r => (r (mem_range.2 hi)).elim), if_pos rfl] at this
lemma tw_exists (f : S →ₗ[F] L) : ∃ c : ℕ → L, ∀ y, f y = ∑ j ∈ range (Module.finrank F S), c j * (ψ ^ j) (algebraMap S L y) := by
  let b : Fin (Module.finrank F S) → (S →ₗ[F] L) := fun j =>
    { toFun := fun y => (ψ ^ j.1) (algebraMap S L y)
      map_add' := fun x y => by simp only [map_add]
      map_smul' := fun a y => by
        rw [Algebra.smul_def, map_mul, map_mul, ← IsScalarTower.algebraMap_apply, psi_pow ψ hψ j (algebraMap F L a),
          ← map_pow, FiniteField.pow_card_pow, RingHom.id_apply, Algebra.smul_def] }
  have li : LinearIndependent L b := Fintype.linearIndependent_iff.2 fun g hg i => by
    have := tw_unique ψ hψ (S := S) (fun j => if h : j < Module.finrank F S then g ⟨j, h⟩ else 0) (fun y => by
      have := LinearMap.congr_fun hg y
      rw [Finset.sum_range]; simpa [b] using this) i i.2
    simpa using this
  have sp := li.span_eq_top_of_card_eq_finrank' (by rw [Module.finrank_linearMap]; simp)
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 (sp ▸ Submodule.mem_top : f ∈ Submodule.span L (Set.range b))
  refine ⟨fun j => if h : j < Module.finrank F S then g ⟨j, h⟩ else 0, fun y => ?_⟩
  rw [← hg, Finset.sum_range]; simp [b]
/-- F the field fixed by psi, [S : F] = 2^(n+1). Every F-linear f on S^U is Ev + psi(Od), with Ev, Od
twisted forms in psi^2, and Od is free of every symbol in which f is S-linear. -/
theorem linearMapTwistedSplit {U : Type} [Fintype U] [DecidableEq U] (n : ℕ) (hn : Module.finrank F S = 2 ^ (n + 1)) (f : (U → S) →ₗ[F] L) :
    ∃ c : U → ℕ → L, (∀ t, f t = lin (fun u => algebraMap S L (t u)) ψ (n + 1) c) ∧
      (∀ t, f t = lin (fun u => algebraMap S L (t u)) (ψ ^ 2) n (evn c) +
        ψ (lin (fun u => algebraMap S L (t u)) (ψ ^ 2) n (odd ψ c))) ∧
      ∀ u a, (∀ y, f (Pi.single u y) = a * algebraMap S L y) → ∀ i < 2 ^ n, odd ψ c u i = 0 := by
  choose c hc using fun u => tw_exists ψ hψ (f.comp (LinearMap.single F (fun _ : U => S) u))
  have h : ∀ t, f t = lin (fun u => algebraMap S L (t u)) ψ (n + 1) c := fun t => by
    conv_lhs => rw [← Finset.univ_sum_single t, map_sum]
    exact sum_congr rfl fun u _ => hn ▸ hc u (t u)
  refine ⟨c, h, fun t => (h t).trans (lin_split _ _ _ _), fun u a ha i hi => ?_⟩
  have := tw_unique ψ hψ (S := S) (fun j => c u j - if j = 0 then a else 0) (fun y => by
    have p : 0 < Module.finrank F S := by rw [hn]; positivity
    simp only [sub_mul, sum_sub_distrib, ← hc, ite_mul, zero_mul, sum_ite_eq', mem_range, p, if_true, pow_zero,
      RingAut.one_apply]
    exact sub_eq_zero.2 (ha y)) (2 * i + 1) (by rw [hn, pow_succ]; omega)
  simp only [odd]; rw [show c u (2 * i + 1) = 0 by simpa using this, map_zero]
end
end AesProofSig
#print axioms AesProofSig.linearMapTwistedSplit
