import RandomizedEncodings.Junk.Computes
import RandomizedEncodings.Calls.Kinds
import RandomizedEncodings.Calls.Coefficients

/-! # Many terms in the space of one

The encoder adds up the tables for all the terms, and covers the junk with a random vector of the junk space. The
decoder reads the results modulo that space. -/

noncomputable section

namespace RandomizedEncodings.Junk

open Complexity Finset Matrix Module

/-- If some terms are computed with a fraction `δ` of junk, then secret sums of these terms have a linear encoding
by the lookups, at the rate `1 / (1 - δ)`, however many terms there are. -/
theorem ComputesWithJunk.encoding {Y ι A : Type} [Fintype ι] {address : ι → Y → A} {δ : ℝ}
    {terms : Finset (Y → F2)} {C : Call Y} {k n : ℕ} (h : ComputesWithJunk address δ terms)
    (hC : C ⊆ Submodule.span F2 (terms : Set (Y → F2))) (hterms : #terms ≤ 2 ^ k) (hι : Fintype.card ι ≤ 2 ^ n) :
    ∃ m : ℕ, (1 - δ) * Fintype.card ι ≤ m ∧
      ∃ (ρ : Type) (_ : Finite ρ) (E : Encoder Y (Fin m) ρ ι) (dec : (ι → F2) →ₗ[F2] Fin m → F2),
        IsEncoding (calls fun _ => C) (calls fun j => lookup (address j)) E (fun _ => dec) ∧
        IsLinearMap F2 (Function.uncurry E) ∧ EncoderDepth E (2 * k + n + 1) := by
  obtain ⟨m, Φ, Ψ, hΦ, hm, h⟩ := h
  let φ : terms → Y → F2 := Subtype.val
  choose H hlocal hH using fun μ => h (φ μ) μ.2
  have dim := Φ.rank_add_finrank_ker
  rw [rank_eq_card_height_iff_exists_right_inverse.2 ⟨_, hΦ⟩, Fintype.card_fin] at dim
  obtain ⟨c, hc, junk, junk_injective, junk_killed⟩ : ∃ c, m + c = Fintype.card ι ∧
      ∃ junk : (Fin c → F2) →ₗ[F2] ι → F2, Function.Injective junk ∧ ∀ r, Φ *ᵥ junk r = 0 :=
    let e := (finBasis F2 (LinearMap.ker Φ.mulVecLin)).equivFun.symm
    ⟨_, dim, (LinearMap.ker Φ.mulVecLin).subtype ∘ₗ e.toLinearMap, Subtype.val_injective.comp e.injective,
      fun r => LinearMap.mem_ker.1 (e r).2⟩
  obtain ⟨coeff, coeff_depth, hcoeff⟩ :=
    exists_coefficients (Fintype.linearCombination F2 φ) (k := k) (by simpa using hterms)
  have expand {f : Y → F2} (hf : f ∈ C) (y : Y) : ∑ μ, φ μ y * coeff f μ = f y := by
    obtain ⟨w, rfl⟩ := Submodule.mem_span_finset'.1 (hC hf)
    rw [← Fintype.linearCombination_apply, ← congrFun (hcoeff w) y, Fintype.linearCombination_apply F2 φ (coeff _)]
    simp only [φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  let column (μ : terms) : (Y → Fin m → F2) →ₗ[F2] Fin m → F2 :=
    LinearMap.pi fun i => LinearMap.proj μ ∘ₗ coeff ∘ₗ LinearMap.pi fun y => LinearMap.proj i ∘ₗ LinearMap.proj y
  refine ⟨m, hm, Fin c, inferInstance, fun a r y => ∑ μ, H μ y *ᵥ column μ a + junk r, Φ.mulVecLin,
    ⟨by simpa using hc, fun a _ r j y y' e => ?_, fun a ha r y => ?_,
      fun _ _ _ _ _ e => junk_injective (add_left_cancel e)⟩,
    ⟨fun p p' => funext fun y => ?_, fun s p => funext fun y => ?_⟩, fun y j => ?_⟩
  · simp only [Pi.add_apply, Finset.sum_apply, (hlocal _).mulVec _ e]
  · change Φ *ᵥ _ = _
    funext i
    simp only [mulVec_add, junk_killed, add_zero, mulVec_sum, mulVec_mulVec, hH, smul_mulVec, one_mulVec,
      Finset.sum_apply]
    exact expand (ha i) y
  · simp only [Function.uncurry, Prod.fst_add, Prod.snd_add, map_add, mulVec_add, sum_add_distrib, Pi.add_apply]
    abel
  · simp only [Function.uncurry, Prod.smul_fst, Prod.smul_snd, map_smul, mulVec_smul, Pi.smul_apply, smul_add, smul_sum]
  · have tables := HasDepth.sum_univ ((Fintype.card_coe terms).trans_le hterms) fun μ =>
      HasDepth.sum_univ (k := n) (by simp; omega) fun i : Fin m =>
        (coeff_depth.apply (e := 0) (fun y => HasDepth.argument (ρ := Fin c) y i) μ).const_mul (H μ y j i)
    have cover := (HasMapDepth.of_linear (k := n) junk (by simp; omega)).apply (e := 0)
      (HasDepth.coin (Y := Y) (ι := Fin m)) j
    refine ((tables.add (cover.mono (by omega))).congr fun p => ?_).mono (by omega)
    simp only [Pi.add_apply, Finset.sum_apply]
    rfl

end RandomizedEncodings.Junk
