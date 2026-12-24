import MaskedHiding.SubfieldTest
open Finset Classical Module
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Finite k] [Finite K]

theorem M_ne [Algebra (ZMod 2) K] (hK : Nat.card K = 2 ^ 128) (η : K) : η ^ 3 + η + 1 ≠ 0 := fun h => by
  have := char2 (K := K)
  have := Fintype.ofFinite K
  have two : (2 : K) = 0 := CharTwo.two_eq_zero
  have h8 : η ^ 8 = η := by
    linear_combination (η ^ 5 + η ^ 3 + η ^ 2 + η) * h - (η ^ 6 + η ^ 5 + η ^ 4 + η ^ 3 + η ^ 2 + η) * two
  have a := pow_pow_fix h8 42
  have b := FiniteField.pow_card η
  rw [← Nat.card_eq_fintype_card, hK, show 2 ^ 128 = 8 ^ 42 * 4 by norm_num, pow_mul, a] at b
  have c : η ^ 2 = 0 := by linear_combination η * h - b - η * two
  rw [pow_eq_zero_iff two_ne_zero] at c
  simp [c] at h

theorem onto_iff {ι : Type} [Fintype ι] {t s : ℕ} (val : Fin t → ι → k) (w : Fin s → ι → K) :
    (∀ (a : Fin t → k) (b : Fin s → K), ∃ h : ι → k,
      (∀ i, ∑ c, h c * val i c = a i) ∧ ∀ j, ∑ c, h c • w j c = b j) ↔
    LinearIndependent K (Sum.elim (fun i c => algebraMap k K (val i c))
      fun (p : Fin s × (K ≃ₐ[k] K)) c => p.2 (w p.1 c)) := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro H g hg
    have key : ∀ (a : Fin t → k) (b : Fin s → K), ∑ i, g (.inl i) * algebraMap k K (a i)
        + ∑ j, ∑ σ : K ≃ₐ[k] K, g (.inr (j, σ)) * σ (b j) = 0 := fun a b => by
      obtain ⟨h, h1, h2⟩ := H a b
      have := congrArg (Fintype.linearCombination K fun c => algebraMap k K (h c)) hg
      simp only [map_sum, map_smul, map_zero, Fintype.sum_sum_type, Fintype.sum_prod_type, map_add,
        Sum.elim_inl, Sum.elim_inr, Fintype.linearCombination_apply, smul_eq_mul] at this
      rw [← this]
      simp only [← h1, ← h2, map_sum, map_mul, Algebra.smul_def, AlgEquiv.commutes, mul_comm]
    rintro (i | ⟨j, σ⟩)
    · have := key (Pi.single i 1) 0
      simpa [Pi.single_apply, apply_ite] using this
    · have li := (linearIndependent_algHom_toLinearMap k K K).comp (fun σ : K ≃ₐ[k] K => (σ : K →ₐ[k] K))
        AlgEquiv.coe_algHom_injective
      refine Fintype.linearIndependent_iff.mp li (fun σ => g (.inr (j, σ))) (LinearMap.ext fun x => ?_) σ
      have := key 0 (Pi.single j x)
      rw [sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)] at this
      simpa [LinearMap.sum_apply] using this
  · intro H
    let Φ : (ι → k) →ₗ[k] (Fin t → k) × (Fin s → K) :=
      (LinearMap.pi fun i => Fintype.linearCombination k (val i)).prod
        (LinearMap.pi fun j => Fintype.linearCombination k (w j))
    have top : LinearMap.range Φ = ⊤ := by
      by_contra hc
      obtain ⟨φ, φ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hc)
      choose μ hμ using fun j => dual_trace (φ ∘ₗ LinearMap.inr k _ _ ∘ₗ LinearMap.single k (fun _ => K) j)
      have e : ∀ a b, φ (a, b) = ∑ i, φ (Pi.single i 1, 0) * a i + ∑ j, Algebra.trace k K (b j * μ j) :=
        fun a b => by
          have : (a, b) = ∑ i, a i • ((Pi.single i 1, 0) : (Fin t → k) × (Fin s → K))
              + ∑ j, (0, Pi.single j (b j)) := by
            ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
          rw [this, map_add, map_sum, map_sum]
          simp only [← hμ]; simp only [map_smul, smul_eq_mul, mul_comm]; rfl
      have z := H (Sum.elim (fun i => algebraMap k K (φ (Pi.single i 1, 0))) fun p => p.2 (μ p.1))
        (funext fun c => by
          have : φ (fun i => val i c, fun j => w j c) = 0 := hφ ⟨Pi.single c 1, by
            ext i <;> simp [Φ]⟩
          have := congrArg (algebraMap k K) this
          rw [e] at this
          simpa [Fintype.sum_prod_type, trace_eq_sum_automorphisms, mul_comm] using this)
      refine φ0 (LinearMap.ext fun ⟨a, b⟩ => ?_)
      have z1 : ∀ i, φ (Pi.single i 1, 0) = 0 := fun i => by simpa using z (.inl i)
      have z2 : ∀ j, μ j = 0 := fun j => by simpa using z (.inr (j, 1))
      rw [e]; simp [z1, z2]
    intro a b
    obtain ⟨h, hh⟩ := LinearMap.range_eq_top.mp top (a, b)
    exact ⟨h, congrFun (congrArg Prod.fst hh), congrFun (congrArg Prod.snd hh)⟩
end MaskedHiding
