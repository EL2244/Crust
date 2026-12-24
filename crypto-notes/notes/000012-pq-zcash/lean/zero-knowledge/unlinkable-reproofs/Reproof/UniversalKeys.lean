import Reproof.FreezingAndKeyedLeaf
/-! Universal keys exist: Hankel matrices, uniform linear maps. -/
open Finset Classical
noncomputable section
namespace Reproofs
open Law

theorem map_unif_surj {K M : Type} [AddCommGroup K] [AddCommGroup M] [Finite K] [Finite M]
    (φ : K → M) (hadd : ∀ a b, φ (a + b) = φ a + φ b) (hs : Function.Surjective φ) :
    (unif K).map φ = unif M := by
  refine eq_unif_of_inv _ fun c f => ?_
  obtain ⟨k, rfl⟩ := hs c
  simp only [E_map, ← hadd]
  exact E_unif_add' k fun a => f (φ a)

theorem map_map {α β γ : Type} (μ : Law α) (f : α → β) (g : β → γ) :
    (μ.map f).map g = μ.map fun a => g (f a) := ext_E fun _ => by simp

variable {F : Type} [Field F] {a e : ℕ}
theorem hankel_nat (x : Fin e → F) (hx : x ≠ 0) (y : ℕ → F) (n : ℕ) :
    ∃ k : ℕ → F, ∀ i < n, ∑ j : Fin e, k (i + j) * x j = y i := by
  have hne : (univ.filter (fun j => x j ≠ 0)).Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    exact ⟨j, by simpa using hj⟩
  obtain ⟨j0, hj0, hmin⟩ := Finset.exists_max_image _ (fun j : Fin e => (j : ℕ)) hne
  have hx0 : x j0 ≠ 0 := by simpa using hj0
  have hz : ∀ j : Fin e, (j0 : ℕ) < j → x j = 0 := by
    intro j hj
    by_contra hc
    have := hmin j (by simpa using hc)
    omega
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    set c := (y n - ∑ j : Fin e, k (n + j) * x j) / x j0 with hc
    refine ⟨fun t => k t + if t = n + j0 then c else 0, fun i hi => ?_⟩
    simp only [add_mul, Finset.sum_add_distrib]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · rw [hk i h, Finset.sum_eq_zero, add_zero]
      intro j _
      split_ifs with h1
      · rw [hz j (by omega), mul_zero]
      · simp
    · subst h
      rw [Finset.sum_eq_single j0 (f := fun j : Fin e => (if i + j = i + j0 then c else 0) * x j)]
      · simp only [ite_true, hc]
        rw [div_mul_cancel₀ _ hx0]; ring
      · intro j _ hj
        split_ifs with h1
        · exact absurd (Fin.ext (by omega)) hj
        · simp
      · simp

theorem hankel_univ [Finite F] : Universal ((unif (Fin (a + e - 1) → F)).map hankel) := by
  intro s hs
  rw [map_map]
  refine map_unif_surj _ (fun θ θ' => ?_) fun y => ?_
  · funext i; simp [hankel, Matrix.mulVec, dotProduct, add_mul, sum_add_distrib]
  · obtain ⟨k, hk⟩ := hankel_nat s hs (fun i => if h : i < a then y ⟨i, h⟩ else 0) a
    refine ⟨fun t => k t, funext fun i => ?_⟩
    simpa [hankel, Matrix.mulVec, dotProduct] using hk i i.2

theorem exists_universal (F V A : Type) [Field F] [AddCommGroup V] [AddCommGroup A] [Module F V]
    [Module F A] [Finite V] [Finite A] : ∃ τ : Law (V →+ A), Universal τ := by
  have : Finite (V →ₗ[F] A) := Finite.of_injective _ DFunLike.coe_injective
  refine ⟨(unif (V →ₗ[F] A)).map fun T => T.toAddMonoidHom, fun s hs => ?_⟩
  rw [map_map]
  refine map_unif_surj _ (fun _ _ => rfl) fun y => ?_
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one F hs
  exact ⟨φ.smulRight y, by simp [hφ]⟩
end Reproofs
