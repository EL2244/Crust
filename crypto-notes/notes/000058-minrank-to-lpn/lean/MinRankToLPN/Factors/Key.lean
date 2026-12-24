import MinRankToLPN.Factors.Rules

/-!
# Pseudorandom forms with many common zeros (Lemma 9.2)

The columns of an instance of support learning are the bilinear system of Kipnis and Shamir. These bilinear forms vanish at `(x, y)`
if `x` is orthogonal to the left factor `U` of the noise and `y` is in the span of the secrets. So from few forms that vanish at `x` we
get many that vanish at `(x, y)`, and we need not know `x`.
-/

noncomputable section
namespace MinRankToLPN.Factors
open Complexity PlainMinRank Module
open Fintype (card)

variable (X Y Q : Type) [Fintype X] [Fintype Y] [Fintype Q]

/-- A *key* is a random affine map that takes `r` uniform linear forms to pseudorandom bilinear forms. For all linear forms, the bilinear
ones vanish on the product of their zeros and a subspace of dimension `v`. -/
def HasKey (r v : ℕ) (𝒟 : Tests) (ε : ℝ) : Prop :=
  ∃ (Ω : Type) (μ : Law Ω) (W : Ω → (X → Fin r → F2) → X → Q → Y → F2),
    (∀ ω, Affine (W ω)) ∧ 𝒟.Near ε (μ.bind fun ω => law (W ω)) (unif _) ∧
    ∀ ω, ∃ V : Submodule F2 (Y → F2), v ≤ finrank F2 V ∧
      ∀ U x, codeword U x = 0 → ∀ y ∈ V, ∀ q, codeword (W ω U) x q ⬝ᵥ y = 0

variable {X Y Q} in
theorem HasKey.mono {r v : ℕ} {𝒟 : Tests} {ε ε' : ℝ} (h : HasKey X Y Q r v 𝒟 ε) (le : ε ≤ ε') : HasKey X Y Q r v 𝒟 ε' :=
  let ⟨Ω, μ, W, isAffine, near, vanish⟩ := h
  ⟨Ω, μ, W, isAffine, near.mono le, vanish⟩

/-- **Lemma 9.2,** for binary vectors. -/
theorem hasKey {K r v : ℕ} {𝒟 : Tests} {ε : ℝ} (size : card Y = K + v)
    (hard : 𝒟.Near ε (supportLearning (card X) (card Q) K r v) (unif _)) : HasKey X Y Q r v 𝒟 ε := by
  let eX := Fintype.equivFin X
  let eQ := Fintype.equivFin Q
  let eY : Y ≃ Fin K ⊕ Fin v := Fintype.equivOfCardEq (by simpa using size)
  let M := Mat (card X) (card Q)
  let columns (Z : (Fin K → M) × (Fin v → M)) (i : X) (q : Q) (j : Y) : F2 := Sum.elim Z.1 Z.2 (eY j) (eX i) (eQ q)
  have add Z Z' : columns (Z + Z') = columns Z + columns Z' := by
    funext i q j
    simp only [columns, Pi.add_apply]
    cases eY j <;> rfl
  have onto : Function.Surjective columns := fun W =>
    ⟨(fun k a b => W (eX.symm a) (eQ.symm b) (eY.symm (.inl k)), fun k a b => W (eX.symm a) (eQ.symm b) (eY.symm (.inr k))), by
      funext i q j
      obtain ⟨k, rfl⟩ := eY.symm.surjective j
      simp only [columns, Equiv.apply_symm_apply]
      cases k <;> exact congrArg₂ (W · · _) (eX.symm_apply_apply i) (eQ.symm_apply_apply q)⟩
  let left : (X → Fin r → F2) ≃ Mat (card X) r := (eX.arrowCongr (.refl _)).trans Matrix.of
  refine ⟨(Fin K → M) × (Fin v → Fin K → F2) × (Fin v → Mat r (card Q)), (unif _).prod ((unif _).prod (unif _)),
    fun ω U => columns (ω.1, fun t => codeword ω.1 (ω.2.1 t) + left U * ω.2.2 t), fun ω => ?_,
    (near_unif_map hard columns add onto).congr ?_ rfl, ?_⟩
  · exact AffineIn.additive (.pair (.const _) (.pi fun t => .add (.const _)
      (((AffineIn.refl _).additive left fun _ _ => rfl).additive (· * ω.2.2 t) fun _ _ => Matrix.add_mul ..))) columns add
  · exact (unif (Fin K → M)).bind_congr fun A => (unif (Fin v → Fin K → F2)).bind_congr fun s =>
      (Law.bind_comm (unif (Mat (card X) r)) (unif (Fin v → Mat r (card Q))) _).trans (Law.bind_congr _ fun R =>
        (law_equiv left fun L => columns (A, fun t => codeword A (s t) + L * R t)).symm)
  rintro ⟨A, s, R⟩
  let secret : (Fin v → F2) →ₗ[F2] (Y → F2) := F2.linearMap (.mk' (fun z j => Sum.elim (codeword s z) z (eY j)) fun z z' => by
    funext j
    simp only [Pi.add_apply, codeword_add]
    cases eY j <;> rfl)
  have injective : Function.Injective secret := fun z z' h => funext fun t => by
    simpa [secret, F2.linearMap_apply] using congrFun h (eY.symm (.inr t))
  refine ⟨LinearMap.range secret, by simp [LinearMap.finrank_range_of_inj injective], ?_⟩
  rintro U x hx _ ⟨z, rfl⟩ q
  -- The secret cancels the codewords and leaves the noise.
  have noise : codeword (Sum.elim A fun t => codeword A (s t) + left U * R t) (Sum.elim (codeword s z) z) =
      left U * codeword R z := by
    rw [codeword_sumElim, codeword_fun_add]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← codeword_codeword, add_add_cancel_left]
    exact (map_codeword (.mk' (left U * ·) (Matrix.mul_add _)) R z).symm
  have entry i : columns (A, fun t => codeword A (s t) + left U * R t) i q ⬝ᵥ secret z =
      U i ⬝ᵥ fun k => codeword R z k (eQ q) := by
    refine Eq.trans ?_ ((congrFun (congrFun noise (eX i)) (eQ q)).trans (congrArg (U · ⬝ᵥ _) (eX.symm_apply_apply i)))
    rw [codeword, Matrix.sum_apply, ← eY.sum_comp]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine (map_codeword (.mk' (fun W : Q → Y → F2 => W q ⬝ᵥ secret z) fun _ _ => add_dotProduct ..) _ x).trans ?_
  refine (congrArg (codeword · x) (funext entry)).trans ?_
  refine (map_codeword (.mk' (· ⬝ᵥ fun k => codeword R z k (eQ q)) fun _ _ => add_dotProduct ..) U x).symm.trans ?_
  rw [hx, map_zero]

end MinRankToLPN.Factors
