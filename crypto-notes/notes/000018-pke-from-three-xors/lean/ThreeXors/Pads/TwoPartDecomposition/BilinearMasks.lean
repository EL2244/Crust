import ThreeXors.Pads.TwoPartDecomposition.PolynomialsInFunctions

/-! # Exposing bilinear maps

Definition 17.6(a). The referee knows `u` and the masked string `w + B t u`, but neither `t` nor `w`. The map `B` is
exposing (`IsMask`) if the referee can still compute a linear form in `t` times a long monomial in `u`, up to terms of
lower degree in `u`. Throughout this folder, `t` and `u` are the paper's x and y. -/

open scoped Classical

noncomputable section

namespace Pke.NormalForm

variable {I J L : Type}

/-- `B` is γ-exposing (Definition 17.6(a)). A linear form in `t` times a monomial in `u` of degree at least `γ` is a
function of `(u, w + B t u)`, up to terms of lower degree in `u`. -/
def IsMask [Finite J] (γ : ℕ) (B : (I → F2) →ₗ[F2] (J → F2) →ₗ[F2] (L → F2)) : Prop :=
  ∀ (ℓ : (I → F2) →ₗ[F2] F2) (S : Finset J), γ ≤ S.card → ∃ V : (J → F2) → (L → F2) → F2,
    ∀ t w, DegLE (fun u => V u (w + B t u) + ℓ t * monom S u) (S.card - 1)

theorem IsMask.mono [Finite J] {B : (I → F2) →ₗ[F2] (J → F2) →ₗ[F2] (L → F2)} {γ γ' : ℕ}
    (h : IsMask γ B) (hγ : γ ≤ γ') : IsMask γ' B := fun ℓ S hS => h ℓ S (hγ.trans hS)

/-- An exposing map stays exposing when its output is padded with zeros. -/
theorem IsMask.extend [Fintype I] [Fintype J] {L' : Type} {c : I → J → L → F2} {γ : ℕ} (h : IsMask γ (bilinOf c))
    {f : L → L'} (hf : Function.Injective f) : IsMask γ (bilinOf fun i j => Function.extend f (c i j) 0) := by
  intro ℓ S hS
  obtain ⟨V, hV⟩ := h ℓ S hS
  refine ⟨fun u ζ => V u (ζ ∘ f), fun t w => ?_⟩
  convert hV t (w ∘ f) using 4 with u
  ext j
  simp [bilinOf_apply, hf.extend_apply]

end Pke.NormalForm
