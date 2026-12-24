import Shared.Algebra.MvPolynomial.Functions

/-! # Polynomial maps with values in a vector space -/

namespace RankBarrier

variable {F ι κ U V V' : Type} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  [AddCommGroup V'] [Module F V'] {e e' : ℕ}

/-- `Φ` is a polynomial of degree at most `e` whose coefficients are vectors. -/
inductive IsPolyMap (e : ℕ) : ((ι → F) → V) → Prop
  | term {p : (ι → F) → F} (hp : HasDegreeLE p e) (v : V) : IsPolyMap e fun ξ => p ξ • v
  | add {Φ Φ' : (ι → F) → V} : IsPolyMap e Φ → IsPolyMap e Φ' → IsPolyMap e fun ξ => Φ ξ + Φ' ξ

namespace IsPolyMap

variable {Φ Φ' : (ι → F) → V}

theorem congr (h : IsPolyMap e Φ) (eq : ∀ ξ, Φ ξ = Φ' ξ) : IsPolyMap e Φ' := funext eq ▸ h

theorem const (v : V) : IsPolyMap e fun _ : ι → F => v := (term (.const 1) v).congr fun _ => one_smul F v

theorem mono (h : IsPolyMap e Φ) (le : e ≤ e') : IsPolyMap e' Φ := by
  induction h with
  | term hp v => exact term (hp.mono le) v
  | add _ _ ih ih' => exact ih.add ih'

theorem sum {s : Finset κ} {Φ : κ → (ι → F) → V} (h : ∀ j ∈ s, IsPolyMap e (Φ j)) :
    IsPolyMap e fun ξ => ∑ j ∈ s, Φ j ξ :=
  (Finset.sum_induction Φ (IsPolyMap e) (fun _ _ => add) (const 0) h).congr fun _ => Finset.sum_apply _ _ _

theorem map (h : IsPolyMap e Φ) (π : V →ₗ[F] V') : IsPolyMap e fun ξ => π (Φ ξ) := by
  induction h with
  | term hp v => exact (term hp (π v)).congr (by simp)
  | add _ _ ih ih' => exact (ih.add ih').congr (by simp)

/-- Degrees add under a bilinear map. -/
theorem map₂ {Θ : (ι → F) → U} (h : IsPolyMap e Φ) (h' : IsPolyMap e' Θ) (β : V →ₗ[F] U →ₗ[F] V') :
    IsPolyMap (e + e') fun ξ => β (Φ ξ) (Θ ξ) := by
  induction h with
  | add _ _ ih ih' => exact (ih.add ih').congr (by simp)
  | term hp v =>
    induction h' with
    | term hq u => exact (term (hp.mul hq) (β v u)).congr (by simp [smul_smul, mul_comm])
    | add _ _ ih ih' => exact (ih.add ih').congr fun _ => (map_add _ _ _).symm

/-- Degrees multiply under composition. -/
theorem comp (h : IsPolyMap e Φ) {g : (κ → F) → ι → F} (hg : ∀ i, HasDegreeLE (g · i) e') :
    IsPolyMap (e * e') fun ξ => Φ (g ξ) := by
  induction h with
  | term hp v => exact term (hp.comp hg) v
  | add _ _ ih ih' => exact ih.add ih'

/-- Every coordinate of a polynomial map is a polynomial. -/
theorem hasDegreeLE (h : IsPolyMap e Φ) (φ : V →ₗ[F] F) : HasDegreeLE (fun ξ => φ (Φ ξ)) e := by
  induction h with
  | term hp v => exact (hp.mul_const (φ v)).congr (by simp)
  | add _ _ ih ih' => exact (ih.add ih').congr (by simp)

theorem linear [Fintype ι] (L : (ι → F) →ₗ[F] V) : IsPolyMap 1 L := by
  classical
  refine (sum (s := .univ) fun i _ => term (hasDegreeLE_apply i) (L (Pi.single i 1))).congr fun ξ => ?_
  simp only [← map_smul, ← map_sum]
  exact congrArg L (by ext j; simp [Finset.sum_apply, Pi.single_apply])

end IsPolyMap

end RankBarrier
