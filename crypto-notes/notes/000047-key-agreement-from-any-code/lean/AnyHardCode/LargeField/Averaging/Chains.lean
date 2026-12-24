import AnyHardCode.Calculus.Sharings

/-! # Chains

We use a gate `Ψ` on a set `V` of vertices to describe an affine space of functions on `V`, namely its sharings of 1. In
the paper these are the projectors, and the vertices are the pairs of points. A chain puts a coefficient on each edge
between two vertices, and it is a sharing of `s` if `∑ c(γ, δ) (P γ - P δ) = s` for every function `P` of the space. This is
equation (2.1). -/

noncomputable section
namespace AnyHardCode.Gate
open Complexity Finset

variable {F : Type} [Field F] [Fintype F] [Coded F] {ι U V : Type} [Fintype ι] [Coded ι] [Fintype U] [Coded U] [Fintype V]
  [Coded V] {Ψ : Gate F V} {s : F}

omit [Fintype F] [Coded F] in
/-- A linear condition holds for all sharings if it holds for a basis. -/
theorem forall_shares_iff (p : F → (V → F) → Prop) (zero : p 0 fun _ => 0)
    (linear : ∀ a t f t' f', p t f → p t' f' → p (a * t + t') fun v => a * f v + f' v) :
    (∀ r, p (Submodule.rows Ψ r none) fun v => Submodule.rows Ψ r (some v)) ↔ ∀ t f, Ψ.Shares t f → p t f := by
  refine ⟨fun basis t f shares => ?_, fun all r => all _ _ (shares_parts.2 (Submodule.rows_mem Ψ r))⟩
  exact Submodule.span_induction (p := fun w _ => p (w none) fun v => w (some v)) (Set.forall_mem_range.2 basis) zero
    (fun _ _ _ _ h h' => by simpa using linear 1 _ _ _ _ h h') (fun a _ _ h => by simpa using linear a _ _ _ _ h zero)
    ((Submodule.span_rows Ψ).ge shares)

/-- The combinations of the linear forms `ℓ · i` that are constant on the functions of `Ψ`. -/
@[efficient] def dual (Ψ : Gate F V) (ℓ : (V → F) → ι → F) (linear : IsLinear fun (_ : F) f => ℓ f) : Gate F ι :=
  ofEquations (fun s c r => ∑ i, c i * ℓ (fun v => Submodule.rows Ψ r (some v)) i - s * Submodule.rows Ψ r none)
    fun _ _ _ _ _ _ => by
      simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
      ring

theorem shares_dual {ℓ : (V → F) → ι → F} {linear : IsLinear fun (_ : F) f => ℓ f} {c : ι → F} :
    (dual Ψ ℓ linear).Shares s c ↔ ∀ t f, Ψ.Shares t f → ∑ i, c i * ℓ f i = s * t := by
  simp only [dual, shares_ofEquations, sub_eq_zero]
  have zero : ∀ i, ℓ (fun _ => 0) i = 0 := linear.zero
  refine forall_shares_iff (fun t f => ∑ i, c i * ℓ f i = s * t) (by simp [zero]) fun a t f t' f' h h' => ?_
  have expand : ∀ i, ℓ (fun v => a * f v + f' v) i = a * ℓ f i + ℓ f' i := linear a t f t' f'
  simp only [expand, mul_add, mul_left_comm _ a, sum_add_distrib, ← mul_sum, h, h']

/-- The sharing of a secret among the edges. It asserts that no function of `Ψ` is constant along the true edges. -/
@[efficient] def chains (Ψ : Gate F V) : Gate F (V × V) := dual Ψ (fun f e => f e.1 - f e.2) fun _ _ _ _ _ _ => by ring

theorem shares_chains {c : V × V → F} :
    (chains Ψ).Shares s c ↔ ∀ t f, Ψ.Shares t f → ∑ e, c e * (f e.1 - f e.2) = s * t := shares_dual

/-- **If no function fits a set of edges, then some sharing of 1 lies on these edges.** -/
theorem exists_chain (K : Finset (V × V)) (unfit : ∀ f, Ψ.Shares 1 f → ∃ e ∈ K, f e.1 ≠ f e.2) :
    ∃ c, (chains Ψ).Shares 1 c ∧ ∀ e, c e ≠ 0 → e ∈ K := by
  classical
  let value (o : Option V) : Module.Dual F Ψ := .proj o ∘ₗ Submodule.subtype Ψ
  let difference (e : V × V) := if e ∈ K then value e.1 - value e.2 else 0
  -- The secret vanishes where all the differences do, so it is a linear combination of them.
  have combination : value none ∈ Submodule.span F (Set.range difference) := mem_span_of_iInf_ker_le_ker fun w constant => by
    by_contra nonzero
    obtain ⟨e, mem, ne⟩ := unfit _ (inv_mul_cancel₀ nonzero ▸ (shares_parts.2 w.2).mul (value none w)⁻¹)
    exact ne (congrArg _ (by simpa [difference, value, mem, sub_eq_zero] using (Submodule.mem_iInf _).1 constant e))
  obtain ⟨c, eq⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 combination
  refine ⟨fun e => if e ∈ K then c e else 0, shares_chains.2 fun t f shares => ?_, by simp +contextual⟩
  simpa [difference, value] using congr($eq ⟨_, shares⟩)

/-- The matrices that take the functions of `Φ` to those of `Ψ`, and whose column `v` has the sum `weight v`. -/
@[efficient] def averages (Φ : Gate F U) (Ψ : Gate F V) (weight : V → F) : Gate F (U × V) :=
  (⨅ r, Ψ.pullback (fun s _ => s * Submodule.rows Φ r none) (fun _ M v => ∑ u, M (u, v) * Submodule.rows Φ r (some u))
    (fun _ _ _ _ _ _ => by ring) fun _ _ _ _ _ _ => by simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]) ⊓
  ofEquations (fun s M v => ∑ u, M (u, v) - weight v * s) fun _ _ _ _ _ _ => by
    simp only [sum_add_distrib, ← mul_sum]
    ring

theorem shares_averages {Φ : Gate F U} {weight : V → F} {M : U × V → F} : (averages Φ Ψ weight).Shares s M ↔
    (∀ t f, Φ.Shares t f → Ψ.Shares (s * t) fun v => ∑ u, M (u, v) * f u) ∧ ∀ v, ∑ u, M (u, v) = weight v * s := by
  simp only [averages, shares_inf, shares_iInf, shares_pullback, shares_ofEquations, sub_eq_zero]
  refine and_congr_left' (forall_shares_iff (fun t f => Ψ.Shares (s * t) fun v => ∑ u, M (u, v) * f u)
    (by simpa using Ψ.shares_zero) fun a t f t' f' h h' => ((h.mul a).add h').congr (by ring) fun v => ?_)
  simp only [mul_add, mul_left_comm _ a, sum_add_distrib, ← mul_sum]

omit [Fintype F] [Coded F] [Coded ι] [Coded V] in
/-- A weighted sum of the shares after a linear map, term by term. -/
theorem sum_terms [DecidableEq V] (target : ι → V) (term : ι → F) (weight : V → F) :
    ∑ v, (∑ i, if target i = v then term i else 0) * weight v = ∑ i, term i * weight (target i) := by
  simp only [sum_mul]
  rw [sum_comm]
  simp

end AnyHardCode.Gate
