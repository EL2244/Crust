import LpnToLwe.Matching.Bilinear

/-!
# Graphs with many induced matchings

A bipartite graph whose edges fall into `T` induced matchings gives `T` bilinear maps that do not disturb each other.
Each matching multiplies the entries at the two ends of its edges, and `4 d` such products make `u₁ v₁ - u₂ v₂` in a
field of degree `d`.

The graphs are of the type of Ruzsa and Szemerédi. We put their points on a paraboloid in place of the paper's sphere,
which saves choosing a radius and a prime modulus.
-/

noncomputable section
namespace LpnToLwe.Matching
open Finset Module Polynomial

/-- Matchings with the edges `Edge` between two copies of `Vertex`, such that no edge of one matching has both ends in
another. -/
structure InducedMatchings (Vertex Index Edge : Type) where
  (left right : Index → Edge ↪ Vertex)
  induced : ∀ m m' e e₁ e₂, left m e₁ = left m' e → right m e₂ = right m' e → m' = m

variable {Vertex Index Index' Edge Edge' : Type}

/-- Divide each matching into parts, and keep some of the parts. -/
def InducedMatchings.split {Part : Type} (G : InducedMatchings Vertex Index Edge) (keep : Index' ↪ Index × Part)
    (divide : Part × Edge' ↪ Edge) : InducedMatchings Vertex Index' Edge' where
  left m := ⟨fun e => G.left (keep m).1 (divide ((keep m).2, e)), fun _ _ => by simp⟩
  right m := ⟨fun e => G.right (keep m).1 (divide ((keep m).2, e)), fun _ _ => by simp⟩
  induced m m' e e₁ e₂ left right := by
    have same := G.induced _ _ _ _ _ left right
    have part := divide.injective ((G.left _).injective (left.trans (congrArg (G.left · _) same)))
    exact keep.injective (Prod.ext same (Prod.mk.inj part).1.symm)

/-- Join each vertex `z` to `z + (x, |x|²)`, for `x` in a set whose squared distances are not zero. The edges for one
`x` that start on a hyperplane parallel to the tangent of the paraboloid at `x` form an induced matching. -/
def paraboloid {Z ι : Type} [CommRing Z] [Fintype ι] (x : Index → ι → Z)
    (apart : ∀ i i', (x i - x i') ⬝ᵥ (x i - x i') = 0 → i = i') :
    InducedMatchings ((ι → Z) × Z) (Index × Z) (ι → Z) where
  left m := ⟨fun z => (z, m.2 + 2 * x m.1 ⬝ᵥ z), fun _ _ h => congrArg Prod.fst h⟩
  right m := ⟨fun z => (z + x m.1, m.2 + 2 * x m.1 ⬝ᵥ z + x m.1 ⬝ᵥ x m.1),
    fun _ _ h => add_right_cancel (congrArg Prod.fst h)⟩
  induced := by
    rintro ⟨i, c⟩ ⟨i', c'⟩ z z₁ z₂ left right
    obtain ⟨rfl, height₁⟩ := Prod.mk.inj left
    obtain ⟨position, height₂⟩ := Prod.mk.inj right
    have projected := congrArg (x i ⬝ᵥ ·) position
    simp only [dotProduct_add] at projected height₁ height₂
    obtain rfl : i = i' := apart i i' <| by
      simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (x i') (x i)]
      linear_combination height₁ - height₂ + 2 * projected
    rw [add_right_cancel height₁]

variable {K L : Type} [Field K] [Field L] [Algebra K L] [Fintype K] [Fintype L] {n T N : ℕ}

/-- By evaluation and interpolation, a product in an extension of degree `d` takes `2 d` products in the base field. -/
theorem exists_multiplication (degree : 2 * finrank K L ≤ n) (points : n ≤ Fintype.card K) :
    ∃ (ev : Fin n → L →ₗ[K] K) (red : (Fin n → K) →ₗ[K] L), ∀ u v, red (fun e => ev e u * ev e v) = u * v := by
  classical
  obtain ⟨x⟩ : Nonempty (Fin n ↪ K) := Function.Embedding.nonempty_of_card_le (by simpa)
  -- Write each element as a polynomial in a primitive element.
  have θ := Field.powerBasisOfFiniteOfSeparable K L
  let poly : L →ₗ[K] K[X] := θ.basis.constr K fun i => X ^ i.val
  have low (u) : (poly u).natDegree ≤ θ.dim - 1 := by
    rw [Basis.constr_apply_fintype]
    exact natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_smul_le _ _).trans (by rw [natDegree_X_pow]; omega)
  have inverse (u) : aeval θ.gen (poly u) = u := by simpa [poly] using θ.basis.sum_repr u
  refine ⟨fun e => leval (x e) ∘ₗ poly, (aeval θ.gen).toLinearMap ∘ₗ Lagrange.interpolate univ x, fun u v => ?_⟩
  have small : (poly u * poly v).natDegree < n :=
    (natDegree_mul_le_of_le (low u) (low v)).trans_lt (by have := θ.finrank; have := θ.dim_pos; omega)
  have := Lagrange.eq_interpolate (s := univ) x.injective.injOn (f := poly u * poly v)
    (degree_le_natDegree.trans_lt (by rw [card_univ, Fintype.card_fin]; exact_mod_cast small))
  simp only [eval_mul] at this
  exact (congrArg (aeval θ.gen) this).symm.trans (by rw [map_mul, inverse, inverse])

/-- **Lemma 16.4.** `T` induced matchings with `4 d` edges each give `ν(T d) ≤ 3 T q⁵ ν(S)³`. -/
theorem InducedMatchings.derivable (G : InducedMatchings Vertex (Fin T) (Fin n ⊕ Fin n)) (hT : 0 < T)
    (degree : 2 * finrank K L ≤ n) (points : n ≤ Fintype.card K) (small : Derivable K L (Vertex → K) N) :
    Derivable K L (Fin T → L) (3 * T * Fintype.card L ^ 5 * N ^ 3) := by
  obtain ⟨ev, red, product⟩ := exists_multiplication degree points
  -- Each half of a matching multiplies its two ends, and `place` writes a pair `(u₁, u₂)` at one side of a matching.
  let half (m : Fin T) (side : Fin n → Fin n ⊕ Fin n) : (Vertex → K) →ₗ[K] (Vertex → K) →ₗ[K] L :=
    ((LinearMap.mul K (Fin n → K)).compl₁₂ (.funLeft K K (G.left m ∘ side))
      (.funLeft K K (G.right m ∘ side))).compr₂ red
  let entry : Fin n ⊕ Fin n → L × L →ₗ[K] K := Sum.elim (ev · ∘ₗ .fst K L L) (ev · ∘ₗ .snd K L L)
  let place (ends : Fin n ⊕ Fin n ↪ Vertex) : L × L →ₗ[K] Vertex → K := .pi (Function.extend ends entry 0)
  have edge (m m' u v e) : place (G.left m) u (G.left m' e) * place (G.right m) v (G.right m' e) =
      if m' = m then entry e u * entry e v else 0 := by
    simp only [place, LinearMap.pi_apply]
    split_ifs with same
    · rw [same, (G.left m).injective.extend_apply, (G.right m).injective.extend_apply]
    by_cases left : ∃ e₁, G.left m e₁ = G.left m' e
    · rw [Function.extend_apply' (f := G.right m) _ _ _ fun ⟨e₂, right⟩ =>
        same (G.induced _ _ _ _ _ left.choose_spec right)]
      exact mul_zero _
    · rw [Function.extend_apply' _ _ _ left]
      exact zero_mul _
  refine Quadrics.derivable ⟨fun m => half m .inl - half m .inr, fun m => place (G.left m), fun m => place (G.right m),
    fun m m' u v => ?_⟩ hT small
  have half_eq (side) : half m' side (place (G.left m) u) (place (G.right m) v) =
      red fun e => if m' = m then entry (side e) u * entry (side e) v else 0 :=
    congrArg red (funext fun e => edge m m' u v (side e))
  simp only [LinearMap.sub_apply, half_eq]
  split_ifs
  exacts [congrArg₂ (· - ·) (product _ _) (product _ _), sub_self _]

end LpnToLwe.Matching
