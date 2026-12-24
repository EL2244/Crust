import Lueck.Topology.Singular

/-!
# Barycentric subdivision

We construct only the prism `T` between a simplex and its subdivision, and define the subdivision as `1 - ∂T - T∂`. It
is then a chain map homotopic to the identity, and what remains is to see that it makes the simplices smaller.
-/

noncomputable section

open Finsupp stdSimplex

namespace Lueck

variable {k : Type} [Field k] {l m n : ℕ}

namespace DeltaSet

variable {A B : DeltaSet} (T : ∀ n, (A.Simplex n →₀ k) →ₗ[k] A.Simplex (n + 1) →₀ k)

/-- The map `1 - ∂T - T∂`, at which the homotopy `T` ends if it starts at the identity. -/
def deform : ∀ n, (A.Simplex n →₀ k) →ₗ[k] A.Simplex n →₀ k
  | 0 => .id - A.boundary k 0 ∘ₗ T 0
  | n + 1 => .id - T n ∘ₗ A.boundary k n - A.boundary k (n + 1) ∘ₗ T (n + 1)

theorem deform_boundary (c : A.Simplex (n + 1) →₀ k) :
    deform T n (A.boundary k n c) = A.boundary k n (c - T n (A.boundary k n c)) := by
  cases n <;> simp [deform]

theorem ChainMap.deform_map (f : ChainMap A B k) {T' : ∀ n, (B.Simplex n →₀ k) →ₗ[k] B.Simplex (n + 1) →₀ k}
    (h : ∀ n c, T' n (f.map n c) = f.map (n + 1) (T n c)) (c : A.Simplex n →₀ k) :
    deform T' n (f.map n c) = f.map n (deform T n c) := by
  cases n <;> simp [deform, h, f.boundary_map]

end DeltaSet

open DeltaSet

/-! ## Straight simplices -/

/-- The straight simplex with the vertices `v`. -/
def affine (v : Fin (n + 1) → Δ m) : C(Δ n, Δ m) where
  toFun t := ⟨∑ i, t.1 i • (v i).1, (convex_stdSimplex ℝ _).sum_mem (fun i _ => t.2.1 i) t.2.2 fun i _ => (v i).2⟩
  continuous_toFun := Continuous.subtype_mk (Continuous.comp (g := fun t : Fin (n + 1) → ℝ => ∑ i, t i • (v i).1)
    (by fun_prop) continuous_subtype_val) _

theorem affine_apply (v : Fin (n + 1) → Δ m) (t : Δ n) (a : Fin (m + 1)) : affine v t a = ∑ i, t i * v i a :=
  Finset.sum_apply a .univ fun i => t.1 i • (v i).1

@[simp] theorem affine_comp_vertex (v : Fin (n + 1) → Δ m) : affine v ∘ vertex = v := by
  ext i a; simp [affine_apply, Pi.single_apply]

theorem affine_affine (v : Fin (m + 1) → Δ l) (w : Fin (n + 1) → Δ m) (t : Δ n) :
    affine v (affine w t) = affine (affine v ∘ w) t := by
  ext a
  simp only [affine_apply, Function.comp_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem affine_map (v : Fin (m + 1) → Δ l) (f : Fin (n + 1) → Fin (m + 1)) (t : Δ n) :
    affine v (map f t) = affine (v ∘ f) t := by
  have : map f t = affine (vertex ∘ f) t := by
    ext a; simp [affine_apply, FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Pi.single_apply, eq_comm]
  rw [this, affine_affine, ← Function.comp_assoc, affine_comp_vertex]

/-- The straight simplices in `Δ m`, given by their vertices. -/
@[reducible] def straight (m : ℕ) : DeltaSet where
  Simplex n := Fin (n + 1) → Δ m
  face i v := v ∘ i.succAbove
  face_face v h := congrArg (v ∘ ·) (succAbove_comp_succAbove h)

/-- An affine map sends straight simplices to straight simplices. -/
def straight.hom (v : Fin (m + 1) → Δ l) : Hom (straight m) (straight l) where
  map _ w := affine v ∘ w
  face_map _ _ _ := rfl

/-- Joins a chain to the point `b`. -/
def cone (b : Δ m) : ((straight m).Simplex n →₀ k) →ₗ[k] (straight m).Simplex (n + 1) →₀ k :=
  lmapDomain k k fun v => Fin.cons b v

theorem boundary_cone (b : Δ m) (c : (straight m).Simplex (n + 1) →₀ k) :
    (straight m).boundary k (n + 1) (cone b c) = c - cone b ((straight m).boundary k n c) := by
  suffices (straight m).boundary k (n + 1) ∘ₗ cone b = .id - cone b ∘ₗ (straight m).boundary k n from
    LinearMap.congr_fun this c
  ext v : 2
  simp [cone, boundary, Fin.sum_univ_succ (n := n + 2), pow_succ, sub_eq_add_neg]
  rfl

variable (k) in
/-- The prism between a straight simplex and its subdivision is the cone from the barycenter over the simplex and the
prisms of its faces. -/
def straight.prism (m : ℕ) : ∀ n, ((straight m).Simplex n →₀ k) →ₗ[k] (straight m).Simplex (n + 1) →₀ k
  | 0 => 0
  | n + 1 => linearCombination k fun v =>
    cone (affine v barycenter) (single v 1 - prism m n ((straight m).boundary k n (single v 1)))

theorem straight.prism_hom (v : Fin (m + 1) → Δ l) (n : ℕ) (c : (straight m).Simplex n →₀ k) :
    prism k l n (((hom v).chains k).map n c) = ((hom v).chains k).map (n + 1) (prism k m n c) := by
  have map_cone (n b) (c : (straight m).Simplex n →₀ k) :
      ((hom v).chains k).map _ (cone b c) = cone (affine v b) (((hom v).chains k).map n c) := by
    simp only [Hom.chains, cone, lmapDomain_apply, ← mapDomain_comp]
    exact congrArg (mapDomain · c) (funext fun w => Fin.comp_cons (affine v) b w)
  induction n with
  | zero => simp [prism]
  | succ n ih =>
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply]
    refine LinearMap.congr_fun ?_ c
    ext w : 2
    simp only [LinearMap.comp_apply, lsingle_apply, prism, linearCombination_single, one_smul, map_cone, map_sub, ← ih,
      ← ((hom v).chains k).boundary_map, (hom v).chains_single k, affine_affine]
    rfl

/-- Each simplex of the subdivision stays close to one vertex of `v`, which has a weight of at least `1 / (n + 1)` at
all its corners. -/
theorem straight.subdivision_mem (v : Fin (n + 1) → Δ m) :
    deform (prism k m) n (single v 1) ∈ supported k k {w | ∃ j, ∀ i a, v j a / (n + 1) ≤ w i a} := by
  induction n with
  | zero =>
    rw [show deform (prism k m) 0 (single v 1) = single v 1 by simp [deform, prism]]
    apply single_mem_supported
    exact ⟨0, fun i a => by simp [Fin.fin_one_eq_zero i]⟩
  | succ n ih =>
    -- The subdivision is the cone from the barycenter over the subdivisions of the faces.
    have : deform (prism k m) (n + 1) (single v 1) =
        cone (affine v barycenter) (deform (prism k m) n ((straight m).boundary k n (single v 1))) := by
      rw [deform_boundary]
      simp only [deform, prism, LinearMap.sub_apply, LinearMap.comp_apply, linearCombination_single, one_smul]
      rw [boundary_cone, LinearMap.id_apply, sub_sub_cancel]
    simp only [this, (straight m).boundary_single, map_sum, map_smul]
    refine sum_mem fun l _ => Submodule.smul_mem _ _ <| map_mem_of_supported _ (ih _) fun w ⟨j, close⟩ => ?_
    rw [cone, lmapDomain_apply, mapDomain_single]
    refine single_mem_supported _ _ ⟨l.succAbove j, Fin.cases (fun a => ?_) fun i a => le_trans ?_ (close i a)⟩
    · have weight (i) : (barycenter : Δ (n + 1)) i = (Fintype.card (Fin (n + 2)) : ℝ)⁻¹ := rfl
      rw [Fin.cons_zero, affine_apply]
      refine le_trans ?_ (Finset.single_le_sum (fun i _ => mul_nonneg (stdSimplex.zero_le ..) (stdSimplex.zero_le ..))
        (Finset.mem_univ (l.succAbove j)))
      rw [weight, Fintype.card_fin, div_eq_inv_mul, Nat.cast_succ (n + 1)]
    · exact div_le_div_of_nonneg_left (stdSimplex.zero_le ..) (by positivity) (by simp)

/-- The map onto such a simplex shrinks all distances in the `ℓ¹` metric by the factor `n / (n + 1)`. -/
theorem affine_shrinks {w : Fin (n + 1) → Δ m} {u : Δ m} (close : ∀ i a, u a / (n + 1) ≤ w i a) (s t : Δ n) :
    ∑ a, |affine w s a - affine w t a| ≤ (∑ i, |s i - t i|) * (n / (n + 1)) := calc
  _ = ∑ a, |∑ i, (s i - t i) * (w i a - u a / (n + 1))| := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    simp [affine_apply, sub_mul]
  _ ≤ ∑ a, ∑ i, |s i - t i| * (w i a - u a / (n + 1)) := Finset.sum_le_sum fun a _ =>
    (Finset.abs_sum_le_sum_abs ..).trans_eq (by simp only [abs_mul, abs_of_nonneg (sub_nonneg.2 (close _ a))])
  _ = _ := by
    rw [Finset.sum_comm, Finset.sum_mul]
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, stdSimplex.sum_eq_one,
      one_sub_div (Nat.cast_add_one_ne_zero (R := ℝ) n), add_sub_cancel_right]

/-! ## Singular simplices -/

namespace singular

variable {X : Type} [TopologicalSpace X]

/-- A singular simplex sends the straight simplices in its domain to singular simplices. -/
@[simps] def hom (σ : C(Δ m, X)) : Hom (straight m) (singular X) where
  map _ w := σ.comp (affine w)
  face_map _ _ w := ContinuousMap.ext fun t => congrArg σ (affine_map w _ t)

variable (k X) in
/-- The prism between a singular simplex and its subdivision. -/
def prism (n : ℕ) : ((singular X).Simplex n →₀ k) →ₗ[k] (singular X).Simplex (n + 1) →₀ k :=
  linearCombination k fun σ => ((hom σ).chains k).map _ (straight.prism k n n (single vertex 1))

theorem subdivision_single (σ : C(Δ n, X)) :
    deform (prism k X) n (single σ 1) = ((hom σ).chains k).map n (deform (straight.prism k n) n (single vertex 1)) := by
  have identity : affine (vertex (X := Fin (n + 1))) = .id _ := by ext t a; simp [affine_apply, Pi.single_apply]
  rw [← ChainMap.deform_map (T' := prism k X), Hom.chains_single, hom_map, identity, ContinuousMap.comp_id]
  intro l c
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply]
  refine LinearMap.congr_fun ?_ c
  ext w : 2
  have natural := straight.prism_hom w l (single vertex (1 : k))
  rw [Hom.chains_single, show (straight.hom w).map l vertex = w from affine_comp_vertex w] at natural
  simp only [LinearMap.comp_apply, lsingle_apply]
  rw [natural, Hom.chains_single, prism, linearCombination_single, one_smul]
  simp only [Hom.chains, lmapDomain_apply, ← mapDomain_comp]
  exact mapDomain_congr fun u _ => ContinuousMap.ext fun t => congrArg σ (affine_affine w u t)

end singular

end Lueck
