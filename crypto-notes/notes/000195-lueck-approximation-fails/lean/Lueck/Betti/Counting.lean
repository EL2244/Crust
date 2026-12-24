import Lueck.Topology.Chains
import Shared.LinearAlgebra.Subspaces

/-!
# Counting cycles, cocycles and simplices

A list of faces `t x 0, t x 1, …` for every `x` defines two dual systems of equations, whose solutions are the cycles
and the cocycles. We compare their dimensions with each other and with the Betti numbers, and count the simplices of a
cover.
-/

noncomputable section

open Module

namespace Lueck

variable (k : Type) [Field k] {X Y X' Y' : Type} {m : ℕ} (t : X → Fin m → Y)

/-- The alternating sum of a function over the faces. -/
@[simps] def coboundary : (Y → k) →ₗ[k] X → k where
  toFun c x := ∑ i, (-1) ^ i.val * c (t x i)
  map_add' _ _ := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum, mul_left_comm]

/-- The functions whose alternating sums all vanish. -/
def cocycles : Submodule k (Y → k) := LinearMap.ker (coboundary k t)

variable {k t} in
theorem mem_cocycles {c : Y → k} : c ∈ cocycles k t ↔ ∀ x, ∑ i, (-1) ^ i.val * c (t x i) = 0 := funext_iff

variable {k} in
theorem mem_cocycles_three {t : X → Fin 3 → Y} {c : Y → k} :
    c ∈ cocycles k t ↔ ∀ x, c (t x 0) + c (t x 2) = c (t x 1) := by
  refine mem_cocycles.trans (forall_congr' fun x => .trans (Eq.congr_left ?_) sub_eq_zero)
  simp [Fin.sum_univ_three]
  ring

variable [Fintype X]

/-- The chains without boundary, which are those orthogonal to every coboundary. -/
def cyclesOf : Submodule k (X → k) := (LinearMap.range (coboundary k t)).perp

variable {k t} in
theorem mem_cyclesOf {f : X → k} : f ∈ cyclesOf k t ↔ ∀ c, ∑ x, f x * coboundary k t c x = 0 :=
  Submodule.mem_perp'.trans Set.forall_mem_range

theorem finrank_cyclesOf [Finite Y] :
    (finrank k (cyclesOf k t) : ℤ) = finrank k (cocycles k t) + Nat.card X - Nat.card Y := by
  have := Fintype.ofFinite Y
  have chains := Submodule.finrank_add_finrank_perp (LinearMap.range (coboundary k t))
  have cochains := (coboundary k t).finrank_range_add_finrank_ker
  rw [finrank_pi] at cochains
  rw [cyclesOf, cocycles, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

/-- The cycles do not depend on the names of the simplices, nor on the unused faces. -/
theorem finrank_cyclesOf_congr [Fintype X'] {t' : X' → Fin m → Y'} (e : X' ≃ X) {j : Y → Y'} (hj : j.Injective)
    (h : ∀ x i, t' x i = j (t (e x) i)) : finrank k (cyclesOf k t) = finrank k (cyclesOf k t') := by
  suffices same : cyclesOf k t = (cyclesOf k t').comap (LinearEquiv.funCongrLeft k k e).toLinearMap by
    rw [same, (LinearEquiv.ofSubmodule' _ _).finrank_eq]
  ext f
  rw [Submodule.mem_comap, mem_cyclesOf, mem_cyclesOf, (hj.surjective_comp_right (γ := k)).forall]
  simp [h, ← e.sum_comp]

namespace DeltaSet

variable (A : DeltaSet) [∀ n, Fintype (A.Simplex n)] (n : ℕ)

/-- The faces of the simplices of dimension `n + 1`. -/
abbrev faces (σ : A.Simplex (n + 1)) (i : Fin (n + 2)) : A.Simplex n := A.face i σ

theorem finrank_ker_boundary : finrank k (LinearMap.ker (A.boundary k n)) = finrank k (cyclesOf k (A.faces n)) := by
  classical
  suffices same : LinearMap.ker (A.boundary k n) =
      (cyclesOf k (A.faces n)).comap (Finsupp.linearEquivFunOnFinite k k _).toLinearMap by
    rw [same, (LinearEquiv.ofSubmodule' _ _).finrank_eq]
  ext f
  have adjoint (c) : ∑ σ, f σ * coboundary k (A.faces n) c σ = Finsupp.linearCombination k c (A.boundary k n f) := by
    rw [boundary, Finsupp.apply_linearCombination, Finsupp.linearCombination_apply, Finsupp.sum_fintype] <;> simp
  simp only [Submodule.mem_comap, mem_cyclesOf, LinearEquiv.coe_coe, Finsupp.linearEquivFunOnFinite_apply, adjoint]
  refine ⟨fun h c => by rw [LinearMap.mem_ker.1 h, map_zero], fun h => Finsupp.ext fun τ => ?_⟩
  simpa using h (Pi.single τ 1)

theorem betti_eq_cycles : (A.betti k (n + 1) : ℤ) = finrank k (cyclesOf k (A.faces n)) +
    finrank k (cyclesOf k (A.faces (n + 1))) - Nat.card (A.Simplex (n + 1 + 1)) := by
  have quotient := A.betti_succ k n
  have chains := (A.boundary k (n + 1)).finrank_range_add_finrank_ker
  rw [finrank_ker_boundary] at quotient chains
  rw [finrank_finsupp_self, ← Nat.card_eq_fintype_card] at chains
  omega

end DeltaSet

variable {V Q : Type} [Group Q] {K : AbstractSimplicialComplex V} {height : V → ℕ} {n : ℕ}

instance [Finite V] : Fintype ((ordered K height).Simplex n) := Fintype.ofFinite _

namespace Cocycle

variable (ℓ : Cocycle K Q)

/-- The heights that order the faces of the complex order those of the cover too. -/
theorem injOn_cover (distinct : ∀ s ∈ K, Set.InjOn height s) :
    ∀ s ∈ ℓ.cover, Set.InjOn (height ∘ Prod.snd) (s : Set (Q × V)) := by
  rintro s ⟨-, ⟨t, ht, le⟩, sheets⟩ x hx y hy e
  have same : x.2 = y.2 := distinct t ht (le ⟨x, hx, rfl⟩) (le ⟨y, hy, rfl⟩) e
  exact Prod.ext (by simpa [same] using sheets x hx y hy) same

theorem mul_label_simplex (σ : (ordered K height).Simplex n) (i j l : Fin (n + 1)) :
    ℓ.label (σ.1 i) (σ.1 j) * ℓ.label (σ.1 j) (σ.1 l) = ℓ.label (σ.1 i) (σ.1 l) :=
  ℓ.mul_label (σ.2.2.mono (by simp [Set.insert_subset_iff]))

/-- The lift of a simplex whose first vertex lies on the sheet `g`. -/
def lift (g : Q) (σ : (ordered K height).Simplex n) : (ordered ℓ.cover (height ∘ Prod.snd)).Simplex n :=
  ⟨fun i => (g * ℓ.label (σ.1 0) (σ.1 i), σ.1 i), σ.2.1, (Set.finite_range _).toFinset,
    ⟨by simp [Set.range_nonempty], σ.2.2.mono (by simp [Set.range_subset_iff]), by simp [mul_assoc, mul_label_simplex]⟩,
    (Set.Finite.coe_toFinset _).ge⟩

/-- Every simplex of the cover is such a lift, in one way. -/
def liftEquiv : Q × (ordered K height).Simplex n ≃ (ordered ℓ.cover (height ∘ Prod.snd)).Simplex n where
  toFun x := ℓ.lift x.1 x.2
  invFun σ := ((σ.1 0).1, ⟨Prod.snd ∘ σ.1, σ.2.1,
    let ⟨_, hs, le⟩ := σ.2.2
    hs.2.1.mono (Set.range_comp _ _ ▸ Set.image_mono le)⟩)
  left_inv := fun (g, σ) => Prod.ext (by simp [lift]) rfl
  right_inv σ :=
    let ⟨_, hs, le⟩ := σ.2.2
    Subtype.ext (funext fun i => Prod.ext (hs.2.2 _ (le ⟨0, rfl⟩) _ (le ⟨i, rfl⟩)) rfl)

@[simp] theorem lift_apply (g : Q) (σ : (ordered K height).Simplex n) (i : Fin (n + 1)) :
    (ℓ.lift g σ).1 i = (g * ℓ.label (σ.1 0) (σ.1 i), σ.1 i) := rfl

theorem exists_lift (τ : (ordered ℓ.cover (height ∘ Prod.snd)).Simplex n) : ∃ g σ, ℓ.lift g σ = τ :=
  Prod.exists.1 (ℓ.liftEquiv.surjective τ)

theorem card_cover :
    Nat.card ((ordered ℓ.cover (height ∘ Prod.snd)).Simplex n) = Nat.card Q * Nat.card ((ordered K height).Simplex n) :=
  (Nat.card_congr ℓ.liftEquiv.symm).trans (Nat.card_prod _ _)

end Cocycle

end Lueck
