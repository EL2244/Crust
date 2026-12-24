import Shared.Algebra.Polynomial.Roots
import Shared.LinearAlgebra.RankBlocks
import Shared.LinearAlgebra.RankNormalForm

/-!
# The generic rank of a matrix that depends on one parameter

Let `M(τ)` be a matrix of polynomials. Its kernel has a limit as `τ` tends to zero, and the generic rank is at least the
codimension of that limit. This one fact gives Flanders's lemma, the splitting lemma, and the step of the amplification.
-/

-- A product of two matrices whose sizes are still to be inferred is the usual product.
attribute [default_instance 100] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace RankBarrier

open Matrix Polynomial Module Filter

/-- A bounded function with natural values attains its maximum. -/
theorem exists_max_of_bounded {α : Type} {s : Set α} (hs : s.Nonempty) (f : α → ℕ) {b : ℕ} (hb : ∀ x ∈ s, f x ≤ b) :
    ∃ x ∈ s, ∀ y ∈ s, f y ≤ f x := by
  have bdd : BddAbove (f '' s) := ⟨b, by rintro _ ⟨x, hx, rfl⟩; exact hb x hx⟩
  obtain ⟨x, hx, e⟩ := Nat.sSup_mem (hs.image f) bdd
  exact ⟨x, hx, fun y hy => e ▸ le_csSup bdd ⟨y, hy, rfl⟩⟩

variable {K L m n : Type} [Field K] [Field L] [Fintype m] [Fintype n]

/-- All but finitely many values of `M(τ)` have at least the rank of any given specialization. -/
theorem eventually_le_rank (M : Matrix m n K[X]) (f : K[X] →+* L) :
    ∀ᶠ τ in cofinite, (M.map f).rank ≤ (M.map (eval τ)).rank := by
  obtain ⟨r, c, minor⟩ := le_rank_iff_exists_minor.1 (le_refl (M.map f).rank)
  have ne : (M.submatrix r c).det ≠ 0 := fun h => minor <| (f.map_det (M.submatrix r c)).symm.trans (by rw [h, map_zero])
  filter_upwards [(finite_setOfPred_isRoot ne).compl_mem_cofinite] with τ hτ
  exact le_rank_iff_exists_minor.2 ⟨r, c, fun h => hτ (((evalRingHom τ).map_det (M.submatrix r c)).trans h)⟩

/-- The limit of the kernel of `M(τ)` at `τ = 0`: the values `u(0)` of the polynomial solutions of `M(τ) u(τ) = 0`. -/
def limitKernel (M : Matrix m n K[X]) : Submodule K (n → K) where
  carrier := {u₀ | ∃ u : n → K[X], M *ᵥ u = 0 ∧ ∀ i, (u i).coeff 0 = u₀ i}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨u, hu, eu⟩ ⟨v, hv, ev⟩ => ⟨u + v, by simp [mulVec_add, hu, hv, eu, ev]⟩
  smul_mem' := fun c _ ⟨u, hu, eu⟩ => ⟨c • u, by simp [mulVec_smul, hu, eu]⟩

omit [Fintype m] in
/-- If a constant matrix `B` is injective on the limit of the kernel, it is injective on all polynomial solutions: a
solution of `B u(τ) = 0` is divisible by `τ`, and so is the quotient, and so on. -/
private theorem eq_zero_of_injective_on_limitKernel {r : Type} {M : Matrix m n K[X]} {B : Matrix r n K}
    (hB : ∀ u₀ ∈ limitKernel M, B *ᵥ u₀ = 0 → u₀ = 0) {u : n → K[X]} (hM : M *ᵥ u = 0) (hu : B.map C *ᵥ u = 0) :
    u = 0 := by
  have base (u : n → K[X]) (hM : M *ᵥ u = 0) (hu : B.map C *ᵥ u = 0) (i : n) : (u i).coeff 0 = 0 := by
    refine congrFun (hB (fun i => (u i).coeff 0) ⟨u, hM, fun _ => rfl⟩ (_root_.funext fun j => ?_)) i
    simpa [mulVec, dotProduct, finsetSum_coeff] using congrArg (coeff · 0) (congrFun hu j)
  suffices ∀ k i, (u i).coeff k = 0 from _root_.funext fun i => Polynomial.ext fun k => this k i
  intro k
  induction k generalizing u with
  | zero => exact base u hM hu
  | succ k ih =>
    choose v hv using fun i => X_dvd_iff.2 (base u hM hu i)
    obtain rfl : u = (X : K[X]) • v := _root_.funext hv
    have cancel {o : Type} (A : Matrix o n K[X]) (h : A *ᵥ ((X : K[X]) • v) = 0) : A *ᵥ v = 0 := by
      rw [mulVec_smul] at h
      exact _root_.funext fun j => (mul_eq_zero.1 (congrFun h j)).resolve_left X_ne_zero
    simpa using ih (cancel _ hM) (cancel _ hu)

/-- **The generic rank is at least the codimension of the limit of the kernel.** -/
theorem eventually_card_le_rank_add_limitKernel (M : Matrix m n K[X]) :
    ∀ᶠ τ in cofinite, Fintype.card n ≤ (M.map (eval τ)).rank + finrank K (limitKernel M) := by
  classical
  -- Let `B` project onto the limit of the kernel. Stacked on `M`, it makes an injective matrix over `K(τ)`.
  obtain ⟨π, hπ⟩ := LinearMap.exists_extend (LinearMap.id : limitKernel M →ₗ[K] limitKernel M)
  let B : Matrix n n K := LinearMap.toMatrix' ((limitKernel M).subtype ∘ₗ π)
  have apply_B (u : n → K) : B *ᵥ u = π u := LinearMap.toMatrix'_mulVec _ u
  have rank_B : B.rank ≤ finrank K (limitKernel M) :=
    Submodule.finrank_mono <| by rintro _ ⟨u, rfl⟩; rw [mulVecLin_apply, apply_B]; exact (π u).2
  have inj_B : ∀ u₀ ∈ limitKernel M, B *ᵥ u₀ = 0 → u₀ = 0 := fun u₀ h e =>
    (congrArg Subtype.val (LinearMap.congr_fun hπ ⟨u₀, h⟩)).symm.trans ((apply_B u₀).symm.trans e)
  let f := algebraMap K[X] (FractionRing K[X])
  have full : (fromRows (M.map f) (B.map (f.comp C))).rank = Fintype.card n := by
    refine rank_eq_card_width_iff.2 fun v hv => ?_
    obtain ⟨⟨b, hb⟩, multiple⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors K[X]) v
    choose u hu using multiple
    have e : f ∘ u = f b • v := _root_.funext fun i => (hu i).trans (Algebra.smul_def b (v i))
    have clear {o : Type} (A : Matrix o n K[X]) (h : A.map f *ᵥ v = 0) : A *ᵥ u = 0 := _root_.funext fun j =>
      IsFractionRing.to_map_eq_zero_iff.1 (show f _ = 0 by rw [f.map_mulVec, e, mulVec_smul, h]; simp)
    obtain rfl := eq_zero_of_injective_on_limitKernel inj_B
      (clear M (_root_.funext fun j => congrFun hv (.inl j))) (clear _ (_root_.funext fun j => congrFun hv (.inr j)))
    exact _root_.funext fun i => (mul_eq_zero.1 ((congrFun e i).symm.trans (map_zero f))).resolve_left
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb)
  filter_upwards [eventually_le_rank M f] with τ hτ
  have := rank_fromRows_le (M.map f) (B.map (f.comp C))
  rw [rank_map (f.comp C)] at this
  omega

end RankBarrier
