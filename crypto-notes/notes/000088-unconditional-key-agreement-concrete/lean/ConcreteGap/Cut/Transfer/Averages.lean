import Mathlib
import ConcreteGap.Cut.Transfer.Covers

/-!
# Moving averages

A moving average on a cubic graph is a polynomial in its adjacency operator. The polynomial `spherePolynomial d` sums a function
over the ends of all walks of length `d` that never turn back. Moving averages commute with covering maps.
-/

noncomputable section
namespace ConcreteGap
open Polynomial Finset

/-- A linear map that carries one operator to another does the same for all polynomials in them. -/
theorem aeval_intertwine {M N : Type} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N] (L : M →ₗ[ℝ] N)
    {A : Module.End ℝ M} {B : Module.End ℝ N} (h : ∀ f, B (L f) = L (A f)) (p : ℝ[X]) (f : M) :
    aeval B p (L f) = L (aeval A p f) := by
  induction p using Polynomial.induction_on generalizing f with
  | C a => simp [Module.algebraMap_end_apply]
  | add p q hp hq => simp [hp, hq]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    simp only [map_mul _ (C a * X ^ n), aeval_X, Module.End.mul_apply, h, ih]

/-- The non-backtracking polynomials. -/
def spherePolynomial : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | d + 2 => X * spherePolynomial (d + 1) - C (if d = 0 then 3 else 2) * spherePolynomial d

namespace CubicGraph
variable {V W : Type} (G : CubicGraph V)

/-- The sum over the three neighbors. -/
def adjacency : Module.End ℝ (V → ℝ) where
  toFun f v := ∑ i, f (G.mate (v, i)).1
  map_add' _ _ := funext fun _ => sum_add_distrib
  map_smul' c _ := funext fun _ => (mul_sum _ _ c).symm

theorem adjacency_apply (f : V → ℝ) (v : V) : G.adjacency f v = ∑ i, f (G.mate (v, i)).1 := rfl

/-- The moving average that belongs to the polynomial `p`. -/
def average (p : ℝ[X]) : Module.End ℝ (V → ℝ) := aeval G.adjacency p

variable (p q : ℝ[X]) (f : V → ℝ) (v : V)

theorem average_one : G.average 1 f = f := by simp [average]

theorem average_add : G.average (p + q) f v = G.average p f v + G.average q f v := by simp [average]

theorem average_sub : G.average (p - q) f v = G.average p f v - G.average q f v := by simp [average]

theorem average_C_mul (c : ℝ) : G.average (C c * p) f v = c * G.average p f v := by
  simp [average, Module.algebraMap_end_apply]

theorem average_X_mul : G.average (X * p) f v = ∑ i, G.average p f (G.mate (v, i)).1 := by
  simp [average, adjacency_apply]

theorem sum_turn (g : V × Fin 3 → ℝ) (h : V × Fin 3) : ∑ k, g (turn h k) = ∑ i, g (h.1, i) :=
  Equiv.sum_comp (Equiv.addLeft h.2) fun i => g (h.1, i)

theorem IsCover.average_comp {G : CubicGraph V} {H : CubicGraph W} {φ : V × Fin 3 → W × Fin 3} (cover : G.IsCover H φ)
    (p : ℝ[X]) (f : W → ℝ) (v : V) : G.average p (fun w => f (onVertices φ w)) v = H.average p f (onVertices φ v) := by
  refine congrFun (aeval_intertwine (LinearMap.funLeft ℝ ℝ (onVertices φ)) (fun f => funext fun v => ?_) p f) v
  show ∑ i, f (onVertices φ (G.mate (v, i)).1) = ∑ i, f (H.mate ((φ (v, 0)).1, i)).1
  rw [← sum_turn (fun h => f (H.mate h).1)]
  refine sum_congr rfl fun i _ => ?_
  rw [cover.onVertices_fst, cover.map_mate, ← cover.map_turn, turn_mk_zero]

/-- A value of a moving average reads only finitely many vertices. -/
theorem exists_average_eq_zero : ∃ S : Finset V, ∀ f : V → ℝ, (∀ w ∈ S, f w = 0) → G.average p f v = 0 := by
  classical
  induction p using Polynomial.induction_on generalizing v with
  | C a => exact ⟨{v}, fun f h => by rw [← mul_one (C a), average_C_mul, average_one, h v (by simp), mul_zero]⟩
  | add p q hp hq =>
    obtain ⟨S, hS⟩ := hp v
    obtain ⟨T, hT⟩ := hq v
    exact ⟨S ∪ T, fun f h => by
      rw [average_add, hS f fun w hw => h w (by simp [hw]), hT f fun w hw => h w (by simp [hw]), add_zero]⟩
  | monomial n a ih =>
    choose S hS using ih
    refine ⟨univ.biUnion fun i => S (G.mate (v, i)).1, fun f h => ?_⟩
    rw [pow_succ, ← mul_assoc, mul_comm _ X, average_X_mul]
    exact sum_eq_zero fun i hi => hS _ f fun w hw => h w (mem_biUnion.2 ⟨i, hi, hw⟩)

/-- The sum of `f` over the ends of the walks of length `d` that go on from a vertex entered through `h`. -/
def branchSum (f : V → ℝ) : ℕ → V × Fin 3 → ℝ
  | 0, h => f h.1
  | d + 1, h => branchSum f d (G.step h false) + branchSum f d (G.step h true)

/-- The sum of `f` over the ends of the walks of length `d` from `v`. -/
def sphereSum (f : V → ℝ) : ℕ → V → ℝ
  | 0, v => f v
  | d + 1, v => ∑ i, G.branchSum f d (G.mate (v, i))

theorem sphereSum_succ (d : ℕ) (h : V × Fin 3) :
    G.sphereSum f (d + 1) h.1 = G.branchSum f d (G.mate h) + G.branchSum f (d + 1) h := by
  rw [sphereSum, ← sum_turn (fun h => G.branchSum f d (G.mate h)), Fin.sum_univ_three, turn_zero, add_assoc]
  rfl

theorem average_spherePolynomial : ∀ d, G.average (spherePolynomial d) f = G.sphereSum f d
  | 0 => G.average_one f
  | 1 => funext fun v => by rw [spherePolynomial, ← mul_one X, average_X_mul, average_one]; rfl
  | d + 2 => funext fun v => by
    rw [spherePolynomial, average_sub, average_X_mul, average_C_mul, average_spherePolynomial (d + 1), average_spherePolynomial d]
    simp only [G.sphereSum_succ f d, G.mate_mate, sum_add_distrib]
    suffices back : ∑ i, G.branchSum f d (v, i) = (if d = 0 then 3 else 2) * G.sphereSum f d v by
      rw [back, add_sub_cancel_left]; rfl
    cases d with
    | zero => simp [branchSum, sphereSum]
    | succ d =>
      have split (i : Fin 3) := G.sphereSum_succ f d (v, i)
      have whole : G.sphereSum f (d + 1) v = ∑ i, G.branchSum f d (G.mate (v, i)) := rfl
      rw [Fin.sum_univ_three] at whole ⊢
      rw [ite_eq_right d.succ_ne_zero]
      dsimp only at split
      linarith [split 0, split 1, split 2]

theorem abs_sphereSum_le {f g : V → ℝ} (le : ∀ v, |f v| ≤ g v) (d : ℕ) : |G.sphereSum f d v| ≤ G.sphereSum g d v := by
  have branch (d : ℕ) : ∀ h, |G.branchSum f d h| ≤ G.branchSum g d h := by
    induction d with
    | zero => exact fun h => le h.1
    | succ d ih => exact fun h => (abs_add_le _ _).trans (add_le_add (ih _) (ih _))
  cases d with
  | zero => exact le v
  | succ d => exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => branch d _)

end CubicGraph

open CubicGraph

/-- The weights of the moving average `q` are at least the absolute values of those of `p`. -/
def Majorizes (q p : ℝ[X]) : Prop :=
  ∀ f g : TreeVertex → ℝ, (∀ v, |f v| ≤ g v) → ∀ v, |tree.average p f v| ≤ tree.average q g v

namespace Majorizes
variable {p q p' q' : ℝ[X]}

theorem sphere (d : ℕ) : Majorizes (spherePolynomial d) (spherePolynomial d) := fun f g le v => by
  simpa only [average_spherePolynomial] using tree.abs_sphereSum_le v le d

theorem zero : Majorizes 0 0 := fun _ _ _ _ => by simp [average]

theorem add (h : Majorizes q p) (h' : Majorizes q' p') : Majorizes (q + q') (p + p') := fun f g le v => by
  simp only [average_add]
  exact (abs_add_le _ _).trans (add_le_add (h f g le v) (h' f g le v))

theorem C_mul (h : Majorizes q p) (c : ℝ) : Majorizes (C |c| * q) (C c * p) := fun f g le v => by
  simp only [average_C_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (h f g le v) (abs_nonneg c)

end Majorizes
end ConcreteGap
