import HypercubeSlicing.Definitions
import Shared.Probability.Fourier.Degree

/-! # Elementary facts about edges and hyperplanes -/

namespace HypercubeSlicing

open Finset Topology Cube

variable {ι : Type}

theorem flipAt_apply [DecidableEq ι] (i j : ι) (x : Vertex ι) : flipAt i x j = if j = i then !x j else x j := by
  split_ifs with h
  · rw [h, flipAt_self]; rfl
  · exact flipAt_of_ne h x

theorem flipAt_comm [DecidableEq ι] (i j : ι) (x : Vertex ι) : flipAt i (flipAt j x) = flipAt j (flipAt i x) := by
  funext k
  simp only [flipAt_apply]
  split_ifs <;> rfl

variable [Fintype ι]

/-- A sum over the vertices may be taken at the other ends of their edges in direction `i`. -/
theorem sum_flipAt [DecidableEq ι] (i : ι) (φ : Vertex ι → ℝ) : ∑ x, φ (flipAt i x) = ∑ x, φ x :=
  (Function.Involutive.bijective (flipAt_flipAt i)).sum_comp φ

/-- To compare two sums over the vertices, count the two ends of each edge in direction `i` together. -/
theorem sum_le_sum_of_edges [DecidableEq ι] (i : ι) {φ ψ : Vertex ι → ℝ}
    (h : ∀ x, φ x + φ (flipAt i x) ≤ ψ x + ψ (flipAt i x)) : ∑ x, φ x ≤ ∑ x, ψ x := by
  have := sum_le_sum (s := univ) fun x _ => h x
  rw [sum_add_distrib, sum_add_distrib, sum_flipAt, sum_flipAt] at this
  linarith

/-- The Hamming norm of a vertex is its number of ones. -/
theorem hammingNorm_eq_card (x : Vertex ι) : hammingNorm x = #{i | x i} := by simp [hammingNorm, Bool.zero_eq_false]

/-- An edge joins two consecutive layers of the hypercube. -/
theorem hammingNorm_flipAt [DecidableEq ι] (i : ι) (x : Vertex ι) :
    hammingNorm (flipAt i x) = hammingNorm x + 1 ∨ hammingNorm x = hammingNorm (flipAt i x) + 1 := by
  have up (y : Vertex ι) (zero : y i = false) : hammingNorm (flipAt i y) = hammingNorm y + 1 := by
    rw [hammingNorm_eq_card, hammingNorm_eq_card, ← card_insert_of_notMem (a := i) (by simp [zero])]
    congr 1
    grind [flipAt_apply]
  cases bit : x i
  · exact .inl (up x bit)
  · exact .inr (by simpa using up (flipAt i x) (by rw [flipAt_apply, ite_eq_left rfl, bit]; rfl))

namespace Hyperplane

/-- The hyperplane `x₁ + … + xₙ = c`. -/
def layer (c : ℝ) : Hyperplane ι := ⟨fun _ => 1, c⟩

theorem eval_layer (c : ℝ) (x : Vertex ι) : (layer c).eval x = hammingNorm x - c := by
  simp [eval, layer, hammingNorm_eq_card]

variable (ℓ : Hyperplane ι)

theorem degreeLE_eval : DegreeLE ℓ.eval 1 :=
  (DegreeLE.sum fun i _ => degreeLE_apply (fun b : Bool => if b then ℓ.w i else 0) i).sub (degreeLE_const ℓ.c 1)

/-- A slight decrease of `c` moves the vertices on a hyperplane to its positive side, and no other vertex changes side. -/
theorem exists_nudge : ∃ ℓ' : Hyperplane ι, ∀ x, (0 ≤ ℓ.eval x → 0 < ℓ'.eval x) ∧ (ℓ.eval x < 0 → ℓ'.eval x < 0) := by
  have room (x : Vertex ι) : ∀ᶠ ε in 𝓝 0, ℓ.eval x < 0 → ε < -ℓ.eval x :=
    Filter.eventually_imp_distrib_left.2 fun h => eventually_lt_nhds (neg_pos.2 h)
  obtain ⟨ε, pos, small⟩ := (Filter.eventually_all.2 room).exists_gt
  refine ⟨⟨ℓ.w, ℓ.c - ε⟩, fun x => ?_⟩
  rw [show eval ⟨ℓ.w, ℓ.c - ε⟩ x = ℓ.eval x + ε from (sub_add ..).symm]
  exact ⟨fun h => by linarith, fun h => by linarith [small x h]⟩

variable [DecidableEq ι]

/-- An affine function remains affine if each of its arguments is replaced by a variable or by a constant. -/
theorem exists_subst {κ : Type} [Fintype κ] (ℓ : Hyperplane κ) (F : Vertex ι → Vertex κ)
    (wiring : ∀ k, (∃ i, ∀ x, F x k = x i) ∨ ∃ b, ∀ x, F x k = b) : ∃ ℓ' : Hyperplane ι, ∀ x, ℓ'.eval x = ℓ.eval (F x) := by
  have term (k : κ) : ∃ t : Hyperplane ι, ∀ x, (if F x k then ℓ.w k else 0) = t.eval x := by
    obtain ⟨i, h⟩ | ⟨b, h⟩ := wiring k
    · refine ⟨⟨Pi.single i (ℓ.w k), 0⟩, fun x => ?_⟩
      rw [eval, Fintype.sum_eq_single i fun j hj => by simp [hj]]
      simp [h]
    · exact ⟨⟨0, -if b then ℓ.w k else 0⟩, fun x => by simp [eval, h]⟩
  choose t ht using term
  refine ⟨⟨fun i => ∑ k, (t k).w i, ∑ k, (t k).c + ℓ.c⟩, fun x => ?_⟩
  simp only [eval, ht, sum_sub_distrib, sub_sub]
  rw [sum_comm]
  simp

/-- A flip of the `i`th bit changes `ℓ` by a step of size `|wᵢ|`. -/
theorem step_sq (x : Vertex ι) (i : ι) : (ℓ.eval x - ℓ.eval (flipAt i x)) ^ 2 = ℓ.w i ^ 2 := by
  rw [eval, eval, sub_sub_sub_cancel_right, ← sum_sub_distrib,
    Fintype.sum_eq_single i fun j h => by rw [flipAt_of_ne h, sub_self], flipAt_apply]
  cases x i <;> simp

/-- The ends of a sliced edge are less than one step from the hyperplane. -/
theorem Slices.eval_sq_lt {ℓ : Hyperplane ι} {x : Vertex ι} {i : ι} (h : ℓ.Slices x i) : ℓ.eval x ^ 2 < ℓ.w i ^ 2 := by
  rw [Slices] at h
  linarith [ℓ.step_sq x i, sq_nonneg (ℓ.eval (flipAt i x))]

/-- A hyperplane can be moved off the vertices so that its sliced edges remain sliced. -/
theorem exists_off_vertices :
    ∃ ℓ' : Hyperplane ι, (∀ x, ℓ'.eval x ≠ 0) ∧ ∀ x i, ℓ.Slices x i → ℓ'.Slices x i := by
  obtain ⟨ℓ', h⟩ := ℓ.exists_nudge
  refine ⟨ℓ', fun x => ?_, fun x i slices => ?_⟩
  · rcases le_or_gt 0 (ℓ.eval x) with side | side
    exacts [((h x).1 side).ne', ((h x).2 side).ne]
  · rcases mul_neg_iff.1 slices with ⟨here, there⟩ | ⟨here, there⟩
    · exact mul_neg_of_pos_of_neg ((h _).1 here.le) ((h _).2 there)
    · exact mul_neg_of_neg_of_pos ((h _).2 here) ((h _).1 there.le)

end Hyperplane

end HypercubeSlicing
