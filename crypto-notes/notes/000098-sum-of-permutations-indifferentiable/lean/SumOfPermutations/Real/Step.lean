import SumOfPermutations.Real.Weights

/-!
# One query barely changes the distribution of an unseen color (Lemma 10.5)

A color is likelier at a fresh input the more of its edges have both ends covered. One vertex completes at most one such
edge of each color, and fewer than `2 q` in all. By Lemma 10.3, a query has about the effect of four vertices.
-/

noncomputable section
namespace SumOfPermutations
open Finset
open scoped BigOperators
variable {Γ : Graph} {P : Params Γ}

namespace Placement

theorem abs_edgesInside_insert_le (z : Γ.Z) (u : Γ.V) (C : Finset Γ.V) :
    |edgesInside z (insert u C) - edgesInside z C| ≤ if Γ.mate u z ∈ C then 1 else 0 := by
  by_cases hu : u ∈ C
  · rw [insert_eq_of_mem hu]
    split_ifs <;> simp
  have new (v) : (1 - outside v (insert u C)) * (1 - outside (Γ.mate v z) (insert u C)) =
      (1 - outside v C) * (1 - outside (Γ.mate v z) C) + if v ∈ Γ.edge u z then (if Γ.mate u z ∈ C then 1 else 0) else 0 := by
    by_cases hv : v ∈ Γ.edge u z
    · rw [ite_eq_left hv]
      by_cases h : Γ.mate u z ∈ C <;> rcases Graph.mem_edge.1 hv with rfl | rfl <;> simp [outside, hu, h, Γ.mate_ne]
    · obtain ⟨ne, ne'⟩ := not_or.1 (mt (Graph.mem_edge_comm.1 ∘ Graph.mem_edge.2) hv)
      simp only [outside, mem_insert, Ne.symm ne, Ne.symm ne', false_or, ite_eq_right hv, add_zero]
  simp only [edgesInside, new, sum_add_distrib]
  rw [sum_ite_mem, univ_inter, sum_const, Γ.card_edge, add_div, add_sub_cancel_left]
  split_ifs <;> norm_num

theorem smooth_edgesInside (P : Params Γ) (z : Γ.Z) : Smooth P (edgesInside z) 1 :=
  fun u C _ => (abs_edgesInside_insert_le z u C).trans (by split_ifs <;> norm_num)

theorem smooth_expect_edgesInside (P : Params Γ) {φ : Γ.Z → ℝ} (sign : ∀ z, |φ z| = 1) :
    Smooth P (fun C => 𝔼 z, φ z * edgesInside z C) (2 * P.σ) := fun u C small => by
  have count : ((univ.filter fun z => Γ.mate u z ∈ C).card : ℝ) ≤ 2 * P.q := by
    exact_mod_cast (card_le_card_of_injOn (s := univ.filter fun z => Γ.mate u z ∈ C) (Γ.mate u)
      (fun z hz => (mem_filter.1 hz).2) (Γ.mate_injective u).injOn).trans small.le
  rw [← expect_sub_distrib]
  calc _ ≤ 𝔼 z, if Γ.mate u z ∈ C then (1 : ℝ) else 0 := (abs_expect_le _ _).trans <| expect_le_expect fun z _ => by
        rw [← mul_sub, abs_mul, sign, one_mul]
        exact abs_edgesInside_insert_le z u C
    _ ≤ 2 * P.σ := by
        rw [← pr_unif_eq_expect, pr_unif, Params.σ, ← mul_div_assoc]
        exact div_le_div₀ (by positivity) count Γ.L_pos Γ.L_le_d

end Placement

namespace View.Valid
open Placement
variable {s : View Γ} {π : Matching Γ} (hs : s.Valid) (room : s.size + 1 < P.q)
include hs room

/-- A query adds a hidden input, or else adds an edge to the table and removes at most one hidden input. -/
theorem meanCovered_step_le {Φ : Finset Γ.V → ℝ} {b : ℝ} (smooth : Smooth P Φ b) (π : Matching Γ) (c : Query Γ) :
    |(s.after π c).meanCovered Φ - s.meanCovered Φ| ≤ 4.12 * b := by
  have card := hs.card_covered
  have nonneg := smooth.nonneg
  rcases c with x | a <;> simp only [View.after, meanCovered]
  · split_ifs with hx
    · have new := (mem_fresh.1 hx).2 (π.color x)
      have add := smooth.input (U := s.table.used) (R := insert (x, π.color x) s.hidden)
        (by rw [card_insert_of_notMem new]; omega) (x, π.color x)
      rw [erase_insert new] at add
      linarith
    · rw [sub_self, abs_zero]
      linarith
  · generalize π.answer a = e
    have := card_le_card (erase_subset (e.input, e.color) s.hidden)
    have add := (smooth.influence (s.hidden.erase (e.input, e.color))).edge (U := s.table.used) (by omega) e.vertex e.color
    have remove := smooth.input (U := s.table.used) (R := s.hidden) (by omega) (e.input, e.color)
    rw [abs_sub_comm] at remove
    rw [used_insert]
    exact (abs_sub_le _ _ _).trans ((add_le_add add remove).trans (by linarith))

variable (fits : s.Fits π) (c : Query Γ)
include fits

/-- Apart from a small change of normalization, `w` moves as the number of edges inside the covered set does. -/
theorem w_step_le_inside (z : Γ.Z) : |Γ.d * ((s.after π c).w z - s.w z)| ≤
    1.016 * (|(s.after π c).meanCovered (edgesInside z) - s.meanCovered (edgesInside z)| + 2.02 * P.σ) / Γ.L := by
  have grows := s.size_after_le π c
  have before : s.Early P := ⟨hs, by omega⟩
  have later : (s.after π c).Early P := ⟨hs.after fits c, by omega⟩
  have le : s.size ≤ (s.after π c).size := by
    have fewer : ((s.after π c).fresh.card : ℝ) ≤ s.fresh.card := by
      rw [fresh_after]
      exact Nat.cast_le.2 (card_le_card (erase_subset _ _))
    exact Nat.cast_le (α := ℝ).1 (by linarith [later.card_fresh, hs.card_fresh])
  generalize s.after π c = s' at *
  have error : |(Γ.L - s'.size) * degree Γ s'.size * (s'.w z - s.w z) -
      (s'.meanCovered (edgesInside z) - s.meanCovered (edgesInside z))| ≤ 2.02 * P.σ := by
    have old := before.w_eq_inside z
    have new := later.w_eq_inside z
    have upper := before.degree_mul_w_le z
    have lower : 2 - 2.02 * P.σ ≤ (2 * degree Γ s.size - 1) * s.w z := by
      have rare := before.card_fresh_mul_w_le z
      have inside : 0 ≤ s.meanCovered (edgesInside z) := Law.ex_nonneg _ _ fun _ => edgesInside_nonneg _ _
      rw [hs.card_fresh] at rare
      refine le_of_mul_le_mul_left ?_ before.remaining_pos
      linarith [before.size_add_one_le, mul_le_mul_of_nonneg_left before.le_remaining P.σ_pos.le, mul_pos P.σ_pos Γ.L_pos]
    obtain size | size : s'.size = s.size ∨ s'.size = s.size + 1 := by omega
    all_goals
      simp only [size, degree, Nat.cast_add, Nat.cast_one] at old new upper lower ⊢
      exact abs_le.2 ⟨by linarith [P.σ_pos], by linarith [P.σ_pos, before.zero_le_w z]⟩
  have many : Γ.d * Γ.L ≤ 1.016 * ((Γ.L - s'.size) * degree Γ s'.size) := by
    have degree : 127 / 128 * Γ.d ≤ degree Γ s'.size :=
      (mul_le_mul (by linarith [P.σ_le]) Γ.d_le_N Γ.d_pos.le (by linarith [P.σ_le])).trans later.le_degree
    linarith [mul_le_mul later.le_remaining degree (by linarith [Γ.d_pos]) later.remaining_pos.le, mul_pos Γ.d_pos Γ.L_pos]
  have triangle := (abs_sub_abs_le_abs_sub _ _).trans error
  rw [abs_mul, abs_of_pos (mul_pos later.remaining_pos later.degree_pos)] at triangle
  rw [le_div_iff₀ Γ.L_pos, abs_mul, abs_of_pos Γ.d_pos]
  linarith [mul_le_mul_of_nonneg_right many (abs_nonneg (s'.w z - s.w z))]

/-- **Lemma 10.5** for `p = 1`. -/
theorem expect_w_step_le : 𝔼 z, |Γ.d * ((s.after π c).w z - s.w z)| ≤ 10.6 * P.σ / Γ.L := by
  have sign (a : ℝ) : ∃ φ : ℝ, |φ| = 1 ∧ |a| = φ * a := by
    rcases abs_choice a with h | h
    exacts [⟨1, abs_one, by rwa [one_mul]⟩, ⟨-1, by simp, by rwa [neg_one_mul]⟩]
  choose φ unit signed using fun z => sign ((s.after π c).meanCovered (edgesInside z) - s.meanCovered (edgesInside z))
  have swap (s : View Γ) : (s.meanCovered fun C => 𝔼 z, φ z * edgesInside z C) = 𝔼 z, φ z * s.meanCovered (edgesInside z) :=
    (ex_expect _ _).trans (expect_congr rfl fun z _ => Law.ex_const_mul _ _ _)
  have step := (le_abs_self _).trans (hs.meanCovered_step_le room (smooth_expect_edgesInside P unit) π c)
  rw [swap, swap] at step
  refine (expect_le_expect fun z _ => hs.w_step_le_inside room fits c z).trans ?_
  rw [← expect_div, ← mul_expect, expect_add_distrib, Fintype.expect_const]
  simp only [signed, mul_sub, expect_sub_distrib]
  exact div_le_div_of_nonneg_right (by linarith [P.σ_pos]) Γ.L_pos.le

/-- **Lemma 10.5** for `p = ∞`. The case `p = 2` follows from these two. -/
theorem abs_w_step_le (z : Γ.Z) : |Γ.d * ((s.after π c).w z - s.w z)| ≤ 5.3 / Γ.L :=
  (hs.w_step_le_inside room fits c z).trans (div_le_div_of_nonneg_right
    (by linarith [hs.meanCovered_step_le room (smooth_edgesInside P z) π c, P.σ_le]) Γ.L_pos.le)

end View.Valid

end SumOfPermutations
