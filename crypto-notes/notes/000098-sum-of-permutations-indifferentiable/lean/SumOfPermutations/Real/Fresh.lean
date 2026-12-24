import SumOfPermutations.Real.Counting

/-!
# The edge of a fresh input (Section 10.1)

Given the covered set `C`, a fresh input takes a uniform edge among the `M d_k` that are disjoint from `C`, where
`M = L - k`. Between `L - 2 k` and `M` of them have any one color, so the color is almost uniform.
-/

noncomputable section
namespace SumOfPermutations.View
open Finset Placement
variable {Γ : Graph} {s : View Γ} {P : Params Γ} {x : Γ.X}

theorem colorProb_eq_sum_entryProb (s : View Γ) (x : Γ.X) (z : Γ.Z) : s.colorProb x z = ∑ v, s.entryProb ⟨x, v, z⟩ := by
  rw [colorProb, Law.pr_eq_sum_fiber _ _ fun π : Matching Γ => π.vertex x]
  simp only [entryProb, Entry.mk.injEq, true_and]

private theorem colorProb_total (s : View Γ) (x : Γ.X) : ∑ z, s.colorProb x z = 1 := (s.posterior.map (·.color x)).sum_pr

namespace Early
variable (hs : s.Early P)
include hs

theorem size_add_one_le : (s.size : ℝ) + 1 ≤ P.σ * Γ.L := by
  rw [Params.σ, div_mul_cancel₀ _ Γ.L_pos.ne']
  exact_mod_cast hs.size_lt

theorem le_remaining : 127 / 128 * Γ.L ≤ Γ.L - s.size := by
  linarith [hs.size_add_one_le, mul_le_mul_of_nonneg_right P.σ_le Γ.L_pos.le]

theorem remaining_pos : 0 < Γ.L - s.size := by linarith [hs.le_remaining, Γ.L_pos]

theorem remaining_le_degree : Γ.L - s.size ≤ degree Γ s.size := by
  have := hs.size_add_one_le
  have := mul_le_mul_of_nonneg_right P.σ_le Γ.L_pos.le
  rcases Γ.t_cases with t | t <;> (rw [degree, t]; push_cast; linarith [Γ.L_pos])

theorem degree_pos : 0 < degree Γ s.size := hs.remaining_pos.trans_le hs.remaining_le_degree

/-- (8.3) -/
theorem le_degree : (1 - P.σ) * Γ.N ≤ degree Γ s.size := by
  rw [degree, Graph.N]
  linarith [mul_le_mul_of_nonneg_left hs.size_add_one_le (Nat.cast_nonneg Γ.t)]

theorem sum_mean_vacant (v : Γ.V) : ∑ z, s.meanCovered (vacant v z) = degree Γ s.size * s.meanCovered (outside v) := by
  simp only [mean, ← Law.ex_sum, ← Law.ex_const_mul]
  exact Law.ex_congr_support _ fun f hf => (hs.balanced hf).sum_vacant v

theorem sum_mean_outside : ∑ v, s.meanCovered (outside v) = 2 * (Γ.L - s.size) := by
  simp only [mean, ← Law.ex_sum]
  exact (Law.ex_congr_support _ fun f hf => (hs.balanced hf).sum_outside).trans (Law.ex_const _ _)

/-- A fresh input takes a uniform vacant edge, in either orientation. -/
theorem entryProb_fresh (hx : x ∈ s.fresh) (v : Γ.V) (z : Γ.Z) :
    s.entryProb ⟨x, v, z⟩ = s.meanCovered (vacant v z) / (degree Γ s.size * (2 * (Γ.L - s.size))) := by
  obtain ⟨c, h⟩ := hs.exists_entryProb_eq (mem_fresh.1 hx).1 s.hidden
  have h (v z) := h v z (erase_eq_of_notMem ((mem_fresh.1 hx).2 z))
  have total := colorProb_total s x
  simp only [colorProb_eq_sum_entryProb, h] at total
  rw [sum_comm] at total
  simp only [← mul_sum, hs.sum_mean_vacant, hs.sum_mean_outside] at total
  rw [h, eq_div_iff (mul_pos hs.degree_pos (mul_pos two_pos hs.remaining_pos)).ne', mul_right_comm, total, one_mul]

theorem colorProb_fresh (hx : x ∈ s.fresh) (z : Γ.Z) : s.colorProb x z = s.w z := by
  have same (x') (hx' : x' ∈ s.fresh) : s.colorProb x' z = s.colorProb x z := by
    simp only [colorProb_eq_sum_entryProb, hs.entryProb_fresh hx, hs.entryProb_fresh hx']
  rw [w, expect_congr rfl same, expect_const ⟨x, hx⟩]

private theorem some_fresh : s.fresh.Nonempty := card_pos.1 (Nat.cast_pos.1 (hs.remaining_pos.trans_eq hs.card_fresh.symm))

theorem sum_w : ∑ z, s.w z = 1 := by
  obtain ⟨x, hx⟩ := hs.some_fresh
  simpa only [hs.colorProb_fresh hx] using colorProb_total s x

theorem zero_le_w (z : Γ.Z) : 0 ≤ s.w z := hs.colorProb_fresh hs.some_fresh.choose_spec z ▸ Law.pr_nonneg _ _

/-- `w(z)` is proportional to the expected number of vacant edges of color `z`. -/
theorem w_eq_vacant (z : Γ.Z) : 2 * (Γ.L - s.size) * (degree Γ s.size * s.w z) = ∑ v, s.meanCovered (vacant v z) := by
  obtain ⟨x, hx⟩ := hs.some_fresh
  have := hs.degree_pos.ne'
  have := hs.remaining_pos.ne'
  simp only [← hs.colorProb_fresh hx, colorProb_eq_sum_entryProb, hs.entryProb_fresh hx, ← sum_div]
  field_simp

theorem w_eq_inside (z : Γ.Z) :
    (Γ.L - s.size) * (degree Γ s.size * s.w z) = Γ.L - 2 * s.size + s.meanCovered (edgesInside z) := by
  have count := hs.w_eq_vacant z
  simp only [mean, ← Law.ex_sum, sum_vacant] at count ⊢
  rw [Law.ex_congr_support _ fun f hf => by rw [(hs.balanced hf).card], Law.ex_const_mul, Law.ex_add, Law.ex_const] at count
  push_cast at count
  linarith

theorem degree_mul_w_le (z : Γ.Z) : degree Γ s.size * s.w z ≤ 1 := by
  refine le_of_mul_le_mul_left ?_ (mul_pos two_pos hs.remaining_pos)
  rw [hs.w_eq_vacant, mul_one, ← hs.sum_mean_outside]
  exact sum_le_sum fun v _ => Law.ex_mono _ fun _ => vacant_le_outside _ _ _

theorem le_degree_mul_w (z : Γ.Z) : 1 - 1.01 * P.σ ≤ degree Γ s.size * s.w z := by
  refine le_of_mul_le_mul_left ?_ hs.remaining_pos
  have inside : 0 ≤ s.meanCovered (edgesInside z) := Law.ex_nonneg _ _ fun _ => edgesInside_nonneg _ _
  rw [hs.w_eq_inside]
  linarith [hs.size_add_one_le, mul_le_mul_of_nonneg_left hs.le_remaining P.σ_pos.le, mul_pos P.σ_pos Γ.L_pos]

theorem card_fresh_mul_w_le (z : Γ.Z) : s.fresh.card * s.w z ≤ 1 := by
  rw [hs.card_fresh]
  exact (mul_le_mul_of_nonneg_right hs.remaining_le_degree (hs.zero_le_w z)).trans (hs.degree_mul_w_le z)

/-- (10.2) -/
theorem w_near (z : Γ.Z) : |Γ.d * s.w z - 1| ≤ 1.01 * P.σ := by
  have nonneg := hs.zero_le_w z
  have below : degree Γ s.size ≤ Γ.d := by
    rw [degree, Γ.d_eq]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) Γ.t) (Nat.cast_nonneg s.size)]
  have above : (1 - P.σ) * Γ.d ≤ degree Γ s.size :=
    (mul_le_mul_of_nonneg_left Γ.d_le_N (by linarith [P.σ_le])).trans hs.le_degree
  have upper := (mul_le_mul_of_nonneg_right above nonneg).trans (hs.degree_mul_w_le z)
  have rough : Γ.d * s.w z ≤ 1.01 := by linarith [mul_le_mul_of_nonneg_right P.σ_le (mul_nonneg Γ.d_pos.le nonneg)]
  rw [abs_le]
  constructor
  · linarith [hs.le_degree_mul_w z, mul_le_mul_of_nonneg_right below nonneg]
  · linarith [mul_le_mul_of_nonneg_left rough P.σ_pos.le]

/-- An inverse query `y` returns a fresh input if `y` is not covered, and then the other end is uniform among `d_k`
vertices. -/
theorem pr_fresh_owner (y : Γ.V) (z : Γ.Z) :
    (s.posterior.pr fun π => (π.answer (.inverse y)).color = z ∧ (π.answer (.inverse y)).input ∈ s.fresh) =
      s.meanCovered (vacant y z) / degree Γ s.size := by
  have owner (x) : (s.posterior.pr fun π => (π.answer (.inverse y)).input = x ∧ (π.answer (.inverse y)).color = z) =
      s.entryProb ⟨x, y, z⟩ + s.entryProb ⟨x, Γ.mate y z, z⟩ := by
    rw [entryProb, entryProb, ← Law.pr_or_of_disjoint _ fun π h h' => Γ.mate_ne y z (congrArg Entry.vertex (h'.symm.trans h))]
    refine Law.pr_congr _ fun π => ⟨?_, ?_⟩
    · obtain ⟨holds, entry⟩ := (Matching.answer_eq_iff (π := π) (a := .inverse y)).1 rfl
      rintro ⟨rfl, rfl⟩
      exact (Graph.mem_edge.1 (Graph.mem_edge_comm.1 holds)).imp (fun h => entry.trans (Entry.ext rfl h rfl))
        fun h => entry.trans (Entry.ext rfl h rfl)
    · rintro (h | h) <;> (rw [Matching.answer_eq_iff.2 ⟨by simp, h⟩]; exact ⟨rfl, rfl⟩)
  rw [Law.pr_eq_sum_fiber _ _ fun π : Matching Γ => (π.answer (.inverse y)).input]
  refine (sum_subset (subset_univ s.fresh) fun x _ hx => ?_).symm.trans ?_
  · exact Law.pr_eq_zero _ fun π h => hx (h.1 ▸ h.2.2)
  calc _ = ∑ _x ∈ s.fresh, 2 * (s.meanCovered (vacant y z) / (degree Γ s.size * (2 * (Γ.L - s.size)))) :=
        sum_congr rfl fun x hx => ((Law.pr_congr _ fun π => by grind).trans (owner x)).trans (by
          rw [hs.entryProb_fresh hx, hs.entryProb_fresh hx, vacant_mate, ← two_mul])
    _ = _ := by
      have := hs.remaining_pos.ne'
      rw [sum_const, nsmul_eq_mul, hs.card_fresh]
      field_simp

/-- A vertex belongs to a fresh input just when it is not covered. -/
theorem pr_free (v : Γ.V) :
    (s.posterior.pr fun π => (π.answer (.inverse v)).input ∈ s.fresh) = s.meanCovered (outside v) := by
  rw [Law.pr_eq_sum_fiber _ _ fun π : Matching Γ => (π.answer (.inverse v)).color]
  simp only [hs.pr_fresh_owner, ← sum_div, hs.sum_mean_vacant, mul_div_cancel_left₀ _ hs.degree_pos.ne']

/-- A query rarely shows a given color at a fresh input. This is the step in the proof of Lemma 10.2. -/
theorem pr_new_color_le (c : Query Γ) (z : Γ.Z) :
    (s.posterior.pr fun π => π.subject c ∈ s.fresh ∧ π.color (π.subject c) = z) ≤ 1.01 / Γ.N := by
  have N_pos := Γ.d_pos.trans_le Γ.d_le_N
  refine le_trans ?_ ((div_le_div_iff₀ hs.degree_pos N_pos (a := 1)).2
    (by linarith [hs.le_degree, mul_le_mul_of_nonneg_right P.σ_le N_pos.le]))
  have input (x) : (s.posterior.pr fun π => x ∈ s.fresh ∧ π.color x = z) ≤ 1 / degree Γ s.size := by
    refine le_trans ?_ ((le_div_iff₀' hs.degree_pos).2 (hs.degree_mul_w_le z))
    by_cases hx : x ∈ s.fresh
    · exact (Law.pr_mono _ fun _ => And.right).trans_eq (hs.colorProb_fresh hx z)
    · exact (Law.pr_eq_zero _ fun _ h => hx h.1).trans_le (hs.zero_le_w z)
  rcases c with x | x | y
  · exact input x
  · have subject (π : Matching Γ) : π.subject (.inr (.forward x)) = x := ((Matching.answer_eq_iff (a := .forward x)).1 rfl).1
    simpa only [subject] using input x
  · exact ((Law.pr_congr _ fun _ => and_comm).trans (hs.pr_fresh_owner y z)).trans_le (div_le_div_of_nonneg_right
      (Law.ex_le_const _ fun _ => (vacant_le_outside _ _ _).trans (outside_le_one _ _)) hs.degree_pos.le)

end Early

theorem w_empty (P : Params Γ) (z : Γ.Z) : (empty : View Γ).w z = 1 / Γ.d := by
  have early : (empty : View Γ).Early P := ⟨valid_empty, P.q_pos⟩
  have count := early.w_eq_inside z
  have inside : (empty : View Γ).meanCovered (edgesInside z) = 0 := by
    simp [mean, covered, empty, Table.used, edgesInside, outside]
  rw [inside, show (empty : View Γ).size = 0 from rfl, degree, Nat.cast_zero, sub_zero, ← Γ.d_eq] at count
  rw [eq_div_iff Γ.d_pos.ne']
  exact mul_left_cancel₀ Γ.L_pos.ne' (by linarith)

end SumOfPermutations.View
