import PlantedClique.Security.Definitions
import PlantedClique.Security.Sizes

/-!
# A hard pattern stays hard on linear forms (Step 4 in the proof of Proposition 11.8)

A pattern is hard if no small test is correlated with its count on matrices of uniform signs. In a null run we meet the
count of other matrices, whose cells hold linear forms, each in its own group of uniform signs.

To get from one to the other, multiply each group by one more uniform sign, and fix everything else. Each cell then
holds its new sign times a known weight. The count is linear in every edge, so a weight in [-1, 1] may be replaced by a
random sign with that mean, which can be fixed too. It remains to see that the weights rarely leave that interval.
-/

noncomputable section

namespace PlantedClique.Pattern

open CliqueToHypergraph Complexity Finset Function Matrix

variable {v m C S : ℕ} {H : Pattern v} {W : ℝ}

/-! ## Weights -/

/-- The count is linear in the matrix of each edge, so independent matrices may be replaced by their means. -/
theorem ex_count {Ω : Type} (μ : H.edges → Law Ω) (z : H.edges → Ω → Fin m → Fin m → ℝ) :
    ((Law.pi μ).ex fun ω => H.count fun e => z e (ω e)) = H.count fun e i j => (μ e).ex (z e · i j) := by
  simp only [count, Law.ex_div_const, Law.ex_sum]
  exact congrArg (· / _) (sum_congr rfl fun i _ => Law.ex_pi_prod μ fun e ω => z e ω (i e.1.1) (i e.1.2))

theorem count_const_mul (c : ℝ) (z : H.edges → Fin m → Fin m → ℝ) :
    (H.count fun e i j => c * z e i j) = c ^ #H.edges * H.count z := by
  simp only [count, prod_mul_distrib, prod_const, card_univ, Fintype.card_coe, ← mul_sum, mul_div_assoc]

/-- Coins do not help a circuit to correlate with the count. -/
theorem IsHard.tests (hard : H.IsHard C m) {f : (H.edges → Fin m → Fin m → Bool) → ℝ} (test : Tossable (m ^ C) f) :
    |(unif _).ex fun z => f z * H.count fun e i j => sgn (z e i j)| ≤ 1 / (m : ℝ) ^ C := by
  obtain ⟨circuits, small, rfl⟩ := exists_circuits_of_tossable test
  simp only [← Law.ex_mul_const]
  rw [Law.ex_comm]
  exact (Law.abs_ex_le _ _).trans (Law.ex_le_const_support _ fun g mem => hard g (small g mem))

/-- Known weights of size at most `W` on the cells raise this bound by a factor `W` for each edge. -/
theorem IsHard.weighted (hard : H.IsHard C m) {f : (H.edges → Fin m → Fin m → Bool) → ℝ} (test : Tossable S f)
    (size : 4 * S + 2 ≤ m ^ C) (pos : 0 < W) (a : H.edges → Fin m → Fin m → ℝ) (bounded : ∀ e i j, |a e i j| ≤ W) :
    |(unif _).ex fun z => f z * H.count fun e i j => sgn (z e i j) * a e i j| ≤ W ^ #H.edges * (1 / (m : ℝ) ^ C) := by
  -- Each weight is `W` times the mean of a random sign.
  let flips := Law.pi fun e => signs fun c : Fin m × Fin m => a e c.1 c.2 / W
  have on_average (z : H.edges → Fin m → Fin m → Bool) : (H.count fun e i j => sgn (z e i j) * a e i j)
      = W ^ #H.edges * flips.ex fun σ => H.count fun e i j => sgn (z e i j == σ e (i, j)) := by
    rw [ex_count _ fun e (σ : Fin m × Fin m → Bool) i j => sgn (z e i j == σ (i, j)), ← count_const_mul]
    refine congrArg _ (funext₃ fun e i j => ?_)
    simp only [sgn_beq, Law.ex_const_mul, ex_signs_sgn]
    rw [clip_of_abs_le (by rw [abs_div, abs_of_pos pos, div_le_one pos]; exact bounded e i j)]
    field_simp
  simp only [on_average, mul_left_comm (f _), Law.ex_const_mul _ (W ^ _), ← flips.ex_const_mul (f _)]
  rw [abs_mul, abs_of_pos (pow_pos pos _), Law.ex_comm]
  refine mul_le_mul_of_nonneg_left (Law.abs_ex_le_const _ fun σ => ?_) (by positivity)
  -- Once these signs are fixed, the test can multiply its inputs by them itself.
  let flip (z : H.edges → Fin m → Fin m → Bool) (e i j) := z e i j == σ e (i, j)
  have twice : Involutive flip := fun z => funext₃ fun e i j => by simp [flip]
  have cheap : LocalCirc flip 1 := .pi fun e => .pi fun i => .pi fun j =>
    localCirc_op (· == ·) (localCirc_wires (by fun_prop)) (localCirc_wires (.const _))
  have flipped := hard.tests ((test.call cheap).mono (by omega))
  rw [← ex_unif_comp (law_bijective twice.bijective)] at flipped
  simpa only [twice _] using flipped

/-! ## Linear forms -/

variable {I R : Type} [Fintype I] [Fintype R]

/-- Each cell `(i, j)` of the edge `e` has its own group of signs, and holds their sum with the coefficients `w e`. -/
def cellForms (w : H.edges → I × R → ℝ) (y : H.edges × (I × Fin m × Fin m) × R → Bool) (e : H.edges) (i j : Fin m) :
    ℝ :=
  ∑ q, w e q * sgn (y (e, (q.1, i, j), q.2))

/-- The form of some cell exceeds 1 in absolute value. -/
def Overflows (w : H.edges → I × R → ℝ) (y : H.edges × (I × Fin m × Fin m) × R → Bool) : Prop :=
  ∃ c : H.edges × Fin m × Fin m, 1 < |cellForms w y c.1 c.2.1 c.2.2|

/-- For short coefficient vectors that is rare, by Hoeffding's bound. -/
theorem pr_overflows_le {w : H.edges → I × R → ℝ} {t : ℝ} (pos : 0 < t) (short : ∀ e, l2Norm (w e) ≤ t⁻¹) :
    (unif _).pr (Overflows (m := m) w) ≤ #H.edges * m ^ 2 * (2 * Real.exp (-(t ^ 2 / 2))) := by
  refine (Law.pr_exists_le_card_mul_const _ (p := 2 * Real.exp (-(t ^ 2 / 2))) fun c => ?_).trans_eq (by simp [sq])
  have tail := (around_signs (u := fun _ : I × R => 0) (by simp)).tail (w c.1) (inv_pos.2 pos)
    (by rw [one_mul, dotProduct_self_eq_l2Norm_sq]; gcongr; exact short _) pos.le
  rw [← signs_map_comp (fun _ => 0) (e := fun q : I × R => (c.1, (q.1, c.2), q.2)) fun _ _ _ => by grind] at tail
  simpa [signs_zero, pos.ne', dotProduct, cellForms] using tail

/-- If the forms never exceed `W`, and exceed 1 so rarely that a factor `W` on each edge does not matter, then their
count is nearly as hard as that of signs. -/
theorem IsHard.on_forms (hard : H.IsHard C m) {f : (H.edges × (I × Fin m × Fin m) × R → Bool) → ℝ}
    (test : Tossable S f) (size : 16 * S + 10 ≤ m ^ C) {w : H.edges → I × R → ℝ} (pos : 0 < W)
    (bounded : ∀ e, ∑ q, |w e q| ≤ W) (rare : W ^ #H.edges * (unif _).pr (Overflows (m := m) w) ≤ 1) :
    |(unif _).ex fun y => f y * H.count (cellForms w y)| ≤ 2 * (1 / (m : ℝ) ^ C) := by
  classical
  let Signs := H.edges × (I × Fin m × Fin m) × R → Bool
  let product (y : Signs) := f y * H.count (cellForms w y)
  -- Multiply the group of each cell by a sign σ. This keeps uniform signs uniform, and multiplies the form by σ.
  let flip (σ : H.edges → Fin m → Fin m → Bool) (y : Signs) : Signs :=
    fun (e, (a, i, j), r) => σ e i j == y (e, (a, i, j), r)
  have twice (σ) : Involutive (flip σ) := fun y => funext fun q => by simp [flip]
  have multiples (σ y) : cellForms w (flip σ y) = fun e i j => sgn (σ e i j) * cellForms w y e i j := by
    unfold cellForms
    simp only [flip, sgn_beq, mul_sum, mul_left_comm]
  -- For fixed `y` we have a test on σ, and the count of σ with known weights.
  have each (y : Signs) :
      |(unif _).ex fun σ => product (flip σ y)| ≤ (if Overflows w y then W else 1) ^ #H.edges * (1 / (m : ℝ) ^ C) := by
    have cheap : LocalCirc (flip · y) 1 :=
      .pi fun q => localCirc_op (· == ·) (localCirc_wires (by fun_prop)) (localCirc_wires (.const _))
    simp only [product, multiples]
    refine hard.weighted (test.call cheap) (by omega) (by split_ifs <;> linarith) _ fun e i j => ?_
    split_ifs with overflow
    · exact (abs_sum_le_sum_abs _ _).trans (by simpa [abs_mul] using bounded e)
    · exact not_lt.1 (not_exists.1 overflow (e, i, j))
  calc |(unif Signs).ex product|
    _ = |(unif _).ex fun σ => (unif Signs).ex fun y => product (flip σ y)| := by
        simp only [ex_unif_comp (law_bijective (twice _).bijective) product, Law.ex_const]
    _ ≤ (unif Signs).ex fun y => (if Overflows w y then W else 1) ^ #H.edges * (1 / (m : ℝ) ^ C) := by
        grw [Law.ex_comm, Law.abs_ex_le, each]
    _ ≤ _ := by
        simp only [Law.ex_mul_const, ite_pow, one_pow, Law.ex_ite]
        gcongr ?_ * _
        linarith [(unif Signs).pr_nonneg (Overflows w)]

/-- At the parameters of the protocol, it is enough that the coefficient vectors have length at most 1 / ℓ. -/
theorem hard_on_short_forms (v C : ℕ) : ∀ᶠ L in Params.large, L.v = v → ∀ H : Pattern L.v, H.IsHard (C + 30) L.m →
    ∀ w : H.edges → L.Dim L.R × Fin L.K → ℝ, (∀ e, l2Norm (w e) ≤ (L.ℓ : ℝ)⁻¹) → ∀ f, Tossable (L.m ^ C) f →
      |(unif _).ex fun y => f y * H.count (cellForms (m := L.m) w y)| ≤ 1 / (L.m : ℝ) ^ 25 := by
  filter_upwards [Params.eventually_tail_negligible v 203] with L negligible nodes H hard w short f test
  have := L.one_le_m
  have size : 16 * L.m ^ C + 10 ≤ L.m ^ (C + 30) :=
    le_trans (by omega) ((L.size_le C).trans (Nat.pow_le_pow_right L.m_pos (by omega)))
  -- A form has fewer than m²⁰³ coefficients, each at most 1. And the probability that a form exceeds 1 is negligible.
  have entries (e q) : |w e q| ≤ 1 := by grw [abs_apply_le_l2Norm (w e), short, Nat.cast_inv_le_one]
  have bounded (e) : ∑ q, |w e q| ≤ (L.m : ℝ) ^ 203 := by crude [entries]
  have rare : ((L.m : ℝ) ^ 203) ^ #H.edges * (unif _).pr (Overflows (m := L.m) w) ≤ 1 := by
    grw [pr_overflows_le (by positivity) short, negligible nodes H]
  calc _ ≤ 2 * (1 / (L.m : ℝ) ^ (C + 30)) := hard.on_forms test size (by positivity) bounded rare
    _ ≤ 2 * (1 / (L.m : ℝ) ^ 30) := by gcongr; omega
    _ ≤ _ := by crude

end PlantedClique.Pattern
