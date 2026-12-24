import TweakableRounds.Sampling.Path

/-!
# Each round shrinks the bias (Section 6.3)

The probability that the join of `j` is blocked differs from that of a uniform state only because of walks that collide in every
round. The paper pushes the bias of the distribution from the ciphertext towards the join. We do the transposed calculation, which
pulls the probability of not being blocked from the join towards the ciphertext.

The paper's weight Bⱼ of all colliding walks becomes the probability that there is one, when each round offers one uniform state to
restart from, divided by a power of 1 - ε.
-/

noncomputable section
namespace TweakableRounds.History
open Finset Function Equiv Setting

variable {τ : Setting} {o : Outcome τ} (h : History o)

/-- The probability that there is a colliding walk from the state `v` in round `i`. -/
def walkChance (j : τ.ι) (i : ℕ) (v : τ.State) : ℝ :=
  τ.restarts.ex fun ω => h.fill.pr fun S => ∃ walk, h.CollidingWalk j S ω i v walk

/-- The error of query `j`, which stands for Bⱼ/(1 - ε). -/
def error (j : τ.ι) : ℝ := h.walkChance j τ.r (o.last j) / (1 - τ.ε) ^ (τ.r + 1)

/-- The probability that a uniform possible state does not block the join. -/
def fair (j : τ.ι) : ℝ := freshCount (h.known (o.m j)) τ.w / #(h.possible j (o.m j))

/-- The fraction by which a path from the state `v` in round `i` does better than that. -/
def bias (j : τ.ι) (i : ℕ) (v : τ.State) : ℝ := h.unblocked j i v / h.fair j - 1

variable {h} {j : τ.ι} {i : ℕ} {v : τ.State}

theorem walkChance_nonneg : 0 ≤ h.walkChance j i v := Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _
theorem error_nonneg : 0 ≤ h.error j := div_nonneg walkChance_nonneg (pow_pos τ.one_sub_ε_pos _).le

/-! ## The possible states -/

theorem mem_possible : v ∈ h.possible j i ↔ ∀ ℓ ∈ h.done, τ.t ℓ = τ.t j → v ≠ h.state ℓ i := by
  simp [possible, @eq_comm _ (τ.t j)]

theorem mem_colliding : v ∈ h.colliding j i ↔ v ∈ h.possible j i ∧ ¬Fresh (h.known i) v := mem_filter

theorem filter_fresh : {v ∈ h.possible j i | Fresh (h.known i) v} = ({v | Fresh (h.known i) v} : Finset τ.State) := by
  ext v
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp, mem_possible]
  rintro fresh ℓ hℓ - rfl
  exact fresh.2 ⟨0, τ.one_le_w⟩ (output_mem_used (mem_union_right _ hℓ) _)

theorem undo_mem_possible {π : Perm τ.X} (hπ : π ∈ (extension (h.known (i + 1)) (h.S (i + 1))).support) :
    o.undo j i π v ∈ h.possible j i ↔ v ∈ h.possible j (i + 1) := by
  simp only [mem_possible]
  refine forall₂_congr fun ℓ hℓ => imp_congr_right fun tweak => not_congr ?_
  have : h.state ℓ (i + 1) = (blockwise π * o.T i (τ.t ℓ) : Perm τ.State) (h.state ℓ i) := funext fun a =>
    ((mem_support_extension.1 hπ).apply_eq (output_mem_used (i := i + 1) (mem_union_right _ hℓ) a)).symm
  rw [this, tweak, Outcome.undo, symm_apply_eq]

theorem possible_of_mem_back (hv : v ∈ h.possible j (i + 1)) {v' : τ.State} (hv' : v' ∈ (h.back j i v).support) :
    v' ∈ h.possible j i := by
  obtain ⟨π, hπ, rfl⟩ := Law.mem_support_map.1 hv'
  exact (undo_mem_possible hπ).2 hv

/-- The transitions are doubly stochastic on the possible states, too. -/
theorem sum_possible_back (φ : τ.State → ℝ) : ∑ v ∈ h.possible j (i + 1), (h.back j i v).ex φ = ∑ v ∈ h.possible j i, φ v := by
  simp only [back, Law.ex_map, ← Law.ex_sum]
  refine (Law.ex_congr_support _ fun π hπ => ?_).trans (Law.ex_const _ _)
  exact sum_equiv (o.undo j i π) (fun _ => (undo_mem_possible hπ).symm) fun _ _ => rfl

theorem Next.last_mem_possible (next : h.Next j) : o.last j ∈ h.possible j τ.r := mem_possible.2 fun ℓ hℓ tweak e => by
  have joins := next.valid.joins ℓ hℓ
  rw [Joins, tweak, ← state, ← e, apply_symm_apply] at joins
  exact next.not_done (τ.ciphertexts_distinct (Prod.ext tweak joins.symm) ▸ hℓ)

theorem freshCount_le_card_possible : (freshCount (h.known i) τ.w : ℝ) ≤ #(h.possible j i) := by
  rw [freshCount, ← filter_fresh (j := j)]
  exact Nat.cast_le.2 (card_filter_le _ _)

theorem Next.le_fair (next : h.Next j) : 1 - τ.ε ≤ h.fair j := by
  rw [fair, le_div_iff₀ ((next.freshCount_pos le_rfl).trans_le freshCount_le_card_possible)]
  exact (mul_le_mul_of_nonneg_left ((Nat.cast_le.2 (card_le_univ _)).trans_eq τ.card_state) τ.one_sub_ε_pos.le).trans
    (next.le_freshCount le_rfl)

/-! ## Building colliding walks

The walk is at `v`, the round offers the state `z`, and `pick z` is the one of the two from which the walk goes on. -/

theorem le_walkChance_self {pick : τ.State → τ.State} (choice : ∀ z, pick z = v ∨ pick z = z) :
    ((unif τ.State).ex fun z => if pick z ∈ h.colliding j (o.m j) then 1 else 0) ≤ h.walkChance j (o.m j) v := by
  rw [walkChance, restarts, ex_independent_update (i := (j, o.m j)) (by simp [o.one_le_m, o.m_le])]
  refine Law.ex_mono _ fun z => Law.const_le_ex _ fun ω => ?_
  split_ifs with collides
  · exact (Law.pr_eq_one _ fun S => ⟨fun _ => pick z, fun i ge le => by rwa [le_antisymm le ge], by simpa using choice z,
      fun i _ _ => by omega⟩).ge
  · exact Law.pr_nonneg _ _

theorem le_walkChance_succ (le : o.m j ≤ i) (hi : i < τ.r) {pick : τ.State → τ.State} (choice : ∀ z, pick z = v ∨ pick z = z) :
    ((unif τ.State).ex fun z => if pick z ∈ h.colliding j (i + 1) then (h.back j i (pick z)).ex (h.walkChance j i) else 0) ≤
      h.walkChance j (i + 1) v := by
  have round : i + 1 ∈ Icc 1 τ.r := mem_Icc.2 ⟨by omega, hi⟩
  rw [walkChance, restarts, ex_independent_update (i := (j, i + 1)) (mem_product.2 ⟨mem_univ j, round⟩)]
  refine Law.ex_mono _ fun z => ?_
  split_ifs with collides
  swap
  · exact Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _
  conv_rhs => enter [2, ω]; rw [fill, Setting.fill, pr_independent_update round]
  rw [Law.ex_comm]
  refine Law.ex_mono (extension _ _) fun π => Law.ex_mono τ.restarts fun ω => Law.pr_mono _ fun S ⟨rest, walk⟩ => ?_
  refine ⟨update rest (i + 1) (pick z), fun k ge le => ?_, by simpa using choice z, fun k ge lt => ?_⟩
  · by_cases e : k = i + 1
    · simpa [e] using collides
    · simpa [update_of_ne e] using walk.collides k ge (by omega)
  · by_cases e : k = i
    · simpa [e, update_apply, Outcome.undo_apply] using walk.start
    · simpa [e, update_apply, lt.ne] using walk.step k ge (by omega)

/-! ## The bias -/

namespace Next

/-- The biases sum to zero: equation (6.3). -/
theorem sum_bias (next : h.Next j) (le : o.m j ≤ i) (hi : i ≤ τ.r) : ∑ v ∈ h.possible j i, h.bias j i v = 0 := by
  induction i, le using Nat.le_induction with
  | base =>
    simp only [bias, unblocked_self, sum_sub_distrib, ← sum_div, sum_boole, filter_fresh, sum_const, nsmul_eq_mul, mul_one]
    rw [← freshCount, fair, div_div_cancel₀ (next.freshCount_pos le_rfl).ne', sub_self]
  | succ i le ih =>
    rw [← ih (by omega), ← sum_possible_back (h.bias j i)]
    refine sum_congr rfl fun v _ => ?_
    unfold bias
    rw [unblocked_succ le hi, Law.ex_sub, Law.ex_div_const, Law.ex_const]

/-- If a function sums to zero and treats all fresh states alike, then its value on the fresh states is bounded by its total on the
colliding states, spread flat. That is the same as restarting from a uniform state whenever this state collides. -/
theorem abs_le_restart (next : h.Next j) (le : o.m j ≤ i) {g b : τ.State → ℝ} (total : ∑ v ∈ h.possible j i, g v = 0)
    (flat : ∀ v v', Fresh (h.known i) v → Fresh (h.known i) v' → g v' = g v) (bound : ∀ v ∈ h.colliding j i, |g v| ≤ b v)
    (hv : v ∈ h.possible j i) :
    ∃ pick : τ.State → τ.State, (∀ z, pick z = v ∨ pick z = z) ∧
      (1 - τ.ε) * |g v| ≤ (unif τ.State).ex fun z => if pick z ∈ h.colliding j i then b (pick z) else 0 := by
  by_cases fresh : Fresh (h.known i) v
  · refine ⟨fun z => z, fun _ => .inr rfl, ?_⟩
    rw [← sum_filter_add_sum_filter_not _ (Fresh (h.known i)),
      sum_congr filter_fresh fun v' hv' => flat v v' fresh (mem_filter.1 hv').2,
      sum_const, nsmul_eq_mul, ← freshCount, ← colliding] at total
    rw [ex_unif, τ.card_state, le_div_iff₀ (pow_pos τ.N_pos _), sum_ite_mem, univ_inter, mul_right_comm]
    calc _ ≤ freshCount (h.known i) τ.w * |g v| := mul_le_mul_of_nonneg_right (next.le_freshCount le) (abs_nonneg _)
      _ = |∑ z ∈ h.colliding j i, g z| := by rw [eq_neg_of_add_eq_zero_right total, abs_neg, abs_mul, Nat.abs_cast]
      _ ≤ _ := (abs_sum_le_sum_abs _ _).trans (sum_le_sum bound)
  · have collides := mem_colliding.2 ⟨hv, fresh⟩
    refine ⟨fun _ => v, fun _ => .inl rfl, ?_⟩
    rw [Law.ex_const, ite_eq_left collides]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ τ.ε_nonneg)).trans (bound v collides)

/-- The bias is at most the weight of the colliding walks. -/
theorem abs_bias_le (next : h.Next j) (le : o.m j ≤ i) (hi : i ≤ τ.r) (hv : v ∈ h.possible j i) :
    (1 - τ.ε) ^ (i - o.m j + 1) * |h.bias j i v| ≤ h.walkChance j i v := by
  induction i, le using Nat.le_induction generalizing v with
  | base =>
    obtain ⟨pick, choice, bound⟩ := next.abs_le_restart (b := fun _ => 1) le_rfl (next.sum_bias le_rfl hi)
      (fun v v' fresh fresh' => by simp [bias, unblocked_self, fresh, fresh'])
      (fun v hv => by simp [bias, unblocked_self, (mem_colliding.1 hv).2]) hv
    simpa using bound.trans (le_walkChance_self choice)
  | succ i le ih =>
    have pos := pow_pos τ.one_sub_ε_pos (i - o.m j + 1)
    have mean (v) : (1 - τ.ε) ^ (i - o.m j + 1) * h.bias j (i + 1) v =
        (h.back j i v).ex fun v' => (1 - τ.ε) ^ (i - o.m j + 1) * h.bias j i v' := by
      unfold bias
      rw [unblocked_succ le hi, Law.ex_const_mul, Law.ex_sub, Law.ex_div_const, Law.ex_const]
    obtain ⟨pick, choice, bound⟩ := next.abs_le_restart (g := fun v => (1 - τ.ε) ^ (i - o.m j + 1) * h.bias j (i + 1) v)
      (b := fun v => (h.back j i v).ex (h.walkChance j i)) (le.trans i.le_succ)
      (by rw [← mul_sum, next.sum_bias (by omega) hi, mul_zero])
      (fun v v' fresh fresh' => by
        rw [mean, mean]
        exact fresh'.ex_extension_eq fresh _ fun u => (1 - τ.ε) ^ (i - o.m j + 1) * h.bias j i ((o.T i (τ.t j)).symm u))
      (fun v hv => by
        rw [mean]
        refine (Law.abs_ex_le _ _).trans (Law.ex_mono_support _ fun v' hv' => ?_)
        rw [abs_mul, abs_of_pos pos]
        exact ih (by omega) (possible_of_mem_back (mem_colliding.1 hv).1 hv')) hv
    rw [Nat.sub_add_comm le, pow_succ', mul_assoc]
    rw [abs_mul, abs_of_pos pos] at bound
    exact bound.trans (le_walkChance_succ le hi choice)

/-- **Lemma 6.4.** The factor Rⱼ = φⱼ / `fair` that query `j` contributes to the ratio is at least one minus its error. -/
theorem one_sub_error_le (next : h.Next j) : (1 - h.error j) * h.fair j ≤ h.φ j := by
  have small : |h.bias j τ.r (o.last j)| ≤ h.error j := by
    rw [error, le_div_iff₀' (pow_pos τ.one_sub_ε_pos _)]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) (next.abs_bias_le (o.m_le j) le_rfl next.last_mem_possible)
    exact pow_le_pow_of_le_one τ.one_sub_ε_pos.le (sub_le_self _ τ.ε_nonneg) (by omega)
  rw [bias] at small
  rw [← le_div_iff₀ (τ.one_sub_ε_pos.trans_le next.le_fair)]
  linarith [(abs_le.1 small).1]

end Next
end TweakableRounds.History
