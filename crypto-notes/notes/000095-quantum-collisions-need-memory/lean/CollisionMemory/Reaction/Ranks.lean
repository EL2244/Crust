import CollisionMemory.Reaction.Component
import CollisionMemory.Clusters.Tiers

/-!
# From ranks to uniform functions (Lemma 6.17(a))

If a cluster lies in a higher tier than two positions, then joining it overwrites their values. In that case the second
difference of the dial is the second difference of a uniform function. This has constant probability, independently for
the pairs of a matching, so the slope sees a constant fraction of every reaction.
-/

noncomputable section
namespace CollisionMemory.Reaction
open Finset Function
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] {B : ℕ}

/-- The tier of a rank. -/
def tier (r : Rank Y B) : Fin (6 * B) := (rank.symm r).1

theorem lt_rank_of_tier_lt {r : Rank Y B} {l : Fin (6 * B)} (h : tier r < l) (y : Y) : r < rank (l, y) := by
  simpa [tier] using rank_lt_rank h (rank.symm r).2 y

omit [Fintype X] in
theorem joinDifference_values {V : Type} [AddCommGroup V] (p : X × X) (l : Fin (6 * B)) (y : Y) (g : (X → Y) → V)
    (r : X → Rank Y B) : joinDifference p (rank (l, y)) (fun r => g (values r)) r =
      if r p.1 < rank (l, y) ∧ r p.2 < rank (l, y) then secondDifference p y g (values r) else 0 := by
  have overwrite {j : X} {r : X → Rank Y B} (h : r j ≤ rank (l, y)) :
      values (raise j (rank (l, y)) r) = update (values r) j y := by
    ext i
    by_cases eq : i = j <;> simp [values, raise, eq, max_eq_right h]
  have stay {j : X} {r : X → Rank Y B} (h : rank (l, y) ≤ r j) : raise j (rank (l, y)) r = r := by
    rw [raise, max_eq_left h, update_eq_self]
  unfold joinDifference
  split_ifs with low
  · have second : raise p.1 (rank (l, y)) r p.2 ≤ rank (l, y) := by
      by_cases eq : p.2 = p.1
      · simp [raise, eq, low.1.le]
      · simp [raise, eq, low.2.le]
    simp only [overwrite second, overwrite low.1.le, overwrite low.2.le, secondDifference]
  · rcases not_and_or.1 low with high | high <;> rw [not_lt] at high
    · simp only [stay high]
      abel
    · have second : r p.2 ≤ raise p.1 (rank (l, y)) r p.2 := by by_cases eq : p.2 = p.1 <;> simp [raise, eq]
      simp only [stay high, stay (high.trans second)]
      abel

/-- A lower bound for the total rate of the clusters in the tier `l`. -/
def tierRate (l : Fin (6 * B)) : ℝ := if 5 * B ≤ l.val then 1 / (l.val + 1) else 0

theorem tierRate_nonneg (l : Fin (6 * B)) : 0 ≤ tierRate l := by unfold tierRate; split_ifs <;> positivity

variable (B) in
/-- The rate of the clusters that lie in a higher tier than two given positions. It tends to 11/72. -/
def visible : ℝ := ∑ l : Fin (6 * B), tierRate l * (l.val / (6 * B)) ^ 2

theorem visible_nonneg : 0 ≤ visible B := sum_nonneg fun l _ => mul_nonneg (tierRate_nonneg l) (sq_nonneg _)

theorem le_visible (hB : 1000 ≤ B) : 0.1527 ≤ visible B := by
  have large : (1000 : ℝ) ≤ B := by exact_mod_cast hB
  have pos : (0 : ℝ) < B := by linarith
  have gauss (n : ℕ) : ∑ l ∈ range n, ((l : ℝ) - 1) = n * (n - 3) / 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  calc _ ≤ (∑ l ∈ Ico (5 * B) (6 * B), ((l : ℝ) - 1)) / (6 * B) ^ 2 := by
        rw [sum_Ico_eq_sub _ (by omega), gauss, gauss, le_div_iff₀ (by positivity)]
        push_cast
        linarith [mul_le_mul_of_nonneg_left large pos.le]
    _ ≤ ∑ l ∈ range (6 * B), (if 5 * B ≤ l then 1 / (l + 1 : ℝ) else 0) * (l / (6 * B)) ^ 2 := by
        rw [sum_div, show Ico (5 * B) (6 * B) = (range (6 * B)).filter (5 * B ≤ ·) by ext; simp [and_comm], sum_filter]
        refine sum_le_sum fun l _ => ?_
        split_ifs
        · rw [div_pow, ← mul_div_assoc, one_div_mul_eq_div]
          exact div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity)).2 (by linarith)) (by positivity)
        · rw [zero_mul]
    _ = _ := sum_range _

variable [Nonempty Y] [NeZero B]

theorem tierRate_le (l : Fin (6 * B)) (y : Y) : tierRate l / Fintype.card Y ≤ (tiers Y B).rate (rank (l, y)) := by
  unfold tierRate
  split_ifs with high
  · rw [div_div]
    exact le_rate high y
  · rw [zero_div]
    exact (tiers Y B).rate_nonneg _

/-- The tiers are uniform, and independent of each other and of the values. -/
theorem ex_tiers_mem (s : Finset X) (allowed : X → Finset (Fin (6 * B))) (ψ : (X → Y) → ℝ) :
    (unif (X → Rank Y B)).ex (fun r => if ∀ j ∈ s, tier (r j) ∈ allowed j then ψ (values r) else 0) =
      (∏ j ∈ s, ((allowed j).card / (6 * B) : ℝ)) * (unif (X → Y)).ex ψ := by
  let join : (X → Fin (6 * B)) × (X → Y) ≃ (X → Rank Y B) :=
    ⟨fun z j => rank (z.1 j, z.2 j), fun r => (fun j => tier (r j), values r),
      fun z => Prod.ext (funext fun j => by simp [tier]) (funext fun j => by simp [values]), fun r => by simp [tier, values]⟩
  have each (j : X) : ((allowed j).card / (6 * B) : ℝ) = (unif (Fin (6 * B))).pr (· ∈ allowed j) := by
    rw [pr_unif_mem]
    simp
  have independent : (unif (X → Fin (6 * B))).pr (fun l => ∀ j ∈ s, l j ∈ allowed j) =
      ∏ j ∈ s, (unif (Fin (6 * B))).pr (· ∈ allowed j) := by
    rw [unif_fun]
    exact Law.pr_pi_forall_mem (fun _ : X => unif (Fin (6 * B))) s fun j l => l ∈ allowed j
  rw [prod_congr rfl fun j _ => each j, ← independent, Law.pr, ← Law.ex_mul_const]
  simp only [← Law.ex_const_mul]
  refine (ex_unif_equiv join.symm fun z => if ∀ j ∈ s, z.1 j ∈ allowed j then ψ z.2 else 0).trans
    ((ex_unif_pair _).trans (Law.ex_congr _ fun l => Law.ex_congr _ fun f => ?_))
  by_cases h : ∀ j ∈ s, l j ∈ allowed j
  · rw [ite_eq_left h, ite_eq_left h, one_mul]
  · rw [ite_eq_right h, ite_eq_right h, zero_mul]

/-- The induction over the pairs. The positions in `s` have been dealt with, and their tiers are below `top`. -/
theorem reaction_le_of_agree {π : List (X × X)} (matching : IsMatching π) (s : Finset X) (top : X → Fin (6 * B))
    (avoids : ∀ j ∈ s, Avoids j π) (v : (X → Rank Y B) → ℂ) (g : (X → Y) → ℂ)
    (agree : ∀ r, (∀ j ∈ s, tier (r j) < top j) → v r = g (values r)) :
    visible B ^ π.length * ((∏ j ∈ s, ((top j).val / (6 * B) : ℝ)) * reaction π g) ≤ clusterReaction (tiers Y B) π v := by
  induction π generalizing s top v g with
  | nil =>
    have independent := ex_tiers_mem s (fun j => Iio (top j)) fun f => ‖g f‖ ^ 2
    simp only [Fin.card_Iio] at independent
    rw [List.length_nil, pow_zero, one_mul, reaction, ← independent]
    refine Law.ex_mono _ fun r => ?_
    split_ifs with low
    · rw [agree r fun j mem => mem_Iio.1 (low j mem)]
    · exact sq_nonneg _
  | cons p π ih =>
    obtain ⟨ne, first, second, matching⟩ := matching
    have outside (j : X) (mem : j ∈ s) : j ≠ p.1 ∧ j ≠ p.2 := (avoids j mem p List.mem_cons_self).imp Ne.symm Ne.symm
    have step (l : Fin (6 * B)) (y : Y) : visible B ^ π.length * ((l.val / (6 * B)) ^ 2 *
        (∏ j ∈ s, ((top j).val / (6 * B) : ℝ)) * reaction π (secondDifference p y g)) ≤
        clusterReaction (tiers Y B) π (joinDifference p (rank (l, y)) v) := by
      have out₁ : p.1 ∉ s := fun mem => (outside _ mem).1 rfl
      have out₂ : p.2 ∉ s := fun mem => (outside _ mem).2 rfl
      refine le_trans (le_of_eq ?_) (ih matching (insert p.1 (insert p.2 s)) (fun j => if j ∈ s then top j else l) ?_ _
        (secondDifference p y g) fun r low => ?_)
      · rw [prod_insert (by simp [ne, out₁]), prod_insert out₂, ite_eq_right out₁, ite_eq_right out₂,
          prod_congr rfl fun j mem => congrArg (fun t : Fin (6 * B) => (t.val / (6 * B) : ℝ)) (ite_eq_left mem)]
        ring
      · simp only [forall_mem_insert]
        exact ⟨first, second, fun j mem q hq => avoids j mem q (List.mem_cons_of_mem _ hq)⟩
      · simp only [forall_mem_insert, ite_eq_right out₁, ite_eq_right out₂] at low
        have same (r' : X → Rank Y B) (h : ∀ j, j ≠ p.1 → j ≠ p.2 → r' j = r j) : v r' = g (values r') :=
          agree r' fun j mem => by simpa [h j (outside j mem).1 (outside j mem).2, mem] using low.2.2 j mem
        refine Eq.trans ?_ ((joinDifference_values p l y g r).trans
          (ite_eq_left ⟨lt_rank_of_tier_lt low.1 y, lt_rank_of_tier_lt low.2.1 y⟩))
        unfold joinDifference
        rw [same, same (raise p.1 _ r), same (raise p.2 _ r), same r] <;> intro j h₁ h₂ <;> simp [raise, h₁, h₂]
    rw [clusterReaction, ← rank.sum_comp, Fintype.sum_prod_type]
    refine le_trans (le_of_eq ?_) (sum_le_sum fun l _ => sum_le_sum fun y _ => mul_le_mul (tierRate_le l y) (step l y)
      (mul_nonneg (pow_nonneg visible_nonneg _) (mul_nonneg (mul_nonneg (sq_nonneg _)
        (prod_nonneg fun _ _ => by positivity)) (reaction_nonneg _ _))) ((tiers Y B).rate_nonneg _))
    rw [List.length_cons, pow_succ', mul_assoc]
    refine (sum_mul _ _ _).trans (sum_congr rfl fun l _ => ?_)
    simp only [reaction, ex_unif, sum_div, mul_sum]
    exact sum_congr rfl fun y _ => by ring

/-- **The dial sees a constant fraction of the reaction to each collision.** -/
theorem reaction_le_clusterReaction {π : List (X × X)} (matching : IsMatching π) (g : (X → Y) → ℂ) :
    visible B ^ π.length * reaction π g ≤ clusterReaction (tiers Y B) π fun r => g (values r) := by
  simpa using reaction_le_of_agree matching ∅ (fun _ => (0 : Fin (6 * B))) (by simp) _ g fun _ _ => rfl

end CollisionMemory.Reaction
