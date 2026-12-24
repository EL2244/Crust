import OneKey.OnePermutation.Penalty
import OneKey.OnePermutation.Success

/-!
# From a light forest to the ratio

The paper bounds the moments of the numbers of heavy trees at the end of the process. We use one potential instead, the
*risk* of a state. It has a term for the bias of the cipher queries that remain, and a term that reaches 1 before any tree
can become heavy. Finishing a query frees its share of the first term, and that share covers the bias of the query, the
completions that are not admissible, and the expected growth of both terms. By induction the ratio is at least one minus
the risk.
-/

noncomputable section
namespace OneKey.OnePermutation
open Equiv Finset

/-- The risk, in units of `1 / N`, that we set aside for each unit of load on a cipher query, when trees have size at most
`s`. The first summand is for the bias and the second for the penalties. The third only makes the constant large. -/
def rate (r s : ℕ) : ℝ :=
  (r + 1) ^ 2 * (4 * 2 ^ r) + 2 * r * 2 ^ r * ((2 * r * s + 1) * 2 ^ r * (2 * s) + r ^ 2 * s) + (8 * s + 3)

theorem le_rate (r s : ℕ) : 8 * s + 3 ≤ rate r s := le_add_of_nonneg_left (by positivity)

theorem rate_pos (r s : ℕ) : 0 < rate r s := lt_of_lt_of_le (by positivity) (le_rate r s)

/-- `B`, the total load that we expect, is well below both `N` and the load of one heavy tree. -/
structure Regime (r A N : ℕ) (base B : ℝ) : Prop where
  two_le : 2 ≤ base
  one_le : 1 ≤ B
  sparse : rate r (sizeBound r A) * B ≤ N
  moderate : rate r (sizeBound r A) * B ≤ base ^ (r + 1)

namespace State

variable {r A : ℕ} {X V L : Type} [Fintype X] [DecidableEq X] [DecidableEq L] {c : Rounds r X V} {E : Finset (X × X)}
  [Fintype L]

/-- An upper bound on what the ratio can still lose. -/
def risk (S : State c E L A) (base B : ℝ) : ℝ :=
  rate r (sizeBound r A) / Fintype.card X * S.remainingLoad base + max 0 (S.totalLoad base / B - 1)

variable {S : State c E L A} {base B : ℝ} {e : X × X} {l : List (X × X)} (regime : Regime r A (Fintype.card X) base B)
include regime

omit [Fintype L] in
theorem one_le_load (u : X) : 1 ≤ S.load base u := one_le_pow₀ (by linarith [regime.two_le])

theorem totalLoad_lt (safe : S.risk base B < 1) : S.totalLoad base < 2 * B := by
  have first : 0 ≤ rate r (sizeBound r A) / Fintype.card X * S.remainingLoad base :=
    mul_nonneg (div_nonneg (rate_pos _ _).le (Nat.cast_nonneg _))
      (sum_nonneg fun _ _ => zero_le_one.trans (one_le_load regime _))
  rw [← div_lt_iff₀ (by linarith [regime.one_le])]
  rw [risk] at safe
  linarith [le_max_right 0 (S.totalLoad base / B - 1)]

theorem light_of_risk_lt (safe : S.risk base B < 1) : S.Light := fun T => by
  have one : 1 ≤ base := by linarith [regime.two_le]
  by_contra! heavy
  have part : base ^ S.weight T - 1 ≤ S.totalLoad base :=
    single_le_sum (f := fun T => base ^ S.weight T - 1) (fun _ _ => sub_nonneg.2 (one_le_pow₀ one)) (mem_univ T)
  have three : 3 * B ≤ rate r (sizeBound r A) * B :=
    mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (by positivity)).trans (le_rate _ _)) (by linarith [regime.one_le])
  linarith [totalLoad_lt regime safe, pow_le_pow_right₀ one (show r + 1 ≤ _ from heavy), regime.moderate, regime.one_le]

theorem risk_next (h : S.Completion e l) (apart : (S.visited e l).Nodup) (light : S.Light) :
    (h.next apart).risk base B ≤ S.risk base B - rate r (sizeBound r A) / Fintype.card X * S.load base e.1 +
      (2 * r * sizeBound r A + 1) / B * S.load base e.1 * S.growth base (choices l) := by
  have one : 1 ≤ base := by linarith [regime.two_le]
  have hB : 0 < B := by linarith [regime.one_le]
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨e.1⟩)
  have added := mul_nonneg (zero_le_one.trans (S.one_le_load regime e.1)) (S.growth_nonneg one (choices l))
  have first := mul_le_mul_of_nonneg_left (h.remainingLoad_next apart light regime.two_le)
    (div_pos (rate_pos r (sizeBound r A)) hN).le
  have cheap := mul_le_mul_of_nonneg_right (b := rate r (sizeBound r A) / Fintype.card X) (c := 1 / B)
    ((div_le_div_iff₀ hN hB).2 (by linarith [regime.sparse]))
    (show (0 : ℝ) ≤ r * sizeBound r A * (2 * (S.load base e.1 * S.growth base (choices l))) by positivity)
  have second : max 0 ((h.next apart).totalLoad base / B - 1) ≤
      max 0 (S.totalLoad base / B - 1) + S.load base e.1 * S.growth base (choices l) / B := by
    have := div_le_div_of_nonneg_right (h.totalLoad_next apart one) hB.le
    rw [add_div] at this
    exact max_le (add_nonneg (le_max_left _ _) (div_nonneg added hB.le))
      (by linarith [le_max_right 0 (S.totalLoad base / B - 1)])
  simp only [risk, div_eq_mul_inv] at first cheap second ⊢
  linarith

/-- What we set aside for a query covers its bias and the average penalty of its completions. -/
theorem cost_add_penalty_le (safe : S.risk base B < 1) (he : e ∈ S.todo) :
    joinCost S.spare r e.1 e.2 + (Fintype.card X - #(E \ S.todo) : ℕ) * (routeSum c.link S.known e.1 r e.2 fun l =>
        S.penalty base ((2 * r * sizeBound r A + 1) / B * S.load base e.1) e.1 (choices l)) ≤
      rate r (sizeBound r A) / Fintype.card X * S.load base e.1 := by
  have : Nonempty X := ⟨e.1⟩
  have one : 1 ≤ base := by linarith [regime.two_le]
  have hB : 0 < B := by linarith [regime.one_le]
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have light := light_of_risk_lt regime safe
  have load := S.one_le_load regime e.1
  have load_pos : 0 < S.load base e.1 := by linarith
  have hY : ∑ u, (S.load base u - 1) ≤ sizeBound r A * (2 * B) :=
    (light.sum_load_le one).trans (mul_le_mul_of_nonneg_left (totalLoad_lt regime safe).le (Nat.cast_nonneg _))
  have large := mul_le_mul_of_nonneg_right (le_rate r (sizeBound r A)) hB.le
  have nonneg : (0 : ℝ) ≤ sizeBound r A * B := by positivity
  have cost := light.joinCost_le regime.two_le hY (by linarith [regime.sparse]) (by linarith [regime.moderate]) he
  have penalty := light.routeSum_penalty_le one hY (by linarith [regime.sparse])
    (price := (2 * r * sizeBound r A + 1) / B * S.load base e.1) (by positivity) he
  generalize sizeBound r A = s at *
  calc _ ≤ (r + 1) ^ 2 * (4 * 2 ^ r) * S.load base e.1 / Fintype.card X + Fintype.card X * (2 * r * 2 ^ r *
        ((2 * r * s + 1) / B * S.load base e.1 * 2 ^ r * (s * (2 * B)) + r ^ 2 * s * S.load base e.1) /
          Fintype.card X ^ 2) := by
        refine add_le_add cost ((mul_le_mul_of_nonneg_left (penalty.trans ?_) (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le _ _)) (by positivity)))
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (le_mul_of_one_le_right (by positivity) load)) (by positivity)) (by positivity)
    _ = (rate r s - (8 * s + 3)) / Fintype.card X * S.load base e.1 := by
        rw [rate]
        field_simp
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hN.le) load_pos.le

/-- **The ratio is at least one minus the risk.** -/
theorem one_sub_risk_le (S : State c E L A) : (1 - S.risk base B) * (unif (Perm X)).pr (Contains · S.known) ≤ S.success := by
  induction hn : #S.todo generalizing S with
  | zero =>
    have risk : 0 ≤ S.risk base B := by simp [risk, remainingLoad, card_eq_zero.1 hn]
    refine (mul_le_of_le_one_left (Law.pr_nonneg _ _) (by linarith)).trans ?_
    simp [success, card_eq_zero.1 hn, Contains]
  | succ n ih =>
    have hp := (unif (Perm X)).pr_nonneg (Contains · S.known)
    obtain hopeless | safe := le_or_gt 1 (S.risk base B)
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hp).trans (mul_nonneg (Nat.cast_nonneg _) (Law.pr_nonneg _ _))
    obtain ⟨e, he⟩ := card_pos.1 (show 0 < #S.todo by omega)
    have one : 1 ≤ base := by linarith [regime.two_le]
    have load_nonneg (u : X) := zero_le_one.trans (S.one_le_load regime u)
    have unit := div_nonneg (rate_pos r (sizeBound r A)).le (Fintype.card X).cast_nonneg
    have share : rate r (sizeBound r A) / Fintype.card X * S.load base e.1 ≤ S.risk base B :=
      le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (single_le_sum (fun f _ => load_nonneg f.1) he) unit)
        (le_max_left _ _)
    have share_nonneg := mul_nonneg unit (load_nonneg e.1)
    have covered := cost_add_penalty_le regime safe he
    refine le_trans (mul_le_mul_of_nonneg_right (by linarith) hp) (S.le_success he
      (keep := 1 - S.risk base B + rate r (sizeBound r A) / Fintype.card X * S.load base e.1) (by linarith) (by linarith)
      (fun l => S.penalty base ((2 * r * sizeBound r A + 1) / B * S.load base e.1) e.1 (choices l))
      (fun l revisits => ?_) fun l h apart => ?_)
    · rw [penalty, ite_eq_left (c := ¬((e.1 :: choices l).map S.treeOf).Nodup) revisits]
      exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg (div_nonneg (by positivity) (by linarith [regime.one_le]))
        (load_nonneg _)) (S.growth_nonneg one _))
    · refine le_trans (mul_le_mul_of_nonneg_right ?_ (Law.pr_nonneg _ _))
        (ih (h.next apart) ((card_erase_of_mem he).trans (by omega)))
      rw [penalty, ite_eq_right (c := ¬((e.1 :: choices l).map S.treeOf).Nodup) (not_not.2 apart)]
      linarith [risk_next regime h apart (light_of_risk_lt regime safe)]

/-- At the start the risk is `O(B / N)`. -/
theorem risk_le (light : S.Light) (total : S.totalLoad base ≤ B) (few : #S.todo ≤ B) :
    S.risk base B ≤ rate r (sizeBound r A) * (sizeBound r A + 1) * B / Fintype.card X := by
  have one : 1 ≤ base := by linarith [regime.two_le]
  have queries := S.queries.mono S.todo_subset
  have part : ∑ e ∈ S.todo, (S.load base e.1 - 1) ≤ ∑ u, (S.load base u - 1) := by
    rw [← sum_image (f := fun u => S.load base u - 1) queries.injOn_fst]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => sub_nonneg.2 (one_le_load regime u)
  have all := part.trans ((light.sum_load_le one).trans (mul_le_mul_of_nonneg_left total (Nat.cast_nonneg _)))
  rw [sum_sub_distrib, sum_const, nsmul_one] at all
  rw [risk, max_eq_left (sub_nonpos.2 ((div_le_one (by linarith [regime.one_le])).2 total)), add_zero, div_mul_eq_mul_div,
    mul_assoc, remainingLoad]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (rate_pos _ _).le) (Nat.cast_nonneg _)

end State
end OneKey.OnePermutation
