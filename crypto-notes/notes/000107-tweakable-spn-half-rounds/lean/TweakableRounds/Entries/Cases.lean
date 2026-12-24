import TweakableRounds.Entries.Gain
import TweakableRounds.Sampling.Bias

/-!
# The two cases of Lemma 7.3

The paper splits the paths by the highest round in which something happens. Here that is an induction on the rounds, which looks at
the highest round first.
-/

noncomputable section
namespace TweakableRounds
open Finset Function Equiv Setting History

variable {τ : Setting} {o : Outcome τ} {C : Constraint τ} {h : History o} {j : τ.ι} {i : ℕ} {v : τ.State}

/-! ## Case 1: a query with no prescribed state

The conditioning could help the gambler, by removing the blocked paths. But unless a path collides all the way, it is blocked with
probability at most 1 - `odds`, and that is what a bet loses. -/

namespace History

theorem back_le_walkChance (le : o.m j ≤ i) (hi : i < τ.r) (collides : v ∈ h.colliding j (i + 1)) :
    (h.back j i v).ex (h.walkChance j i) ≤ h.walkChance j (i + 1) v := by
  simpa [collides] using le_walkChance_succ (h := h) (pick := fun _ => v) le hi fun _ => .inl rfl

theorem Next.sum_blocked_le (next : h.Next j) (le : o.m j ≤ i) (hi : i ≤ τ.r) :
    ∑ v, (1 - h.unblocked j i v) ≤ τ.ε * τ.N ^ τ.w := by
  have total : ∑ v, h.unblocked j i v = freshCount (h.known (o.m j)) τ.w := by
    induction i, le using Nat.le_induction with
    | base => simp only [unblocked_self, sum_boole, freshCount]
    | succ i le ih => simp only [unblocked_succ le hi, sum_back, ih (by omega)]
  rw [sum_sub_distrib, total, sum_const, nsmul_eq_mul, card_univ, τ.card_state]
  linarith [next.le_freshCount le_rfl]

theorem Next.odds_le (next : h.Next j) (le : o.m j ≤ i) (hi : i ≤ τ.r) (hv : v ∈ h.possible j i) :
    τ.odds ≤ h.unblocked j i v + h.walkChance j i v := by
  induction i, le using Nat.le_induction generalizing v with
  | base =>
    refine τ.odds_le_one.trans ?_
    rw [unblocked_self]
    split_ifs with fresh
    · exact le_add_of_nonneg_right walkChance_nonneg
    · simpa [mem_colliding.2 ⟨hv, fresh⟩] using le_walkChance_self (h := h) (j := j) (pick := fun _ => v) fun _ => .inl rfl
  | succ i le ih =>
    rw [unblocked_succ le hi]
    by_cases fresh : Fresh (h.known (i + 1)) v
    · have blocked := (next.back_le_of_fresh le fresh (φ := fun v => 1 - h.unblocked j i v)
        fun _ => sub_nonneg.2 (Law.pr_le_one _ _)).trans
        (mul_le_mul_of_nonneg_left (next.sum_blocked_le le (by omega)) τ.θ_pos.le)
      have : τ.θ * (τ.ε * τ.N ^ τ.w) = 1 - τ.odds := by
        have := τ.one_sub_ε_pos.ne'
        have := (pow_pos τ.N_pos τ.w).ne'
        rw [θ, odds]
        field_simp
        ring
      rw [Law.ex_sub, Law.ex_const, this] at blocked
      exact le_add_of_le_of_nonneg (by linarith) walkChance_nonneg
    · refine le_trans ?_ (add_le_add le_rfl (back_le_walkChance le hi (mem_colliding.2 ⟨hv, fresh⟩)))
      rw [← Law.ex_add]
      exact Law.const_le_ex_support _ fun v' hv' => ih (by omega) (possible_of_mem_back hv hv')

end History

namespace Constraint

/-- By how much the mean gain on the unblocked paths exceeds their probability. -/
def excess (C : Constraint τ) (h : History o) (j : τ.ι) (i : ℕ) (v : τ.State) : ℝ :=
  max 0 (C.value h j (fun p => Fresh (h.known (o.m j)) (p (o.m j))) i v - h.unblocked j i v)

/-- A bound on the probability that a nearly uniform path comes to a prescribed output. -/
def stray (C : Constraint τ) : ℝ := τ.w * C.size / ((1 - τ.ε) * τ.N)

theorem stray_nonneg : 0 ≤ C.stray := div_nonneg (by positivity) (mul_pos τ.one_sub_ε_pos τ.N_pos).le

theorem excess_nonneg : 0 ≤ C.excess h j i v := le_max_left _ _

theorem excess_self : C.excess h j (o.m j) v = 0 := by simp [excess, value, gains, unblocked, Law.pr]

theorem excess_succ_le (le : o.m j ≤ i) (hi : i < τ.r) (none : C.bets h (i + 1) v = 0) :
    C.excess h j (i + 1) v ≤ (h.back j i v).ex (C.excess h j i) := by
  refine max_le (Law.ex_nonneg _ _ fun _ => excess_nonneg) ?_
  rw [value_succ (E' := fun p => Fresh (h.known (o.m j)) (p (o.m j))) le hi fun p p' _ same => by rw [same _ le],
    unblocked_succ le hi, ← Law.ex_sub]
  exact Law.ex_mono _ fun v' => le_max_of_le_right (sub_le_sub_right (mul_le_of_le_one_left value_nonneg (gain_le_one none)) _)

namespace Consistent

/-- From a uniform state, there is an excess only if the path comes to a prescribed output. -/
theorem ex_excess_le (consistent : C.Consistent h) (next : h.Next j) (le : o.m j ≤ i) (hi : i ≤ τ.r) :
    (unif τ.State).ex (C.excess h j i) ≤ ∑ k ∈ Icc 1 i, τ.w * (#(C.Z k) / τ.N : ℝ) := by
  induction i, le using Nat.le_induction with
  | base =>
    exact Law.ex_le_const _ fun _ => excess_self.trans_le (by positivity)
  | succ i le ih =>
    rw [sum_Icc_succ_top (by omega)]
    refine le_trans ?_ (add_le_add (ih (by omega)) (pr_unif_hits_le (w := τ.w) (C.Z (i + 1))))
    rw [ex_unif _ (C.excess h j i), ← sum_back (h := h) (j := j) (i := i), ← ex_unif, Law.pr_eq, ← Law.ex_add]
    refine Law.ex_mono _ fun v => ?_
    split_ifs with hits
    · exact le_add_of_nonneg_of_le (Law.ex_nonneg _ _ fun _ => excess_nonneg)
        (max_le zero_le_one ((sub_le_self _ (Law.pr_nonneg _ _)).trans (consistent.value_le_one next (by omega) hi)))
    · refine (excess_succ_le le hi (card_eq_zero.2 (eq_empty_of_forall_notMem fun b hb => ?_))).trans (add_zero _).ge
      obtain ⟨a, rfl⟩ := mem_blocks.1 (mem_sdiff.1 (mem_inter.1 hb).1).1
      exact hits ⟨a, (mem_inter.1 hb).2⟩

/-- **Case 1.** -/
theorem excess_le (consistent : C.Consistent h) (next : h.Next j) (le : o.m j ≤ i) (hi : i ≤ τ.r) (hv : v ∈ h.possible j i) :
    C.excess h j i v ≤ h.walkChance j i v + C.stray := by
  induction i, le using Nat.le_induction generalizing v with
  | base => exact excess_self.trans_le (add_nonneg walkChance_nonneg stray_nonneg)
  | succ i le ih =>
    by_cases bet : C.bets h (i + 1) v ≠ 0
    · -- The loss on the bet makes up for the blocked paths.
      refine le_add_of_le_of_nonneg (max_le walkChance_nonneg (sub_le_iff_le_add'.2 ?_)) stray_nonneg
      exact (consistent.value_le_odds next le hi bet).trans (next.odds_le (by omega) hi hv)
    refine (excess_succ_le le hi (not_not.1 bet)).trans ?_
    by_cases fresh : Fresh (h.known (i + 1)) v
    · -- The rest of the path is nearly uniform.
      have rare := (consistent.ex_excess_le next le (by omega)).trans (sum_le_sum_of_subset_of_nonneg (t := Icc 1 τ.r)
        (Icc_subset_Icc_right (by omega)) fun _ _ _ => by positivity)
      rw [ex_unif, τ.card_state, div_le_iff₀ (pow_pos τ.N_pos _), ← mul_sum, ← sum_div, ← Nat.cast_sum, ← size] at rare
      refine le_add_of_nonneg_of_le walkChance_nonneg ((next.back_le_of_fresh le fresh fun _ => excess_nonneg).trans
        ((mul_le_mul_of_nonneg_left rare τ.θ_pos.le).trans_eq ?_))
      have := τ.one_sub_ε_pos.ne'
      have := τ.N_pos.ne'
      rw [θ, stray]
      field_simp
    · -- The path is still a colliding walk.
      refine le_trans ?_ (add_le_add (back_le_walkChance le hi (mem_colliding.2 ⟨hv, fresh⟩)) le_rfl)
      rw [← (h.back j i v).ex_const C.stray, ← Law.ex_add]
      exact Law.ex_mono_support _ fun v' hv' => ih (by omega) (possible_of_mem_back hv hv')

/-! ## Case 2: a query that is to have the state `z` in round `s` -/

variable {s : ℕ} {z : τ.State}

private theorem odds_pow_mul_le {a : ℝ} (nonneg : 0 ≤ a) (n : ℕ) : τ.odds ^ n * a ≤ a :=
  mul_le_of_le_one_left nonneg (pow_le_one₀ τ.odds_nonneg τ.odds_le_one)

theorem sum_value_le (consistent : C.Consistent h) (next : h.Next j) (hs : o.m j ≤ s) (le : s ≤ i) (hi : i ≤ τ.r) :
    ∑ v, C.value h j (· s = z) i v ≤ 1 := by
  induction i, le using Nat.le_induction with
  | base =>
    rw [sum_eq_single z (fun v _ ne => value_eq_zero fun p e => e ▸ ne) (by simp)]
    exact consistent.value_le_one next hs hi
  | succ i le ih =>
    obtain ⟨σ, bound⟩ := consistent.ex_gain_le next (hs.trans le) hi
    refine le_trans (sum_le_sum fun v _ => ?_) ((Law.ex_sum (extension (h.known (i + 1) ∪ C.Z (i + 1)) σ) _ _).ge.trans
      (Law.ex_le_const _ fun π => (Equiv.sum_comp (o.undo j i π) _).trans_le (ih (by omega))))
    rw [value_succ (E' := (· s = z)) (hs.trans le) hi fun p p' _ same => by rw [same _ le]]
    exact (bound v _ fun _ => value_nonneg).trans (odds_pow_mul_le (Law.ex_nonneg _ _ fun _ => value_nonneg) _)

/-- **Case 2.** After a round in which it meets no known or prescribed entry, the path is nearly uniform. -/
theorem value_state_le (consistent : C.Consistent h) (small : C.Small) (next : h.Next j) (hs : o.m j ≤ s) (hi : i ≤ τ.r) :
    C.value h j (fun p => p s = z ∧ ∃ k, s < k ∧ k ≤ i ∧ Fresh (h.known k ∪ C.Z k) (p k)) i v ≤
      1 / ((1 - 2 * τ.ε) * τ.N ^ τ.w) := by
  have pos := mul_pos τ.one_sub_two_ε_pos (pow_pos τ.N_pos τ.w)
  induction i generalizing v with
  | zero => exact (value_eq_zero fun _ _ ⟨_, k, _, _, _⟩ => by omega).trans_le (one_div_pos.2 pos).le
  | succ i ih =>
    rcases lt_or_ge i s with lt | le
    · exact (value_eq_zero fun _ _ ⟨_, k, _, _, _⟩ => by omega).trans_le (one_div_pos.2 pos).le
    obtain ⟨σ, bound⟩ := consistent.ex_gain_le next (hs.trans le) hi
    have bound (E) := (bound v (C.value h j E i) fun _ => value_nonneg).trans
      (odds_pow_mul_le (Law.ex_nonneg _ _ fun _ => value_nonneg) _)
    by_cases fresh : Fresh (h.known (i + 1) ∪ C.Z (i + 1)) v
    · rw [value_succ (E' := (· s = z)) (hs.trans le) hi fun p p' top same => by
        rw [same _ le, and_iff_left ⟨i + 1, by omega, le_rfl, top ▸ fresh⟩], le_div_iff₀' pos]
      have many := τ.le_freshCount (K := h.known (i + 1) ∪ C.Z (i + 1)) 2 (by
        have := next.room (i := i + 1) (by omega)
        have := small.card_le (i + 1)
        have := card_union_le (h.known (i + 1)) (C.Z (i + 1))
        omega)
      refine (mul_le_mul (by simpa using many) (bound _) (Law.ex_nonneg _ _ fun _ => mul_nonneg gain_nonneg value_nonneg)
        (Nat.cast_nonneg (freshCount (h.known (i + 1) ∪ C.Z (i + 1)) τ.w))).trans ?_
      exact (fresh.freshCount_mul_ex_le σ (φ := fun u => C.value h j (· s = z) i ((o.T i (τ.t j)).symm u))
        fun _ => value_nonneg).trans ((Equiv.sum_comp _ _).trans_le (consistent.sum_value_le next hs le (by omega)))
    · rw [value_succ (E' := fun p => p s = z ∧ ∃ k, s < k ∧ k ≤ i ∧ Fresh (h.known k ∪ C.Z k) (p k)) (hs.trans le) hi]
      · exact (bound _).trans (Law.ex_le_const _ fun _ => ih (by omega))
      refine fun p p' top same => and_congr (by rw [same _ le]) (exists_congr fun k => ?_)
      rcases lt_trichotomy k (i + 1) with lt | rfl | gt
      · simp [same k (by omega), lt.le, Nat.le_of_lt_succ lt]
      · simp [top, fresh]
      · simp [not_le.2 gt, show ¬k ≤ i by omega]

end Consistent
end Constraint
end TweakableRounds
