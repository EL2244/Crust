import Shared.Complexity.Definitions.RandomRestriction
import Shared.Complexity.Boolean.SwitchingWeights
import Shared.Complexity.Boolean.GateSets
import Shared.Probability.Basic

/-! # Random restrictions and Håstad's switching lemma -/

noncomputable section

namespace Complexity

open Function Finset

variable {ι κ : Type} [Fintype ι] {p q : ℝ}

theorem ex_restrictionCell (h0 : 0 ≤ p) (h1 : p ≤ 1) (φ : Option Bool → ℝ) :
    (restrictionCell p).ex φ = p * φ none + (1 - p) * ((φ (some false) + φ (some true)) / 2) := by
  simp only [restrictionCell, Law.ex_bind, Law.ex_map, ex_coin h0 h1, ex_unif_bool, ite_true, Bool.false_eq_true, ite_false]
  ring

/-- Two random restrictions in a row are one. -/
theorem randomRestriction_mul (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    randomRestriction ι (p * q) = (randomRestriction ι p).bind fun ρ => (randomRestriction ι q).map ρ.andThen := by
  have cell : restrictionCell (p * q) = (restrictionCell p).bind fun a => (restrictionCell q).map a.or := Law.ext' fun φ => by
    simp only [Law.ex_bind, Law.ex_map, ex_restrictionCell hp0 hp1, ex_restrictionCell hq0 hq1,
      ex_restrictionCell (mul_nonneg hp0 hq0) (by nlinarith), Option.none_or, Option.some_or]
    ring
  simp only [randomRestriction, cell, Law.pi_bind, Law.pi_map]
  rfl

/-- A random restriction is a random set of free variables and a uniform string for the others. -/
theorem randomRestriction_eq_bind [DecidableEq ι] (p : ℝ) : randomRestriction ι p =
    (randomSubset ι p).bind fun J => (unif (ι → Bool)).map fun z i => if i ∈ J then none else some (z i) := by
  simp only [randomRestriction, restrictionCell, Law.pi_bind, Law.pi_map, randomSubset, Law.map_bind, unif_fun, Law.iid,
    mem_filter, mem_univ, true_and]

theorem Switching.rarelyFree_mass [DecidableEq ι] (h0 : 0 ≤ p) (h1 : p < 1) :
    Switching.RarelyFree (2 * p / (1 - p)) (randomRestriction ι p).mass := by
  refine ⟨Law.mass_nonneg _, fun ρ i b free => le_of_eq ?_⟩
  have pos := sub_pos.2 h1
  simp only [randomRestriction, Law.mass_pi]
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ _ (mem_univ i), ← mul_assoc]
  refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)])
  rw [update_self, free]
  cases b <;> simp [Law.mass, Law.pr, ex_restrictionCell h0 h1.le] <;> field_simp

private theorem pow_le_quadratic {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (small : r * n ≤ 2 / 3) :
    (1 + r) ^ n ≤ 1 + r * n + 3 / 4 * (r * n) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at small ⊢
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have le : r * n ≤ 2 / 3 := by nlinarith
    have := mul_le_mul_of_nonneg_right (ih le) (by linarith : 0 ≤ 1 + r)
    have := mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ r ^ 2 * n)
    rw [pow_succ]
    nlinarith [sq_nonneg r]

/-- **Håstad's switching lemma.** Under a random restriction, a DNF of width `w` needs a decision tree of depth `t + 1` or
more with probability at most `(5 p w) ^ (t + 1)`. -/
theorem switching_lemma (h0 : 0 ≤ p) {F : DNF ι} {w : ℕ} (width : F.WidthAtMost w) (t : ℕ) :
    ((randomRestriction ι p).pr fun ρ => ¬HasDecisionTree (fun x => F.eval (ρ.fill x)) t) ≤ (5 * p * w) ^ (t + 1) := by
  classical
  rcases w.eq_zero_or_pos with rfl | pos
  · refine (Law.pr_eq_zero _ fun ρ deep => deep ((HasDecisionTree.const (F.eval fun _ => false)).congr fun x => ?_)).trans_le
      (by positivity)
    rw [DNF.eval, DNF.eval, Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    exact exists_congr fun T => and_congr_right fun hT => by simp [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (width T hT))]
  rcases le_or_gt 1 (5 * p * w) with large | small
  · exact (Law.pr_le_one _ _).trans (one_le_pow₀ large)
  have hw : (1 : ℝ) ≤ w := by exact_mod_cast pos
  have hp : 0 < 1 - p := by nlinarith
  obtain ⟨r, hr, eq⟩ : ∃ r : ℝ, 0 ≤ r ∧ r * (5 * w * (1 - p)) = 2 :=
    ⟨2 / (5 * w * (1 - p)), by positivity, div_mul_cancel₀ _ (by positivity)⟩
  have golden : (1 + r) ^ w ≤ 8 / 5 := by
    rcases (by omega : w = 1 ∨ 2 ≤ w) with rfl | two
    · push_cast at eq small
      nlinarith
    · have two : (2 : ℝ) ≤ w := by exact_mod_cast two
      have nonneg : 0 ≤ r * w := by positivity
      have := mul_le_mul_of_nonneg_left (by nlinarith : p ≤ 1 / 10) nonneg
      have le : r * w ≤ 4 / 9 := by linarith
      exact (pow_le_quadratic hr w (by linarith)).trans (by generalize r * w = u at le nonneg; nlinarith)
  have rare := Switching.rarelyFree_mass (ι := ι) h0 (sub_pos.1 hp)
  rw [show 2 * p / (1 - p) = r * (5 * p * w) from (div_eq_iff hp.ne').2 (by linear_combination -p * eq)] at rare
  have pr (E) : Switching.weight (randomRestriction ι p).mass E = (randomRestriction ι p).pr E := by
    rw [Law.pr, Law.ex_eq_sum_mass]
    exact sum_congr rfl fun ρ _ => by simp [Switching.keep]
  simpa only [pr, true_and, Law.pr_true, mul_one] using Switching.tail_dnf hr (by positivity) golden F width _ rare t

/-- The switching lemma for an AND or an OR of decision trees. This covers CNFs. -/
theorem switching_gate (h0 : 0 ≤ p) {g : Gate} (hg : GateSet.andOr g) {u : Fin g.arity → (ι → Bool) → Bool} {w : ℕ}
    (hu : ∀ a, HasDecisionTree (u a) w) (t : ℕ) :
    ((randomRestriction ι p).pr fun ρ => ¬HasDecisionTree (fun x => g.fn fun a => u a (ρ.fill x)) t) ≤ (5 * p * w) ^ (t + 1) := by
  obtain ⟨s, b, eq⟩ := GateSet.andOr_iff.1 hg
  choose F width _ eval using fun a => ((hu a).map (· != s a)).exists_dnf
  have narrow : DNF.WidthAtMost ((List.finRange g.arity).flatMap F) w := fun T hT =>
    let ⟨a, _, mem⟩ := List.mem_flatMap.1 hT
    width a T mem
  refine le_trans (Law.pr_mono _ ?_) (switching_lemma h0 narrow t)
  refine fun ρ deep h => deep ((h.map fun v => b ^^ !v).congr fun x => ?_)
  simp only [DNF.eval] at eval
  simp only [eq, DNF.eval, List.any_flatMap, eval]
  exact congrArg _ (Bool.eq_iff_iff.2 (by simp))

variable {F : (ι → Bool) → κ → Bool} {s d t : ℕ}

/-- The switching lemma, level by level. The restriction for the level `h` has the parameter `p h`, and turns the gates of
that level from ANDs and ORs of trees of depth `w h` into trees of depth `w (h + 1)`. -/
theorem MapInSizeDepth.switching_levels (hF : MapInSizeDepth .andOr F s d) {p : ℕ → ℝ} {w : ℕ → ℕ} {ε : ℝ}
    (h0 : ∀ h, 0 ≤ p h) (h1 : ∀ h, p h ≤ 1) (pos : ∀ h, 1 ≤ w h) (mono : ∀ h, w h ≤ w (h + 1))
    (error : ∀ h, (5 * p h * w h) ^ (w (h + 1) + 1) ≤ ε) :
    ((randomRestriction ι (∏ h ∈ range d, p h)).pr fun ρ => ∃ k, ¬HasDecisionTree (fun x => F (ρ.fill x) k) (w d)) ≤ s * ε := by
  classical
  obtain ⟨C, kinds, size, depth, rfl⟩ := hF
  obtain ⟨level, lt, below⟩ := Circuit.depthAtMost_iff.1 depth
  have hε : 0 ≤ ε := le_trans (by have := h0 0; positivity) (error 0)
  let Good (h : ℕ) (ρ : Restriction ι) : Prop := ∀ j, level j < h → HasDecisionTree (fun x => C.value (ρ.fill x) j) (w h)
  have wire {h ρ} (good : Good h ρ) (v : Source ι C.size) (low : ∀ j, v = .gate j → level j < h) :
      HasDecisionTree (fun x => C.wire (ρ.fill x) v) (w h) := by
    rcases v with i | b | j
    exacts [((HasDecisionTree.input i).restrict ρ).mono (pos h), .const b, good j (low j rfl)]
  have key (h : ℕ) : ((randomRestriction ι (∏ h ∈ range h, p h)).pr fun ρ => ¬Good h ρ) ≤ ∑ j, if level j < h then ε else 0 := by
    induction h with
    | zero => exact (Law.pr_eq_zero _ fun ρ bad => bad nofun).trans_le (by simp)
    | succ h ih =>
      have step (ρ : Restriction ι) : ((randomRestriction ι (p h)).pr fun σ => ¬Good (h + 1) (ρ.andThen σ)) ≤
          (if ¬Good h ρ then 1 else 0) + ∑ j, if level j = h then ε else 0 := by
        by_cases good : Good h ρ
        · rw [ite_eq_right (not_not.2 good), zero_add, ← sum_filter]
          refine le_trans (Law.pr_mono _ fun σ bad => ?_) ((Law.pr_exists_mem_le _ _ _).trans (sum_le_sum fun j hj =>
            (switching_gate (h0 h) (kinds j) (fun a => wire good (C.arg j a) fun i e => (mem_filter.1 hj).2 ▸ below j a i e) _).trans
              (error h)))
          obtain ⟨j, hj, deep⟩ := not_forall₂.1 bad
          simp only [Restriction.fill_andThen] at deep
          refine ⟨j, mem_filter.2 ⟨mem_univ j, ?_⟩, fun T => deep (T.congr fun x => C.value_eq _ j)⟩
          by_contra ne
          exact deep (((good j (by omega)).restrict σ).mono (mono h))
        · rw [ite_eq_left good]
          exact (Law.pr_le_one _ _).trans (le_add_of_nonneg_right (sum_nonneg fun j _ => by split_ifs; exacts [hε, le_rfl]))
      rw [prod_range_succ, randomRestriction_mul (prod_nonneg fun h _ => h0 h) (prod_le_one₀ (fun h _ => h0 h) fun h _ => h1 h)
        (h0 h) (h1 h), Law.pr_bind]
      refine (Law.ex_mono _ step).trans ?_
      rw [Law.ex_add, Law.ex_const, ← Law.pr_eq]
      refine (add_le_add ih le_rfl).trans (le_of_eq ?_)
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ => by split_ifs <;> first | omega | simp
  refine le_trans (Law.pr_mono _ ?_) ((key d).trans ?_)
  · exact fun ρ ⟨k, deep⟩ good => deep ((wire good (C.out k) fun j _ => lt j).congr fun x => C.eval_eq _ k)
  · simp only [lt, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    gcongr

/-- **A circuit of `s` AND and OR gates and depth `d + 1` collapses to decision trees of depth `t`,** one for each output, when
each variable is left free with probability `1 / (10 (10 t) ^ d)`, except with probability `s / 2 ^ (t + 1)`. -/
theorem MapInSizeDepth.switching (hF : MapInSizeDepth .andOr F s (d + 1)) (pos : 1 ≤ t) :
    ((randomRestriction ι (1 / (10 * (10 * t) ^ d))).pr fun ρ => ∃ k, ¬HasDecisionTree (fun x => F (ρ.fill x) k) t) ≤
      s / 2 ^ (t + 1) := by
  let w (h : ℕ) : ℕ := if h = 0 then 1 else t
  have hw (h) : 1 ≤ w h := by dsimp only [w]; split_ifs <;> omega
  have hw' (h) : (1 : ℝ) ≤ w h := by exact_mod_cast hw h
  have succ (h) : w (h + 1) = t := ite_eq_right h.succ_ne_zero
  have := hF.switching_levels (p := fun h => 1 / (10 * w h)) (w := w) (ε := 1 / 2 ^ (t + 1)) (fun _ => by positivity)
    (fun h => (div_le_one (by linarith [hw' h])).2 (by linarith [hw' h])) hw
    (fun h => by rw [succ]; dsimp only [w]; split_ifs <;> omega) fun h => by
      rw [succ, show 5 * (1 / (10 * w h)) * (w h : ℝ) = 1 / 2 by have := hw' h; field_simp; norm_num, one_div_pow]
  simp only [prod_range_succ', succ, prod_const, card_range, mul_one_div (s : ℝ)] at this
  rwa [show w 0 = 1 from rfl, one_div_pow, Nat.cast_one, mul_one, div_mul_div_comm, one_mul, mul_comm] at this

end Complexity
