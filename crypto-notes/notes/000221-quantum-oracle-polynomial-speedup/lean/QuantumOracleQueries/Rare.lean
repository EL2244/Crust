import QuantumOracleQueries.Quoted
import QuantumOracleQueries.Rare.HeavyPositions

/-!
# Section 3: on a fixed input, Eve fails on very few oracles

This is the heart of the paper, and Step 3 in the proof of Theorem 6.1(b). Eve can fail in two ways.

* She may keep finding heavy positions. By `heavy_positions_run_out`, that has probability at most `2⁻ᵏ`.
* Otherwise there is a round in which no position is heavy. Nearly all fakes of that round give the attack nearly the same
  chance of accepting (`nearly_constant_of_light`), and both the real oracle and Eve's last fake are distributed like such a
  fake. She fails only if one of the two is an exception.
-/

noncomputable section
namespace QuantumOracleQueries

variable {X Y Out : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] {A : Attack X Y Out} {E k : ℕ}
  {B : ClassicalQueryAlgorithm X Y Out}

/-- **If no position is heavy, nearly all fakes look alike to the attack.** The probability of an event is within `ε / 4` of a
constant on all but a fraction `2 · 2⁻ᵏ` of the fakes. This is Proposition 5.2 for the query weights. -/
theorem Attack.nearly_constant_of_light (hE : 1 ≤ E) (hk : 1 ≤ k) {ρ : List (X × Y)}
    (light : ¬A.HasHeavy (1 / inverseThreshold A.queries E k) ρ) (event : Out → Prop) :
    ∃ μ : ℝ, (fake ρ).pr (fun H => 1 / (4 * E) < |(A.run H).pr event - μ|) ≤ 2 / 2 ^ k := by
  classical
  have hT : (0 : ℝ) < A.queries := Nat.cast_pos.2 A.queries_pos
  have hE : (0 : ℝ) < E := Nat.cast_pos.2 hE
  obtain ⟨μ, below, above⟩ := exists_median_on_fakes (fun H => (A.run H).pr event) ρ
  refine ⟨μ, thin_tails_on_fakes X Y _ (fun H i => 4 * A.queries ^ 2 * (A.look H).mass i) ρ (4 * A.queries ^ 2) _ μ k
    (by positivity) (by positivity) hk (fun H i => mul_nonneg (by positivity) (Law.mass_nonneg _ _))
    (fun H => by rw [← Finset.mul_sum, Law.sum_mass, mul_one]) (fun H H' => ?_) (fun i unread => ?_) below above⟩
  · calc |(A.run H).pr event - (A.run H').pr event| ^ 2
        ≤ (2 * A.queries * √((A.look H).pr fun i => H i ≠ H' i)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (A.hybrid H H' event) 2
      _ = _ := by
          rw [mul_pow, Real.sq_sqrt (Law.pr_nonneg _ _), Law.pr_eq, Law.ex_eq_sum_mass, Finset.mul_sum, Finset.sum_filter]
          exact Finset.sum_congr rfl fun i _ => by by_cases h : H i = H' i <;> norm_num [h, mul_pow]
  · have small : (A.fakeLook ρ).mass i ≤ 1 / inverseThreshold A.queries E k :=
      not_lt.1 fun heavy => light ⟨i, by rwa [Attack.weight, ite_eq_right (show i ∉ dom ρ from mt List.mem_toFinset.1 unread)]⟩
    have hk : (0 : ℝ) < k := Nat.cast_pos.2 hk
    rw [Law.ex_const_mul]
    refine (mul_le_mul_of_nonneg_left small (by positivity)).trans_eq ?_
    rw [inverseThreshold]
    push_cast
    field_simp
    norm_num

/-- Except with probability `5 · 2⁻ᵏ`, the attack behaves on Eve's last fake `G` as it does on the real oracle `H`. -/
theorem IsEve.last_fake_is_faithful (eve : IsEve A E k B) (hE : 1 ≤ E) (hk : 1 ≤ k) (event : Out → Prop) :
    ((unif (X → Y)).ex fun H => ((B.view H B.queries).bind fake).pr fun G =>
      1 / (2 * E) < |(A.run H).pr event - (A.run G).pr event|) ≤ 5 / 2 ^ k := by
  let f (H : X → Y) := (A.run H).pr event
  let heavy := A.HasHeavy (1 / inverseThreshold A.queries E k)
  -- Given the view, `H` and `G` are two independent fakes.
  let apart (ρ : List (X × Y)) := (fake ρ).ex fun H => (fake ρ).pr fun G => 1 / (2 * E) < |f H - f G|
  have settled (ρ : List (X × Y)) (light : ¬heavy ρ) (j : ℕ) : ((Law.pure ρ).steps B.round j).ex apart ≤ 2 * (2 / 2 ^ k) := by
    obtain ⟨μ, rare⟩ := A.nearly_constant_of_light hE hk light event
    let unusual (H : X → Y) := 1 / (4 * E) < |f H - μ|
    have either (ρ : List (X × Y)) : apart ρ ≤ 2 * (fake ρ).pr unusual := by
      refine (Law.pr_le_add ((fake ρ).prod (fake ρ)) (F := fun p => unusual p.1) (G := fun p => unusual p.2)
        (E := fun p => 1 / (2 * E) < |f p.1 - f p.2|) fun p far => ?_).trans_eq ?_
      · by_contra! usual
        simp only [unusual, not_lt] at usual
        linarith [abs_sub_le (f p.1) μ (f p.2), abs_sub_comm μ (f p.2), show (1 / (2 * E) : ℝ) = 2 * (1 / (4 * E)) by ring]
      · rw [← Law.pr_map _ Prod.fst, ← Law.pr_map _ Prod.snd, Law.prod_map_fst, Law.prod_map_snd, two_mul]
    refine (Law.ex_mono _ either).trans ?_
    rw [Law.ex_const_mul, ← Law.pr_bind, B.steps_bind_fake]
    exact mul_le_mul_of_nonneg_left rare zero_le_two
  calc _ = ((Law.pure []).steps B.round B.queries).ex apart :=
        B.ex_view_eq_steps _ fun ρ H => (fake ρ).pr fun G => 1 / (2 * E) < |f H - f G|
    _ ≤ 2 * (2 / 2 ^ k) + staysBusy B.round heavy B.queries [] :=
        ex_steps_le_add_staysBusy (by positivity) (fun _ => Law.ex_le_const _ fun _ => Law.pr_le_one _ _) settled _ _
    _ ≤ 2 * (2 / 2 ^ k) + 1 / 2 ^ k := by
        rw [eve.queries]
        exact add_le_add le_rfl (A.heavy_positions_run_out B (inverseThreshold_pos A.queries_pos hE hk) eve.next k [])
    _ = 5 / 2 ^ k := by ring

/-- **Eve rarely fails.** On all but a fraction `16 · 2⁻ᵏ / ε` of the oracles, she gives an event the same probability as the
attack does, up to `ε`. -/
theorem IsEve.rarely_fails (eve : IsEve A E k B) (hE : 1 ≤ E) (hk : 1 ≤ k) (event : Out → Prop) :
    (unif (X → Y)).pr (fun H => 1 / E < |(A.run H).pr event - (B.run H).pr event|) ≤ 16 * E / 2 ^ k := by
  have positive : (0 : ℝ) < E := Nat.cast_pos.2 hE
  let f (H : X → Y) := (A.run H).pr event
  let lastFake (H : X → Y) := (B.view H B.queries).bind fake
  let unfaithful (H : X → Y) := (lastFake H).pr fun G => 1 / (2 * E) < |f H - f G|
  have error (H : X → Y) : |f H - (B.run H).pr event| ≤ 1 / (2 * E) + unfaithful H + 1 / (8 * E) := by
    refine (abs_sub_le _ ((lastFake H).ex f) _).trans (add_le_add ?_ ((Close.bind _ eve.output).symm event))
    rw [← Law.ex_const (lastFake H) (f H), ← Law.ex_sub]
    refine (Law.abs_ex_le _ _).trans (Law.ex_le_add_pr _ (by positivity) (fun G => close_one _ _ event) fun _ => not_lt.1)
  -- Markov's inequality, over the oracle.
  calc _ ≤ (unif (X → Y)).pr fun H => 3 / (8 * E) < unfaithful H := Law.pr_mono _ fun H fails => by
        linarith [error H, show (1 / E : ℝ) = 1 / (2 * E) + 3 / (8 * E) + 1 / (8 * E) by ring]
    _ ≤ (unif (X → Y)).ex unfaithful / (3 / (8 * E)) := Law.pr_gt_le _ (fun _ => Law.pr_nonneg _ _) (by positivity)
    _ ≤ 5 / 2 ^ k / (3 / (8 * E)) := div_le_div_of_nonneg_right (eve.last_fake_is_faithful hE hk event) (by positivity)
    _ = 40 / 3 * E / 2 ^ k := by field_simp; norm_num
    _ ≤ 16 * E / 2 ^ k := by gcongr; norm_num

end QuantumOracleQueries
