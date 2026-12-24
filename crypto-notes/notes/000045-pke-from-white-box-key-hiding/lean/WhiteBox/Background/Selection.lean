import Shared.Cryptography.OneWay.XorLemma
import Shared.LinearAlgebra.Estimates
import WhiteBox.Background.Indistinguishable

/-!
# Advice that can be guessed does not help

If examples of a hard bit can be sampled, then a random piece of advice almost never makes a good predictor. Otherwise one
could draw many pieces, try each on examples, and keep the best.
-/

noncomputable section
namespace WhiteBox
open Complexity Cryptography Filter Finset

/-- The number of ones among `M ^ 2` samples of a bit. -/
def tally (ν : Law F2) (M : ℕ) : Law ℕ := (ν.iid (Fin (M ^ 2))).map fun b => ∑ l, if b l = 1 then 1 else 0

theorem ex_tally_error (ν : Law F2) {M : ℕ} (pos : 0 < M) :
    ((tally ν M).ex fun n => |n / M ^ 2 - ν.pr (· = 1)|) ≤ 1 / M := by
  have := ex_abs_sampleMean_sub_le ν (u := fun b => if b = 1 then 1 else 0) (fun b => by split_ifs <;> simp) pos
  simpa only [tally, Law.ex_map, Law.pr_eq, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using this

section
variable {Z : Type} (ζ : Law Z) (trial : Z → Law F2) (N M : ℕ)

/-- `N + 1` candidates, each with its score in `M ^ 2` trials. -/
def candidates : Law (Fin (N + 1) → Z × ℕ) := (ζ.bind fun z => (tally (trial z) M).map fun n => (z, n)).iid (Fin (N + 1))

/-- The candidate with the best score is nearly as good as `θ`, unless candidates that good are rare. -/
theorem best_candidate (pos : 0 < M) {θ : ℝ} (le : θ ≤ 1) {best : (Fin (N + 1) → Z × ℕ) → Fin (N + 1)}
    (isBest : ∀ (w : Fin (N + 1) → Z × ℕ) j, (w j).2 ≤ (w (best w)).2) :
    θ ≤ ((candidates ζ trial N M).ex fun w => (trial (w (best w)).1).pr (· = 1)) + 2 * ((N + 1) * (1 / M)) +
      (1 - ζ.pr fun z => θ ≤ (trial z).pr (· = 1)) ^ (N + 1) := by
  classical
  let quality (z : Z) : ℝ := (trial z).pr (· = 1)
  let error (x : Z × ℕ) : ℝ := |x.2 / M ^ 2 - quality x.1|
  have point (w : Fin (N + 1) → Z × ℕ) :
      θ ≤ quality (w (best w)).1 + 2 * ∑ j, error (w j) + if ∀ j, ¬θ ≤ quality (w j).1 then 1 else 0 := by
    have each (j) := abs_le.1 (single_le_sum (f := fun j => error (w j)) (fun _ _ => abs_nonneg _) (mem_univ j))
    split_ifs with none
    · have : 0 ≤ quality (w (best w)).1 := Law.pr_nonneg ..
      linarith [(each 0).1, (each 0).2]
    · obtain ⟨j, good⟩ := not_forall_not.1 none
      have : ((w j).2 / M ^ 2 : ℝ) ≤ (w (best w)).2 / M ^ 2 := by gcongr; exact isBest w j
      linarith [(each j).1, (each (best w)).2]
  refine ((candidates ζ trial N M).const_le_ex point).trans ?_
  rw [Law.ex_add, Law.ex_add, Law.ex_const_mul, ← Law.pr_eq]
  refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le_two)) ?_
  · rw [candidates, Law.iid, Law.ex_pi_sum _ _ fun _ => error, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_succ]
    exact mul_le_mul_of_nonneg_left (ζ.ex_le_const fun z => ex_tally_error (trial z) pos) (by positivity)
  · rw [candidates, Law.pr_iid_forall _ fun x : Z × ℕ => ¬θ ≤ quality x.1, Fintype.card_fin, Law.pr_not]
    refine (congrArg (fun x => (1 - x) ^ (N + 1)) (?_ : (ζ.bind _).pr _ = ζ.pr _)).le
    exact ζ.ex_congr fun z => (tally (trial z) M).ex_const ((Law.pure z).pr (θ ≤ quality ·))

end

variable {X Z : ℕ → Type} [∀ t, Coded (X t)] [∀ t, Coded (Z t)] {π : Power} {q : ℕ → ℕ} {μ : ∀ t, Law (X t × F2)}

theorem Hard.negligible_good_advice (hard : Hard π q μ) (hq : PTime enc q) (pos : ∀ t, 0 < q t) (hμ : Sample enc μ π)
    (ζ : ∀ t, Law (Z t)) (P : ∀ t, Z t → X t → Law F2) (hζ : Sample enc ζ π)
    (hP : Sample (ext enc fun t => Z t × X t) (fun x => P x.1 x.2.1 x.2.2) π) :
    Negligible fun t => (ζ t).pr fun z => 1 - 1 / (2 * q t) ≤ success (P t z) (μ t) := by
  refine negligible_def.2 fun c => ?_
  obtain ⟨N, hN, N_eq⟩ : ∃ N : ℕ → ℕ, PTime enc N ∧ ∀ t, N t = 8 * q t * t ^ c := ⟨_, by ptime, fun _ => rfl⟩
  obtain ⟨best, hbest, isBest⟩ := Listed.exists_argmax (e := ext enc fun t => Fin (N t + 1) → Z t × ℕ)
    (f := fun x (j : Fin (N x.1 + 1)) => (x.2 j).2) (by ptime) (by ptime)
  let trial (t : ℕ) (z : Z t) : Law F2 := (μ t).bind fun x => (P t z x.1).map fun b => if b = x.2 then 1 else 0
  have passes (t z) : (trial t z).pr (· = 1) = success (P t z) (μ t) :=
    (μ t).ex_congr fun x => (P t z x.1).pr_congr fun b => by simp
  have bounded := hard
    (fun t x => (candidates (ζ t) (trial t) (N t) (16 * q t * (N t + 1))).bind fun w => P t (w (best ⟨t, w⟩)).1 x)
    (by simp only [candidates, tally, trial]; relative)
  filter_upwards [bounded, eventually_gt_atTop 0] with t bounded large
  have hq : (0 : ℝ) < q t := Nat.cast_pos.2 (pos t)
  have chosen := best_candidate (ζ t) (trial t) (N t) (16 * q t * (N t + 1)) (by have := pos t; positivity)
    (θ := 1 - 1 / (2 * q t)) (sub_le_self _ (by positivity)) fun w => isBest ⟨t, w⟩
  simp only [passes] at chosen
  simp only [success, Law.pr_bind] at bounded
  rw [Law.ex_comm] at bounded
  rw [abs_of_nonneg (Law.pr_nonneg ..)]
  have few := Real.one_sub_pow_le_inv ((ζ t).pr_nonneg fun z => 1 - 1 / (2 * q t) ≤ success (P t z) (μ t))
    (Law.pr_le_one ..) (N t + 1)
  generalize (ζ t).pr _ = p at chosen few ⊢
  by_contra! likely
  have enough : (1 + (N t + 1 : ℕ) * p)⁻¹ ≤ 1 / (8 * (q t : ℝ)) := by
    have positive : 0 < p := lt_trans (by positivity) likely
    rw [div_lt_iff₀ (by positivity)] at likely
    rw [one_div, N_eq]
    refine inv_anti₀ (by positivity) ?_
    push_cast
    nlinarith
  have scores : 2 * ((N t + 1) * (1 / (16 * q t * (N t + 1) : ℕ))) = 1 / (8 * (q t : ℝ)) := by
    push_cast; field_simp; norm_num
  have gap : 1 / (2 * (q t : ℝ)) + 1 / (8 * q t) + 1 / (8 * q t) < 1 / q t := by field_simp; norm_num
  change ((candidates (ζ t) (trial t) _ _).ex fun w => success (P t (w (best ⟨t, w⟩)).1) (μ t)) ≤ _ at bounded
  linarith

end WhiteBox
