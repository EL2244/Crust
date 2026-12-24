import AlekhnovichSize.Size.FewVectors.FixedWeight

/-!
# Few sparse vectors are nearly disjoint

This is Step 1 of Lemma A.10. With high probability, each of the recipient's vectors has almost all of its ones to itself, and the
positions that several vectors share are few even when they are weighted exponentially.
-/

noncomputable section
namespace AlekhnovichSize.FewVectors
open Complexity Cryptography Finset Real Cube

variable {n t ℓ : ℕ} {γ D : ℝ}

/-- The number `d_ν` of vectors that have a one at the position `ν`. -/
def degree (e : Fin ℓ → Str n) (ν : Fin n) : ℕ := #{i | e i ν = 1}

/-- The positions at which several vectors have a one. -/
def contested (e : Fin ℓ → Str n) : Finset (Fin n) := {ν | 1 < degree e ν}

/-- The sum (A.4). -/
def crowding (D : ℝ) (e : Fin ℓ → Str n) : ℝ := ∑ ν ∈ contested e, D ^ degree e ν

/-- It is rare for some vector to have a fraction `γ` of its ones in contested positions. -/
theorem pr_contested_le (pos : 0 < t) (le : t ≤ n) (γ0 : 0 < γ) (few : 6 * (ℓ * (t / n)) ≤ γ) :
    (((fixedWeight n t).iid (Fin ℓ)).pr fun e => ∃ i, γ * t ≤ hits (contested e) (e i)) ≤ ℓ / t / γ := by
  have t0 : (0 : ℝ) < t := by positivity
  refine (Law.pr_exists_le_card_mul_const _ (p := (γ * t)⁻¹) fun i => ?_).trans_eq (by rw [Fintype.card_fin]; field_simp)
  rw [Law.pr_pi_update _ i]
  refine Law.ex_le_const_support _ fun e he => ?_
  have size := mul_le_mul_of_nonneg_right (card_covered_le (weight_of_mem_support le he)) (show (0 : ℝ) ≤ t / n by positivity)
  have tail := (subPoisson_hits (by omega) le (covered e)).six_times (t := γ * t)
    (by linarith [mul_le_mul_of_nonneg_right few t0.le]) (by positivity)
  refine le_trans (Law.pr_mono _ fun x h => h.trans (Nat.cast_le.2 (card_le_card fun ν hν => ?_))) (tail.trans ?_)
  · simp only [contested, mem_filter, mem_univ, true_and, Function.update_self] at hν
    obtain ⟨j, hj, ne⟩ := exists_mem_ne hν.1 i
    exact mem_filter.2 ⟨mem_covered.2 ⟨j, by simpa [ne] using hj⟩, hν.2⟩
  · rw [rpow_neg zero_le_two]
    exact inv_anti₀ (by positivity) (le_rpow_of_logb_le one_lt_two (logb_two_le_self (by positivity)))

private theorem pow_add_le (D0 : 0 ≤ D) {d : ℕ} (h : 1 < d) : D ^ d + (1 + d * D) ≤ (1 + D) ^ d := by
  induction d, h using Nat.le_induction with
  | base => norm_num; linarith
  | succ d _ ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 + D by linarith), pow_nonneg D0 d, show 0 ≤ d * D * D by positivity]

/-- The sum (A.4) has mean `O(ℓ² t² / n)`. -/
theorem ex_crowding_le (le : t ≤ n) (D0 : 0 ≤ D) (few : ℓ * (t / n * D) ≤ 1) :
    ((fixedWeight n t).iid (Fin ℓ)).ex (crowding D) ≤ n * (ℓ * (t / n * D)) ^ 2 := by
  have term (e : Fin ℓ → Str n) (ν) : (if 1 < degree e ν then D ^ degree e ν else 0) ≤
      ∏ i, (if e i ν = 1 then 1 + D else 1) - (1 + ∑ i, if e i ν = 1 then D else 0) := by
    rw [← prod_filter, ← sum_filter, prod_const, sum_const, nsmul_eq_mul, ← degree]
    split_ifs with h
    · linarith [pow_add_le D0 h]
    · exact sub_nonneg.2 (one_add_mul_le_pow (by linarith) _)
  unfold crowding contested
  simp only [sum_filter, Law.ex_sum]
  refine (sum_le_sum (g := fun _ => (ℓ * (t / n * D)) ^ 2) fun ν _ => (Law.ex_mono _ (term · ν)).trans ?_).trans_eq (by simp)
  rw [Law.ex_sub, Law.ex_add, Law.ex_pi_prod _ fun _ (x : Str n) => if x ν = 1 then 1 + D else 1,
    Law.ex_pi_sum _ _ fun _ (x : Str n) => if x ν = 1 then D else 0]
  simp only [Law.ex_ite, pr_fixedWeight_one le, Law.ex_const, prod_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show t / n * (1 + D) + (1 - t / n) * 1 = 1 + t / n * D by ring]
  linarith [one_add_pow_le_exp_mul (x := t / n * D) (by linarith [show 0 ≤ t / n * D by positivity]) ℓ, exp_le_one_add_add_sq few]

/-- Up to a fraction `γ`, the vectors `e i` of weight `t` are disjoint. -/
structure NearlyDisjoint (t : ℕ) (D γ : ℝ) (e : Fin ℓ → Str n) : Prop where
  weight : ∀ i, hammingNorm (e i) = t
  rows : ∀ i, hits (contested e) (e i) ≤ γ * t
  columns : crowding D e ≤ γ * (ℓ * t)

theorem pr_not_nearlyDisjoint_le (ℓ0 : 0 < ℓ) (pos : 0 < t) (le : t ≤ n) (D0 : 0 ≤ D) (γ0 : 0 < γ)
    (few : 6 * (ℓ * (t / n)) ≤ γ) (few' : ℓ * (t / n) * D ≤ 1) :
    (((fixedWeight n t).iid (Fin ℓ)).pr fun e => ¬NearlyDisjoint t D γ e) ≤ ℓ / t / γ + ℓ * (t / n) * (D ^ 2 / γ) := by
  have n0 : 0 < n := by omega
  have markov := (Law.pr_ge_le ((fixedWeight n t).iid (Fin ℓ)) (φ := crowding D) (c := γ * (ℓ * t))
    (fun _ => sum_nonneg fun _ _ => pow_nonneg D0 _) (by positivity)).trans
    (div_le_div_of_nonneg_right (ex_crowding_le le D0 (by linarith)) (by positivity))
  refine le_trans (Law.pr_mono_support _ fun e he h => ?_) ((Law.pr_or_le ..).trans
    (add_le_add (pr_contested_le pos le γ0 few) (markov.trans_eq (by field_simp))))
  contrapose! h
  exact ⟨weight_of_mem_support le he, fun i => (h.1 i).le, h.2.le⟩

end AlekhnovichSize.FewVectors
