import Theorems.Sp80090b.Health

/-! Table 2: the cutoffs are those of footnote 10, and four of them exceed the bound that the text states. So does
the sanity check of 3.1.4.3. -/
namespace Standards.Sp80090b.AdaptiveProportion
open Real Finset

/-- `s + ∑ C(n, j) aʲ bⁿ⁻ʲ` over the `m` indices from `k` on, where `c = C(n, k)`. The matches make the kernel evaluate
`c` and `s` in each step. -/
private def terms (n a b : ℕ) : (m k c s : ℕ) → ℕ
  | 0, _, _, s => s
  | m + 1, k, c, s => match c * (n - k) / (k + 1) + 1, s + c * a ^ k * b ^ (n - k) + 1, k + 1 with
    | c + 1, s + 1, k + 1 => terms n a b m (k + 1) c s
    | _, _, _ => 0

private theorem terms_eq (n a b m k s : ℕ) :
    terms n a b m k (n.choose k) s = s + ∑ j ∈ range m, n.choose (k + j) * a ^ (k + j) * b ^ (n - (k + j)) := by
  induction m generalizing k s with
  | zero => simp [terms]
  | succ m ih =>
    simp only [terms]
    rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ k.succ_pos, ih, sum_range_succ']
    simp [add_assoc, add_comm, add_left_comm]

private theorem cast_terms (n a b x D : ℕ) (hx : x ≤ n) (hD : D ≠ 0) : (terms n a b (x + 1) 0 1 0 : ℝ) / D ^ n =
    ∑ j ∈ range (x + 1), n.choose j * (a / D : ℝ) ^ j * (b / D) ^ (n - j) := by
  rw [(n.choose_zero_right ▸ terms_eq n a b (x + 1) 0 0 :), zero_add, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ n by simp at hj; omega)
  simp [pow_add, div_pow]; field_simp

/-- The cutoff is `x + 2` if `a / D ≤ 2⁻ᴴ ≤ a' / D` and two inequalities between integers hold. -/
private theorem cutoff_eq {W x a a' D : ℕ} {H : ℝ} {h} (lo : (a / D : ℝ) ≤ 2 ^ (-H)) (hi : 2 ^ (-H) ≤ (a' / D : ℝ))
    (e : x < W ∧ D ≠ 0 ∧ a ≤ D ∧ a' ≤ D ∧ (2 ^ 20 - 1) * D ^ W ≤ 2 ^ 20 * terms W a (D - a') (x + 2) 0 1 0 ∧
      2 ^ 20 * terms W a' (D - a) (x + 1) 0 1 0 < (2 ^ 20 - 1) * D ^ W) : cutoff W (1 / 2 ^ 20) H h = x + 2 := by
  obtain ⟨hx, hD, ha, ha', e1, e2⟩ := e
  have D0 : (0 : ℝ) < D := by positivity
  have one {a : ℕ} (ha : a ≤ D) : ((D - a : ℕ) / D : ℝ) = 1 - a / D := by rw [Nat.cast_sub ha]; field_simp
  have p1 : 0 ≤ 1 - (a' / D : ℝ) := one ha' ▸ by positivity
  have p2 : 0 ≤ 1 - (2 : ℝ) ^ (-H) := by linarith
  have e1 : 1 - 1 / 2 ^ 20 ≤ cumulative W (2 ^ (-H)) (x + 1) := by
    refine le_trans ?_ ((cast_terms W a (D - a') (x + 1) D hx hD).trans_le (sum_le_sum fun j _ => ?_))
    · rw [le_div_iff₀ (by positivity)]
      have : ((2 ^ 20 - 1 : ℕ) * D ^ W : ℝ) ≤ 2 ^ 20 * terms W a (D - a') (x + 2) 0 1 0 := by exact_mod_cast e1
      norm_num at this ⊢; linarith
    · rw [one ha']; gcongr
  have e2 : cumulative W (2 ^ (-H)) x < 1 - 1 / 2 ^ 20 := by
    refine lt_of_le_of_lt ((sum_le_sum fun j _ => ?_).trans_eq (cast_terms W a' (D - a) x D hx.le hD).symm) ?_
    · rw [one ha]; gcongr
    · rw [div_lt_iff₀ (by positivity)]
      have : (2 ^ 20 * terms W a' (D - a) (x + 1) 0 1 0 : ℝ) < (2 ^ 20 - 1 : ℕ) * D ^ W := by exact_mod_cast e2
      norm_num at this ⊢; linarith
  refine (add_comm ..).trans (congrArg (· + 1) ((CRITBINOM_isLeast ..).unique ⟨⟨hx, numeral_one ▸ e1⟩, ?_⟩))
  refine fun y hy => Nat.succ_le_of_lt (lt_of_not_ge fun le => e2.not_ge (le_trans (numeral_one ▸ hy.2) ?_))
  change cumulative W (2 ^ (-H)) y ≤ _
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun _ _ _ => by positivity

private theorem root {a D u v : ℕ} (hv : v ≠ 0) (hD : D ≠ 0) :
    (a ^ v * 2 ^ u ≤ D ^ v → (a / D : ℝ) ≤ 2 ^ (-(u / v : ℝ))) ∧ (D ^ v ≤ a ^ v * 2 ^ u → 2 ^ (-(u / v : ℝ)) ≤ (a / D : ℝ)) := by
  have : ((2 : ℝ) ^ (-(u / v : ℝ))) ^ v = 1 / 2 ^ u := by
    rw [← rpow_mul_natCast two_pos.le, neg_mul, div_mul_cancel₀ _ (by simpa), rpow_neg two_pos.le]; simp
  constructor <;> intro h <;> refine le_of_pow_le_pow_left₀ hv (by positivity) ?_ <;>
    rw [this, div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul] <;> exact_mod_cast h

/-- Each entry is `W`, `H = u / v` and `C`. -/
theorem table2 : ∀ e ∈ [(1024, 1, 5, 941), (1024, 2, 5, 840), (1024, 3, 5, 748), (1024, 4, 5, 664),
    (1024, 1, 1, 589), (512, 1, 2, 410), (512, 1, 1, 311), (512, 2, 1, 177), (512, 4, 1, 62), (512, 8, 1, 13)],
    let (W, u, v, C) : ℕ × ℕ × ℕ × ℕ := e
    ∀ h, cutoff W (1 / 2 ^ 20 : ℝ) (u / v) h = C := by
  have row {W u v x : ℕ} (a a' D : ℕ) (e : v ≠ 0 ∧ D ≠ 0 ∧ a ^ v * 2 ^ u ≤ D ^ v ∧ D ^ v ≤ a' ^ v * 2 ^ u) (e') (h) :
      cutoff W (1 / 2 ^ 20 : ℝ) (u / v) h = x + 2 :=
    cutoff_eq ((root e.1 e.2.1).1 e.2.2.1) ((root e.1 e.2.1).2 e.2.2.2) e'
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨row 15314887470576 15314887470577 (2 ^ 44) ?_ ?_, row 13332383914327 13332383914328 (2 ^ 44) ?_ ?_,
    row 11606514326697 11606514326698 (2 ^ 44) ?_ ?_, row 10104057585011 10104057585012 (2 ^ 44) ?_ ?_, row 1 1 2 ?_ ?_,
    row 12439554047901 12439554047902 (2 ^ 44) ?_ ?_, row 1 1 2 ?_ ?_, row 1 1 4 ?_ ?_, row 1 1 16 ?_ ?_, row 1 1 256 ?_ ?_⟩
  all_goals decide +kernel

/-- On a uniform source with `k` symbols, the test with these cutoffs signals in a window with a probability above
`α = 2⁻²⁰`. Footnote 10 counts a fixed symbol among `W` samples, and the test counts the first sample and its
repetitions among `W - 1`. -/
theorem table2_exceeds : ∀ e ∈ [(1023, 2, 588), (511, 4, 176), (511, 16, 61), (511, 256, 12)],
    let (W, k, C) : ℕ × ℕ × ℕ := e
    1 / 2 ^ 20 < Pr (fun _ : Fin k => (1 / k : ℝ)) (W + 1) fun s => test (C + 1) (W + 1) (s <| .ofNat _ ·) W := by
  have row {W k x : ℕ} (e : x < W ∧ k ≠ 0 ∧ 2 ^ 20 * terms W 1 (k - 1) (x + 1) 0 1 0 < (2 ^ 20 - 1) * k ^ W) :
      1 / 2 ^ 20 < Pr (fun _ : Fin k => (1 / k : ℝ)) (W + 1) fun s => test (x + 1 + 1) (W + 1) (s <| .ofNat _ ·) W := by
    have k0 : (k : ℝ) ≠ 0 := by simpa using e.2.1
    have t := cast_terms W 1 (k - 1) x k e.1.le e.2.1
    rw [Nat.cast_pred (by omega), sub_div, div_self k0, Nat.cast_one, div_eq_iff (by positivity)] at t
    have : (2 ^ 20 * terms W 1 (k - 1) (x + 1) 0 1 0 : ℝ) < (2 ^ 20 - 1 : ℕ) * k ^ W := by exact_mod_cast e.2.2
    rw [t, ← mul_assoc, mul_lt_mul_iff_left₀ (by positivity)] at this
    have c := cumulative_add_tail (1 / k : ℝ) e.1.le
    rw [Pr_test (by simp [k0]) _ _ (by omega), ← sum_mul, show ∑ _ : Fin k, (1 / k : ℝ) = 1 by simp [k0]]
    norm_num [cumulative] at this c ⊢; linarith
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨row ?_, row ?_, row ?_, row ?_⟩ <;> decide +kernel

/-- 3.1.4.3: on a uniform binary source, one experiment of the sanity check fails with a probability above
`α = 0.000005`. Step 5 counts a fixed symbol, and steps 2 and 3 take the most common one. -/
theorem _root_.Standards.Sp80090b.sanity_exceeds : 0.000005 < Pr (fun _ : Bool => (1 / 2 : ℝ)) 1000
    fun s => tail 1000 (2 ^ (-1 : ℝ) : ℝ) (highestCount (List.ofFn s)) < 0.000005 := by
  have e : 199999 * 2 ^ 1000 < 200000 * terms 1000 1 1 571 0 1 0 ∧
      400000 * terms 1000 1 1 571 0 1 0 < 399999 * 2 ^ 1000 := by decide +kernel
  have t := cast_terms 1000 1 1 570 2 (by omega) (by omega)
  have c := cumulative_add_tail (n := 1000) (x := 570) (1 / 2 : ℝ) (by omega)
  have D : (0 : ℝ) < (2 : ℕ) ^ 1000 := by positivity
  have e1 : (199999 * (2 : ℕ) ^ 1000 : ℝ) < 200000 * terms 1000 1 1 571 0 1 0 := by exact_mod_cast e.1
  have e2 : (400000 * terms 1000 1 1 571 0 1 0 : ℝ) < 399999 * (2 : ℕ) ^ 1000 := by exact_mod_cast e.2
  rw [cumulative, show (1 - 1 / 2 : ℝ) = (1 : ℕ) / (2 : ℕ) by norm_num,
    show (1 / 2 : ℝ) = (1 : ℕ) / (2 : ℕ) by norm_num, ← t] at c
  generalize (terms 1000 1 1 571 0 1 0 : ℝ) = T, ((2 : ℕ) ^ 1000 : ℝ) = N at *
  have ⟨lo, hi⟩ : 199999 / 200000 < T / N ∧ T / N < 399999 / 400000 := by
    rw [lt_div_iff₀ D, div_lt_iff₀ D]; constructor <;> linarith
  rw [show ((1 : ℕ) / (2 : ℕ) : ℝ) = 1 / 2 by norm_num] at c
  have one (b : Bool) := Pr_count (p := fun _ : Bool => (1 / 2 : ℝ)) (by simp) 1000 571 b
  rw [rpow_neg_one, ← one_div]
  refine lt_of_lt_of_le (b := tail 1000 (1 / 2) 571 + tail 1000 (1 / 2) 571) (by linarith) ?_
  nth_rw 1 [← one true, ← one false]
  rw [Pr, Pr, ← sum_union, ← filter_or]
  · refine sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun s _ hs => ?_) fun _ _ _ => by positivity
    obtain ⟨b, hb⟩ : ∃ b, 571 ≤ #{i | s i = b} := hs.elim (⟨_, ·⟩) (⟨_, ·⟩)
    refine lt_of_le_of_lt (tail_antitone 1000 (by norm_num) (hb.trans ?_)) (by linarith)
    refine le_trans (le_of_eq ?_) ((highestCount_le _ _).1 le_rfl b)
    rw [← Multiset.coe_count, ← Fin.univ_val_map, Multiset.count_map, card_def, filter_val]
    exact congrArg _ (Multiset.filter_congr fun _ _ => eq_comm)
  · refine disjoint_filter.2 fun s _ a b => ?_
    have := card_filter_add_card_filter_not (s := univ) fun i => s i = true
    simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at this
    omega

end Standards.Sp80090b.AdaptiveProportion
