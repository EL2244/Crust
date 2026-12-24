import OneKey.Counting.Spread

/-!
# Few keys have many chains

The proof is by induction on the length of the word. Up to length three the supply of chains is limited. For a longer word,
many rich keys would give a family of chains. The family is not crowded, because the claim holds for shorter words, and it
is not spread out, because answers cannot be compressed.
-/

namespace OneKey.ChainSystem
open Finset Counting

variable {K C α : Type} [Fintype K] [DecidableEq K] [Fintype C] [DecidableEq α]

section
variable {c : ChainSystem K C α} {keys : Finset K} {r n s t s' t' qmax : ℕ} {q : ℕ → ℕ}
  {U : ℕ → Finset α} {a : ℕ → ℝ} {M : ℝ}

theorem Typical.mono (h : c.Typical keys r n q s t) (hs : s ≤ s') (ht : t' ≤ t) : c.Typical keys r n q s' t' where
  card_known := h.card_known
  neighbours i a b := h.neighbours i (hs.trans a) (b.trans ht)
  codegree i j a lt b := h.codegree i j (hs.trans a) lt (b.trans ht)
  sumCapture i a b := h.sumCapture i (hs.trans a) (b.trans ht)
  prediction i l j a lt lt' b := h.prediction i l j (hs.trans a) lt lt' (b.trans ht)

/-- The induction step. -/
theorem Typical.card_rich_step (typical : c.Typical keys r n q s t) (hn : 1 ≤ n) (long : s + 3 ≤ t) (short : t ≤ s + r)
    (hq : ∀ i, q i ≤ qmax) (recur : q s = q (t - 1) ∨ q t = q (s + 1)) (sets : Sets c q s t U a) (hM : 0 < M)
    (large : loss r n ^ (t - s) * qmax ≤ M) (small : M ≤ 2 ^ n)
    (shorter : ∀ s' t', s ≤ s' ∧ s' ≤ t' ∧ t' ≤ t ∧ t' - s' < t - s → ∀ x, 1 ≤ x → x ≤ loss r n →
      ∀ U a, Sets c q s' t' U a → #(rich c keys (loss r n) (M / x) U a s' t') ≤ M / x) :
    #(rich c keys (loss r n) M U a s t) ≤ M := by
  have hr : 1 ≤ r := by omega
  have W := mul_le_loss hr hn
  have W1 := one_le_loss hr hn
  have W0 : 0 < loss r n := by linarith
  have length : ((t - s : ℕ) : ℝ) ≤ r * n := by exact_mod_cast le_trans (by omega) (Nat.le_mul_of_pos_right r hn)
  have y1 : (1 : ℝ) ≤ r * n := by exact_mod_cast Nat.mul_pos hr hn
  by_contra! many
  obtain ⟨B, H, fam⟩ := exists_family W0 hM sets.pos (by linarith) (fun j hj => by
    rw [mem_Ico] at hj
    constructor <;> exact shorter _ _ (by omega) _ W1 le_rfl U a (sets.mono (by omega) (by omega))) many
  obtain ⟨j, hj, uncrowded⟩ : ∃ j ∈ Ioo s t, #H ≤ 2 * #{f ∈ H | degree c H j f ≤ crowd (loss r n) a s t #H} := by
    have room (o : ℕ) : loss r n ^ (t - s) * a o ≤ M :=
      le_trans (by gcongr; exact (sets.le_budget o).trans (Nat.cast_le.2 (hq o))) large
    have le {e j : ℕ} (same : q e = q j) (hj : s < j ∧ j < t) : a e ≤ a j := by
      rw [(sets.inner j hj.1 hj.2).2, ← same]
      exact sets.le_budget e
    rcases recur with same | same
    · exact ⟨t - 1, mem_Ioo.2 (by omega), fam.half_uncrowded (s' := s) (t' := t - 1) (o := t) sets W0 hM
        (by omega) (by omega) (shorter _ _ (by omega) 8 (by norm_num) (by linarith))
        (mul_le_mul_of_nonneg_right (le same (by omega)) (sets.pos t).le) (room t)⟩
    · exact ⟨s + 1, mem_Ioo.2 (by omega), fam.half_uncrowded (s' := s + 1) (t' := t) (o := s) sets W0 hM
        (by omega) (by omega) (shorter _ _ (by omega) 8 (by norm_num) (by linarith))
        ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right (le same (by omega)) (sets.pos s).le)) (room s)⟩
  obtain ⟨cut, hcut, compressed⟩ := fam.le_predictions sets typical hn long short hq hM large small hj uncrowded
  have β0 := quota_pos (s := s) (t := t) W0 hM sets.pos
  refine lt_irrefl (M * B) ?_
  calc M * B < 2 * #H := fam.large
    _ ≤ 2 * (2 ^ 11 * (r * n) * (quota (loss r n) M a s t * M / loss r n)) := by
        gcongr
        exact compressed.trans (mul_le_mul_of_nonneg_left
          (quota_mul_quota_le W1 hM sets.pos (mem_Ico.1 hcut).1 (mem_Ico.1 hcut).2) (by positivity))
    _ ≤ 2 * (loss r n / 2 * (quota (loss r n) M a s t * M / loss r n)) := by gcongr 2 * (?_ * _); linarith
    _ = M * quota (loss r n) M a s t := by field_simp
    _ ≤ M * B := mul_le_mul_of_nonneg_left fam.above.le hM.le

/-- **At most `M` keys are rich**, for any sets of known entries at the two ends (Proposition 9.1). -/
theorem Typical.card_rich_le (typical : c.Typical keys r n q s t) (hr : 1 ≤ r) (hn : 1 ≤ n) (le : s ≤ t) (short : t ≤ s + r)
    (hq : ∀ i, q i ≤ qmax) (recur : EndsRecur q s t) (sets : Sets c q s t U a) (hM : 0 < M)
    (large : loss r n ^ (t - s) * qmax ≤ M) (small : M ≤ 2 ^ n) : #(rich c keys (loss r n) M U a s t) ≤ M := by
  have W1 := one_le_loss hr hn
  have nW : 4 * n ≤ loss r n := by
    have : (n : ℝ) ≤ r * n := by exact_mod_cast Nat.le_mul_of_pos_left n hr
    linarith [mul_le_loss hr hn, n.cast_nonneg (α := ℝ)]
  induction length : t - s using Nat.strong_induction_on generalizing s t U a M with
  | _ L ih =>
    obtain rfl | rfl | rfl | long : s = t ∨ t = s + 1 ∨ t = s + 2 ∨ s + 3 ≤ t := by omega
    · simpa [rich_single sets] using hM.le
    · exact card_rich_pair sets (typical.neighbours s le_rfl le_rfl) (by linarith) (by linarith) hM
    · exact card_rich_triple sets (typical.sumCapture s le_rfl le_rfl) hn nW hM small
    refine typical.card_rich_step hn long short hq (recur s t le_rfl long le_rfl) sets hM large small ?_
    rintro s' t' ⟨hs, le', ht, lt⟩ x x1 xW U' a' sets'
    have x0 : 0 < x := by linarith
    refine ih _ (length ▸ lt) (typical.mono hs ht) le' (by omega) (fun i j a b c => recur i j (hs.trans a) b (c.trans ht))
      sets' (div_pos hM x0) ((le_div_iff₀ x0).2 (le_trans ?_ large)) ((div_le_self hM.le x1).trans small) rfl
    calc loss r n ^ (t' - s') * qmax * x ≤ loss r n ^ (t' - s') * qmax * loss r n := by gcongr
      _ = loss r n ^ (t' - s' + 1) * qmax := by ring
      _ ≤ loss r n ^ (t - s) * qmax := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ W1 lt) qmax.cast_nonneg

end

/-- In a typical system, all but `M` keys have about as few chains as `M` independent keys would. -/
theorem Typical.few_keys {c : ChainSystem K C α} {keys : Finset K} {r n s t qmax : ℕ} {q : ℕ → ℕ}
    (typical : c.Typical keys r n q s t) (hr : 1 ≤ r) (hn : 1 ≤ n) (le : s ≤ t) (short : t ≤ s + r)
    (hq : ∀ i, 1 ≤ q i ∧ q i ≤ qmax) (recur : EndsRecur q s t)
    {M : ℝ} (large : loss r n ^ (t - s) * qmax ≤ M) (small : M ≤ 2 ^ n) :
    #{k ∈ keys | loss r n ^ (t - s + 1).choose 2 * (∏ i ∈ Icc s t, (q i : ℝ)) / M ^ (t - s) <
      c.count (Icc s t) c.known k} ≤ M := by
  have W1 := one_le_loss hr hn
  have : 0 < qmax := (hq 0).1.trans (hq 0).2
  exact typical.card_rich_le (U := c.known) (a := fun i => q i) hr hn le short (fun i => (hq i).2) recur
    ⟨fun _ => subset_rfl, fun i => Nat.cast_pos.2 (hq i).1, fun i => Nat.cast_le.2 (typical.card_known i), fun _ => le_rfl,
      fun _ _ _ => ⟨rfl, rfl⟩⟩ (lt_of_lt_of_le (by positivity) large) large small

end OneKey.ChainSystem
