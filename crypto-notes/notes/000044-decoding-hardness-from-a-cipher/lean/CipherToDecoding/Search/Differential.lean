import CipherToDecoding.Cipher.Basic

/-!
# Differentials of `χ`

An output difference of weight `w` has probability at most `(4 / 5) ^ w`, whatever the input difference is.
-/

namespace CipherToDecoding.Search
open Complexity Finset

variable {n : ℕ} [NeZero n] {Δ κ u : Block n}

/-- An input bit affects three output bits. -/
theorem hammingNorm_differential_le (h : chi u + chi (u + Δ) = κ) : hammingNorm κ ≤ 3 * hammingNorm Δ := by
  refine (hammingNorm_le_card (s := ((range 3) ×ˢ univ.filter (Δ · ≠ 0)).image fun p : ℕ × ZMod n => p.2 - p.1)
    fun i hi => ?_).trans (card_image_le.trans (by rw [card_product, card_range]; rfl))
  have zero (x : ℕ) (hx : x < 3) : Δ (i + x) = 0 := by_contra fun ne =>
    hi (mem_image.2 ⟨(x, i + x), by simpa [hx] using ne, add_sub_cancel_right _ _⟩)
  have h0 := zero 0 (by omega)
  have h1 := zero 1 (by omega)
  have h2 := zero 2 (by omega)
  push_cast at h0 h1 h2
  rw [add_zero] at h0
  simp only [← h, chi, Pi.add_apply, h0, h1, h2, add_zero, CharTwo.add_self_eq_zero]

/-- Where `Δ p = 1`, the differential determines `u (p + 1)` from `u p`. Going round the block from `origin + 1`, these
conditions are independent. -/
theorem card_differential_le (Δ κ : Block n) (origin : ZMod n) :
    #{u | chi u + chi (u + Δ) = κ} * 2 ^ #((univ.filter (Δ · ≠ 0)).erase origin) ≤ 2 ^ n := by
  set S := (univ.filter (Δ · ≠ 0)).erase origin
  have : #{u | chi u + chi (u + Δ) = κ} ≤ #(univ : Finset (↥Sᶜ → F2)) := by
    refine card_le_card_of_injOn (fun u p => u (p.val + 1)) (fun _ _ => by simp) fun u hu v hv same => ?_
    have free (p) (hp : p ∉ S) : u (p + 1) = v (p + 1) := congrFun same ⟨p, mem_compl.2 hp⟩
    have all (m : ℕ) : u (origin + m + 1) = v (origin + m + 1) := by
      induction m with
      | zero => exact free _ (by simp [S])
      | succ m ih =>
        rw [Nat.cast_succ, ← add_assoc]
        generalize origin + m = p at ih
        by_cases hp : p + 1 ∈ S
        · have one := F2.eq_one_of_ne_zero (mem_filter.1 (mem_of_mem_erase hp)).2
          have := congrFun ((mem_filter.1 hu).2.trans (mem_filter.1 hv).2.symm) p
          simp only [chi, Pi.add_apply, one, ih] at this
          rw [show p + 1 + 1 = p + 2 by ring]
          revert this
          generalize u p = a, v p = a', v (p + 1) = b, u (p + 2) = c, v (p + 2) = c', Δ p = d, Δ (p + 2) = e
          revert a a' b c c' d e
          decide
        · exact free _ hp
    exact funext fun p => by simpa using all (p - 1 - origin).val
  refine (Nat.mul_le_mul_right _ this).trans_eq ?_
  rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe, ← pow_add, add_comm, card_add_card_compl, ZMod.card]

/-- The base `4 / 5` is just above `2 ^ (-1 / 3)`. -/
theorem pr_differential_le (large : 2 ≤ n) (Δ κ : Block n) :
    ((unif _).pr fun u => chi u + chi (u + Δ) = κ) ≤ (4 / 5) ^ hammingNorm κ := by
  by_cases possible : ∃ u, chi u + chi (u + Δ) = κ
  swap
  · exact (Law.pr_eq_zero _ (not_exists.1 possible)).trans_le (by positivity)
  obtain ⟨origin, weight⟩ : ∃ origin, hammingNorm κ ≤ 3 * #((univ.filter (Δ · ≠ 0)).erase origin) := by
    by_cases gap : ∃ origin, Δ origin = 0
    · exact gap.imp fun origin h => by
        rw [erase_eq_of_notMem (by simp [h])]
        exact hammingNorm_differential_le possible.choose_spec
    · refine ⟨0, hammingNorm_le_card_fintype.trans ?_⟩
      rw [filter_true_of_mem fun p _ => not_exists.1 gap p, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
      omega
  have count := card_differential_le Δ κ origin
  generalize #((univ.filter (Δ · ≠ 0)).erase origin) = r at weight count
  calc _ ≤ (1 / 2 : ℝ) ^ r := by
        rw [pr_unif, Fintype.card_fun, ZMod.card, ZMod.card, div_pow, one_pow,
          div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact_mod_cast count
    _ ≤ ((4 / 5) ^ 3) ^ r := pow_le_pow_left₀ (by norm_num) (by norm_num) r
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) weight

end CipherToDecoding.Search
