import Mathlib

/-! # The band, and the weights of the words

A list has n words and the digest has n'. Word l of the list can meet word j of the digest in step l + j. The paper gives
this pair a height φ and the weight θ^φ. We name the weight directly, as a^j b^l with a slightly above 1 and b slightly
below, and let the band consist of the pairs of weight between 1 and M. -/
noncomputable section
namespace NearLinearGoldreich.Digest

/-- The numbers that define the band. -/
structure Band (n n' t : ℕ) : Type where
  (a b M : ℝ)
  one_lt : 1 < a
  le_two : a ≤ 2
  pos : 0 < b
  lt_one : b < 1
  two_le : 2 ≤ M
  /-- A variable that stays in the list with probability 1/2 + 1/t does not gain weight. -/
  mean : b + (1 / 2 + 1 / t) * (a - b) ≤ 1
  up : a - b ≤ 3 * (a - 1)
  down : a - b ≤ 3 * (1 - b)
  /-- The digest has enough words for the whole band. -/
  steep : M ≤ a ^ n' * b ^ n

/-- A digest with 1 + 1/Q times as many words as the list has room for a band with M = 2^Q. -/
theorem exists_band {Q : ℕ} (hQ : 0 < Q) : ∃ D : Band (Q * (24 * Q * Q)) ((Q + 1) * (24 * Q * Q)) (72 * Q), D.M = 2 ^ Q := by
  have Q1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  obtain ⟨δ, pos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ 12 * Q * δ = 1 := ⟨(12 * Q)⁻¹, by positivity, mul_inv_cancel₀ (by positivity)⟩
  have small : 12 * δ ≤ 1 := by linarith [mul_le_mul_of_nonneg_right Q1 pos.le]
  have square := mul_le_mul_of_nonneg_right small pos.le
  have cube := mul_le_mul_of_nonneg_right square pos.le
  have pos2 := mul_pos pos pos
  have pos3 := mul_pos pos2 pos
  have ht : 1 / ((72 * Q : ℕ) : ℝ) = δ / 6 := by rw [div_eq_div_iff (by positivity) (by norm_num)]; push_cast; linarith
  refine ⟨⟨1 + δ, 1 - δ - δ * δ, 2 ^ Q, by linarith, by linarith, by linarith, by linarith,
    by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) (show 1 ≤ Q from hQ), by rw [ht]; linarith, by linarith, by linarith, ?_⟩, rfl⟩
  have level : 1 - δ / 4 ≤ ((1 + δ) * (1 - δ - δ * δ)) ^ Q :=
    le_trans (by linarith [congrArg (· * δ) hδ, show 12 * Q * δ * δ = δ by rw [hδ, one_mul]])
      ((one_add_mul_le_pow (a := -(3 * (δ * δ))) (by linarith) Q).trans (pow_le_pow_left₀ (by linarith) (by linarith) Q))
  have rise : 1 + δ / 2 ≤ (1 + δ) ^ (Q + 1) * (1 - δ - δ * δ) ^ Q := by
    rw [pow_succ', mul_assoc, ← mul_pow]
    exact le_trans (by linarith) (mul_le_mul_of_nonneg_left level (by linarith))
  rw [pow_mul _ (Q + 1), pow_mul _ Q, ← mul_pow, pow_mul _ (24 * Q)]
  refine pow_le_pow_left₀ zero_le_two (le_trans ?_ (pow_le_pow_left₀ (by linarith) rise _)) Q
  exact le_trans (by push_cast; linarith) (one_add_mul_le_pow (a := δ / 2) (by linarith) (24 * Q))

namespace Band
variable {n n' t : ℕ} (D : Band n n' t)

/-- The pair (l, j) lies in the band. -/
def Meets (l j : ℕ) : Prop := 1 ≤ D.a ^ j * D.b ^ l ∧ D.a ^ j * D.b ^ l < D.M

/-- The weight of the pair that a word has in step i, whether or not it lies in the band. -/
def level (i : ℕ) : Fin n ⊕ Fin n' → ℝ
  | .inl l => D.a ^ i * (D.b / D.a) ^ l.1
  | .inr j => D.b ^ i * (D.a / D.b) ^ j.1

/-- The weight of a word before step i. For a word of the list it changes only inside the band. -/
def weight (i : ℕ) : Fin n ⊕ Fin n' → ℝ
  | .inl l => max D.a (min (D.level i (.inl l)) D.M)
  | .inr j => D.level i (.inr j)

/-- How far a word has moved through the band. The small losses of the steps telescope against this number. -/
def moved (i : ℕ) : Fin n ⊕ Fin n' → ℝ
  | .inl l => min (D.level i (.inl l)) (2 * D.M)
  | .inr j => D.M - min (D.level i (.inr j)) D.M

theorem a_pos : 0 < D.a := one_pos.trans D.one_lt

theorem level_pos (i : ℕ) (u) : 0 < D.level i u := by
  have := D.a_pos
  have := D.pos
  cases u <;> simp only [level] <;> positivity

theorem level_list (l : Fin n) (j : ℕ) : D.level (l + j) (.inl l) = D.a ^ j * D.b ^ l.1 := by
  rw [level, pow_add, mul_right_comm, ← mul_pow, mul_div_cancel₀ _ D.a_pos.ne', mul_comm]

theorem level_digest (l : ℕ) (j : Fin n') : D.level (l + j) (.inr j) = D.a ^ j.1 * D.b ^ l := by
  rw [level, pow_add, mul_assoc, ← mul_pow, mul_div_cancel₀ _ D.pos.ne', mul_comm]

theorem level_list_succ (i : ℕ) (l : Fin n) : D.level (i + 1) (.inl l) = D.a * D.level i (.inl l) := by
  rw [level, level, pow_succ', mul_assoc]

theorem level_digest_succ (i : ℕ) (j : Fin n') : D.level (i + 1) (.inr j) = D.b * D.level i (.inr j) := by
  rw [level, level, pow_succ', mul_assoc]

theorem weight_nonneg (i : ℕ) : ∀ u, 0 ≤ D.weight i u
  | .inl _ => D.a_pos.le.trans (le_max_left ..)
  | .inr j => (D.level_pos i (.inr j)).le

theorem above (l : Fin n) {j : ℕ} (h : n' ≤ j) : D.M ≤ D.a ^ j * D.b ^ l.1 :=
  D.steep.trans (mul_le_mul (pow_le_pow_right₀ D.one_lt.le h) (pow_le_pow_of_le_one D.pos.le D.lt_one.le l.2.le)
    (pow_nonneg D.pos.le _) (pow_nonneg D.a_pos.le _))

theorem level_list_mono (l : Fin n) : StrictMono (D.level · (.inl l)) := strictMono_nat_of_lt_succ fun i => by
  have := mul_lt_mul_of_pos_right D.one_lt (D.level_pos i (.inl l))
  rw [level_list_succ]
  linarith

theorem level_diagonal (l : Fin n) : D.level l (.inl l) ≤ 1 :=
  (D.level_list l 0).trans_le (by simpa using pow_le_one₀ (n := l.1) D.pos.le D.lt_one.le)

/-- A variable of the list is light at the start. -/
theorem weight_start (l : Fin n) : D.weight 0 (.inl l) ≤ 2 :=
  max_le D.le_two ((min_le_left ..).trans (((D.level_list_mono l).monotone (Nat.zero_le l)).trans ((D.level_diagonal l).trans one_le_two)))

/-- A variable of the list is heavy at the end. -/
theorem weight_end {i : ℕ} (h : n + n' ≤ i) (l : Fin n) : D.M ≤ D.weight i (.inl l) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = l + j := ⟨i - l, by omega⟩
  exact le_max_of_le_right (le_min ((D.above l (j := j) (by omega)).trans (D.level_list l j).ge) le_rfl)

theorem weight_list_idle {i : ℕ} {l : Fin n} (idle : ∀ j : Fin n', l.1 + j.1 = i → ¬D.Meets l j) :
    D.weight (i + 1) (.inl l) ≤ D.weight i (.inl l) := by
  rcases lt_or_ge (D.level i (.inl l)) 1 with low | inside
  · exact max_le (le_max_left ..) (le_max_of_le_left ((min_le_left ..).trans
      ((D.level_list_succ i l).trans_le (mul_le_of_le_one_right D.a_pos.le low.le))))
  rcases le_or_gt D.M (D.level i (.inl l)) with high | inside'
  · exact max_le_max le_rfl (le_min ((min_le_right ..).trans high) (min_le_right ..))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 fun lt => ((D.level_list_mono l lt).trans_le (D.level_diagonal l)).not_ge inside)
  rw [level_list] at inside inside'
  exact (idle ⟨j, not_le.1 fun le => (D.above l le).not_gt inside'⟩ rfl ⟨inside, inside'⟩).elim

theorem weight_digest_idle (i : ℕ) (j : Fin n') : D.weight (i + 1) (.inr j) ≤ D.weight i (.inr j) :=
  (D.level_digest_succ i j).trans_le (mul_le_of_le_one_left (D.level_pos _ _).le D.lt_one.le)

theorem moved_mono (i : ℕ) : ∀ u, D.moved i u ≤ D.moved (i + 1) u
  | .inl l => min_le_min (D.level_list_mono l i.lt_succ_self).le le_rfl
  | .inr j => sub_le_sub_left (min_le_min (D.weight_digest_idle i j) le_rfl) _

theorem moved_nonneg (i : ℕ) : ∀ u, 0 ≤ D.moved i u
  | .inl _ => le_min (D.level_pos _ _).le (by linarith [D.two_le])
  | .inr _ => sub_nonneg.2 (min_le_right ..)

theorem moved_le (i : ℕ) : ∀ u, D.moved i u ≤ 2 * D.M
  | .inl _ => min_le_right ..
  | .inr j => by
    have := le_min (D.level_pos i (.inr j)).le (zero_le_two.trans D.two_le)
    rw [moved]
    linarith [D.two_le]

/-- When two words meet, a variable that ends in the digest gets a weight lo, and one that ends in the list a weight hi. -/
theorem meeting {l : Fin n} {j : Fin n'} (h : D.Meets l j) : ∃ lo hi, lo ≤ hi ∧ D.weight (l + j + 1) (.inr j) ≤ lo ∧
    D.weight (l + j + 1) (.inl l) ≤ hi ∧ ∀ u, u = .inl l ∨ u = .inr j →
      lo + (1 / 2 + 1 / t) * (hi - lo) ≤ D.weight (l + j) u ∧ hi - lo ≤ 3 * (D.moved (l + j + 1) u - D.moved (l + j) u) := by
  have list := D.level_list l j
  have digest := D.level_digest l j
  obtain ⟨low, high⟩ := h
  generalize D.a ^ j.1 * D.b ^ l.1 = w at *
  have scale {x y : ℝ} (h : x ≤ y) : x * w ≤ y * w := mul_le_mul_of_nonneg_right h (by linarith)
  refine ⟨D.b * w, D.a * w, scale (D.lt_one.trans D.one_lt).le, by rw [weight, level_digest_succ, digest], ?_, ?_⟩
  · rw [weight, level_list_succ, list]
    exact max_le (le_mul_of_one_le_right D.a_pos.le low) (min_le_left ..)
  rintro u (rfl | rfl)
  · rw [weight, moved, moved, level_list_succ, list, min_eq_left high.le, min_eq_left (show D.a * w ≤ _ by linarith [scale D.le_two]),
      min_eq_left (show w ≤ 2 * D.M by linarith)]
    exact ⟨le_max_of_le_right (by linarith [scale D.mean]), by linarith [scale D.up]⟩
  · rw [weight, moved, moved, level_digest_succ, digest, min_eq_left high.le, min_eq_left (show D.b * w ≤ _ by linarith [scale D.lt_one.le])]
    exact ⟨by linarith [scale D.mean], by linarith [scale D.down]⟩

end Band
end NearLinearGoldreich.Digest
