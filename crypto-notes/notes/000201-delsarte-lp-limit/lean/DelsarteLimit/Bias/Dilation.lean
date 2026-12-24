import DelsarteLimit.Bias.Differences
import Shared.Algebra.Additive.BalogSzemerediGowers

/-! # Nearly closed under multiplication by an integer (Lemma 12.1, Steps 2 and 3)

We take differences until the set stops growing. By the theorems of Balog–Szemerédi–Gowers and Plünnecke–Ruzsa,
multiplication by `m` then carries much of the last set into a translate of itself. So `φ`, which is large on the last
set, is large on a translate of its dilate. This property passes back through the differences to the first set.

The first theorem is proved in the shared library, and the second in Mathlib. -/

open Finset Pointwise

namespace DelsarteLimit

variable {G : Type*} [AddCommGroup G] {S S' T : Finset G} {φ : G → ℝ} {Q K K' : ℝ} {m L H : ℕ}

/-- The mean of `φ` over some translate of the dilate `m S` is at least `1 / K`. -/
def LargeOnDilate (φ : G → ℝ) (m : ℕ) (K : ℝ) (S : Finset G) : Prop := ∃ v, #S ≤ K * ∑ x ∈ S, φ (m • x - v)

/-- What we use of the absolute value `φ` of a Fourier transform: it lies between `0` and `1`, and if it is large on a
set then it is often large on the differences of that set. -/
structure IsSpectrum (φ : G → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ φ x
  le_one : ∀ x, φ x ≤ 1
  coherent : ∀ (Q : ℝ) (S : Finset G), (∀ x ∈ S, 1 ≤ Q * φ x) → Coherent φ Q S

theorem LargeOnDilate.mono (h : LargeOnDilate φ m K S) (hφ : IsSpectrum φ) (le : K ≤ K') : LargeOnDilate φ m K' S :=
  h.imp fun _ h => h.trans (mul_le_mul_of_nonneg_right le (sum_nonneg fun _ _ => hφ.nonneg _))

/-- From a large subset to the whole set. -/
theorem LargeOnDilate.of_subset (h : LargeOnDilate φ m K T) (hφ : IsSpectrum φ) (hK : 0 ≤ K) (hQ : 0 ≤ Q) (sub : T ⊆ S)
    (size : #S ≤ Q * #T) : LargeOnDilate φ m (Q * K) S := by
  obtain ⟨v, hv⟩ := h
  have more : ∑ x ∈ T, φ (m • x - v) ≤ ∑ x ∈ S, φ (m • x - v) :=
    sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => hφ.nonneg _
  exact ⟨v, by linarith [mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left more hK)) hQ]⟩

variable [DecidableEq G]

/-! ## Step 2: a set that does not grow -/

/-- If `m x - y` takes few values for `x` and `y` in `T`, then one of these values is a good translation.
Here `m • T` is the sumset `T + ⋯ + T`. -/
theorem largeOnDilate_of_few_sums (hφ : IsSpectrum φ) (hT : T.Nonempty) (hK : 0 ≤ K) (hQ : 0 ≤ Q)
    (large : ∀ x ∈ T, 1 ≤ Q * φ x) (few : #(m • T - T) ≤ K * #T) : LargeOnDilate φ m (K * Q) T := by
  have mem {x y : G} (hx : x ∈ T) (hy : y ∈ T) : m • x - y ∈ m • T - T := sub_mem_sub (nsmul_mem_nsmul hx) hy
  -- For each `x`, the points `m x - v` cover `T` as `v` runs through these values.
  have each : ∀ x ∈ T, (#T : ℝ) ≤ Q * ∑ v ∈ m • T - T, φ (m • x - v) := fun x hx =>
    calc (#T : ℝ) ≤ Q * ∑ y ∈ T, φ y := by simpa [mul_sum] using sum_le_sum large
      _ = Q * ∑ v ∈ T.image (m • x - ·), φ (m • x - v) := by rw [sum_image fun _ _ _ _ e => by simpa using e]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun _ => mem hx) fun _ _ _ => hφ.nonneg _) hQ
  -- Sum over `x`, and take the best `v`.
  obtain ⟨v, -, hv⟩ : ∃ v ∈ m • T - T, (#T : ℝ) ≤ K * Q * ∑ x ∈ T, φ (m • x - v) := by
    obtain ⟨x, hx⟩ := hT
    refine exists_le_of_sum_le ⟨_, mem hx hx⟩ ?_
    have total := sum_le_sum each
    rw [← mul_sum, sum_const, nsmul_eq_mul] at total ⊢
    rw [sum_comm]
    linarith [mul_le_mul_of_nonneg_right few (Nat.cast_nonneg #T), mul_le_mul_of_nonneg_left total hK]
  exact ⟨v, hv⟩

/-- A set of large additive energy has a large part that is nearly closed under addition (Theorem 12.2), and
therefore under multiplication by `m` (Theorem 12.3). -/
theorem largeOnDilate_of_addEnergy {E : ℕ} (hφ : IsSpectrum φ) (hS : S.Nonempty) (hQ : 0 ≤ Q)
    (large : ∀ x ∈ S, 1 ≤ Q * φ x) (h : #S ^ 3 ≤ E * addEnergy S S) :
    LargeOnDilate φ m (4 * E * ((2 ^ 14 * E ^ 6) ^ (m + 1) * Q)) S := by
  obtain ⟨T, sub, size, few⟩ := balog_szemeredi_gowers hS (card_additiveQuadruples S ▸ h)
  have hT : T.Nonempty := card_pos.1 (Nat.pos_of_mul_pos_left (hS.card_pos.trans_le size))
  have doubling : #(T - T) ≤ 2 ^ 14 * E ^ 6 * #T := (few.trans (Nat.mul_le_mul_left _ size)).trans_eq (by ring)
  have sums : (#(m • T - T) : ℝ) ≤ (2 ^ 14 * E ^ 6) ^ (m + 1) * #T := by
    have := pluennecke_ruzsa_of_sub (K := 2 ^ 14 * E ^ 6) (B := T) hT (by exact_mod_cast doubling) m 1
    rw [one_nsmul] at this
    exact_mod_cast this
  have part := largeOnDilate_of_few_sums hφ hT (by positivity) hQ (fun x hx => large x (sub hx)) sums
  exact part.of_subset hφ (by positivity) (by positivity) sub (by exact_mod_cast size)

variable [Fintype G]

/-- Step 2. If taking differences enlarges `S` by a factor of at most `H`, we lose only a power of `H`. -/
theorem Popular.largeOnDilate_of_card_le (h : Popular (Q ^ 3) S S') (hφ : IsSpectrum φ) (hS : S.Nonempty) (four : 4 ≤ Q)
    (hH : Q ^ 3 ≤ H) (large : ∀ x ∈ S, 1 ≤ Q * φ x) (stops : #S' ≤ H * #S) :
    LargeOnDilate φ m (H ^ (25 * m + 32) / Q ^ 2) S := by
  have pos : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  have Q_pos : 0 < Q := by linarith
  have Q_le : Q ≤ H := (le_self_pow₀ (by linarith) (by decide)).trans hH
  have four_le := four.trans Q_le
  have energy : (#S : ℝ) ^ 3 ≤ H ^ 3 * addEnergy S S := by
    have stops : (#S' : ℝ) ≤ H * #S := by exact_mod_cast stops
    have : (#S : ℝ) ^ 4 ≤ H ^ 2 * (H * #S) * addEnergy S S :=
      (h.le_addEnergy (by positivity)).trans (by gcongr)
    exact le_of_mul_le_mul_left (by linarith) pos
  refine (largeOnDilate_of_addEnergy (E := H ^ 3) hφ hS Q_pos.le large (by exact_mod_cast energy)).mono hφ ?_
  rw [le_div_iff₀ (by positivity), Nat.cast_pow, show (2 : ℝ) ^ 14 = 4 ^ 7 by norm_num]
  calc _ ≤ (H : ℝ) * H ^ 3 * ((H ^ 7 * (H ^ 3) ^ 6) ^ (m + 1) * H) * H ^ 2 := by gcongr
    _ = _ := by ring

/-! ## Step 3: back to the first set -/

/-- From a popular set of differences `a - b` back to the set itself: fix the best `b`. -/
theorem Popular.largeOnDilate (h : Popular Q S S') (hφ : IsSpectrum φ) (hS : S.Nonempty) (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    (large : LargeOnDilate φ m K S') : LargeOnDilate φ m (K * Q) S := by
  obtain ⟨v, hv⟩ := large
  have pos : (0 : ℝ) < #S' := by exact_mod_cast h.nonempty.card_pos
  have pairs := h.sum_le hQ fun d => hφ.nonneg (m • d - v)
  obtain ⟨b, -, hb⟩ : ∃ b ∈ S, (#S : ℝ) ≤ K * Q * ∑ a ∈ S, φ (m • (a - b) - v) := by
    refine exists_le_of_sum_le hS (le_of_mul_le_mul_left ?_ pos)
    rw [← mul_sum, sum_comm, sum_const, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left pairs hK, mul_le_mul_of_nonneg_left hv (sq_nonneg (#S : ℝ))]
  exact ⟨m • b + v, by simpa only [smul_sub, sub_sub] using hb⟩

/-- The iteration. The group leaves `S` room to grow by a factor `H` fewer than `n` times, and each round cubes `Q`. -/
theorem largeOnDilate_of_card (hφ : IsSpectrum φ) (hL : Fintype.card G < 2 ^ L) (n : ℕ) (hQ : 4 * L ≤ Q) (four : 4 ≤ Q)
    (hH : Q ^ 3 ^ n ≤ H) (large : ∀ x ∈ S, 1 ≤ Q * φ x) (room : Fintype.card G < H ^ n * #S) :
    LargeOnDilate φ m (H ^ (25 * m + 32) / Q ^ 2) S := by
  induction n generalizing Q S with
  | zero => exact absurd (card_le_univ S) (by simpa using room)
  | succ n ih =>
    have hS : S.Nonempty := card_pos.1 (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt room))
    have one : 1 ≤ Q := by linarith
    have Q_pos : 0 < Q := by linarith
    have cube : Q ≤ Q ^ 3 := le_self_pow₀ one (by decide)
    rw [pow_succ', pow_mul] at hH
    obtain ⟨S', popular, large'⟩ := (hφ.coherent Q S large).exists_popular hS hφ.le_one hL hQ four
    obtain stops | grows := le_total #S' (H * #S)
    · have cube_le : Q ^ 3 ≤ H := (le_self_pow₀ (one.trans cube) (by positivity)).trans hH
      exact popular.largeOnDilate_of_card_le hφ hS four cube_le large stops
    · have next := ih (hQ.trans cube) (four.trans cube) hH large'
        (room.trans_le (by rw [pow_succ, mul_assoc]; exact Nat.mul_le_mul_left _ grows))
      refine (popular.largeOnDilate hφ hS (by positivity) (by positivity) next).mono hφ ?_
      exact le_trans (le_of_eq (by field_simp)) (div_le_self (by positivity) one)

/-- If `φ` is often large on the differences of `S`, it is often large on a translate of any dilate of `S`. The loss is
a power of `H` that does not depend on the number `n` of rounds. -/
theorem Coherent.largeOnDilate (h : Coherent φ Q S) (hφ : IsSpectrum φ) (hS : S.Nonempty) (hL : Fintype.card G < 2 ^ L)
    {n : ℕ} (hQ : 4 * L ≤ Q) (four : 4 ≤ Q) (hH : Q ^ 3 ^ (n + 1) ≤ H) (room : Fintype.card G < H ^ n) :
    LargeOnDilate φ m (H ^ (25 * m + 32)) S := by
  have one : 1 ≤ Q := by linarith
  have Q_pos : 0 < Q := by linarith
  have cube : Q ≤ Q ^ 3 := le_self_pow₀ one (by decide)
  rw [pow_succ', pow_mul] at hH
  obtain ⟨S', popular, large⟩ := h.exists_popular hS hφ.le_one hL hQ four
  have next := largeOnDilate_of_card (m := m) hφ hL n (hQ.trans cube) (four.trans cube) hH large
    (room.trans_le (Nat.le_mul_of_pos_right _ popular.nonempty.card_pos))
  refine (popular.largeOnDilate hφ hS (by positivity) (by positivity) next).mono hφ ?_
  exact le_trans (le_of_eq (by field_simp)) (div_le_self (by positivity) (one.trans cube))

end DelsarteLimit
