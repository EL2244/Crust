import DecodingToLWE.BinaryProblems.FewErrors
import DecodingToLWE.LongLists.BatchEncryption
import DecodingToLWE.LongLists.FromPolylogDecoding.ErrorPositions
import DecodingToLWE.LongLists.FromPolylogDecoding.Segments

/-! # Short keys from Polylog-Decoding (Lemma 9.2, Step 2)

With so few errors, a pad needs only polylogarithmically many summands. The tree may then have a depth of almost `j`, and the
key may have almost j² bits. The condition κ > 1 / (2α - 1) says that a list of the error positions fits into that many bits while
it gives far more than `j` bits of security.

All quantities are written as powers of one large number `s`: there are s ^ G segments, `j` is about s ^ Q, the code has length
2 ^ (s ^ Λ), and there are at most s ^ T errors. -/

noncomputable section
namespace DecodingToLWE
open Classical Filter
local prefix:max "#" => Fintype.card
local notation "𝔽" => ZMod 2

namespace ErrorPositions

private theorem two_pow_le {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right two_pos h

/-- There is a length with the logarithm `l` that exceeds a multiple of `g` by one. -/
theorem exists_length {g l : ℕ} (g0 : 0 < g) (small : g + 1 < 2 ^ l) :
    ∃ y, 2 ^ l ≤ g * y + 1 ∧ g * y + 1 ≤ 2 ^ (l + 1) ∧ Nat.log 2 (g * y + 1) = l := by
  have above := Nat.lt_mul_div_succ (2 ^ l) g0
  have below : g * (2 ^ l / g + 1) + 1 < 2 ^ (l + 1) := by have := Nat.mul_div_le (2 ^ l) g; rw [mul_add, pow_succ]; omega
  exact ⟨_, by omega, below.le, Nat.log_eq_of_pow_le_of_lt_pow (by omega) below⟩

variable [Subroutines]

/-- LPN whose secret has at most `t` ones in `g` blocks of length `y` gives a key whose segments list `h` positions of `k`
bits. -/
theorem exists_firstLayer {g y t h j k L : ℕ} {p : ℝ} (rate : Correctable p k)
    (lpn : ∀ (m : Type) [Fintype m], #m ≤ L → ProgramHard (sparseSecretLPN m (Fin g × Fin y) t p).adv L) (ht : t < g * y)
    (length : g * y + 1 ≤ 2 ^ k) (share : 3 * t ≤ h * g) (few : g * 2 ≤ 2 ^ h) (bits : k * h ≤ j * 20) (deep : 7 * k + 2 ≤ j)
    (large : 2 * k + 3 ≤ 2 ^ k) (hL : (2 ^ j) ^ 20 ≤ L) : Nonempty (FirstLayer g (g * y) j ((2 ^ j) ^ 20) L) := by
  have : NeZero g := ⟨by rintro rfl; omega⟩
  have : NeZero y := ⟨by rintro rfl; omega⟩
  obtain ⟨Seg, _, code, key, injective, values, dense⟩ := exists_segments (Z := Fin y) (by rw [Fintype.card_fin]; omega) share few
  obtain ⟨I, _, vote, δ, votes, hI, hδ⟩ := rate.votes
  have := Nat.le_mul_of_pos_left y (NeZero.pos g)
  have := Nat.le_mul_of_pos_right g (NeZero.pos y)
  have le : 2 ^ k ≤ 2 ^ j := two_pow_le (by omega)
  replace hI := hI.trans (Nat.pow_le_pow_left le 4)
  replace values : #Seg ≤ (2 ^ j) ^ 20 := values.trans <|
    (Nat.pow_le_pow_left (show #(Fin y) + 1 ≤ 2 ^ k by rw [Fintype.card_fin]; omega) h).trans
      (by rw [← pow_mul, ← pow_mul]; exact two_pow_le bits)
  have sure : g * (g * y) * 5 ≤ 2 ^ 2 ^ k :=
    calc _ ≤ 2 ^ k * 2 ^ k * 2 ^ 3 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      _ ≤ _ := by rw [← pow_add, ← pow_add]; exact two_pow_le (by omega)
  obtain ⟨two, hg, hn, hy⟩ : 2 ≤ 2 ^ j ∧ g ≤ 2 ^ j ∧ g * y ≤ 2 ^ j ∧ y ≤ 2 ^ j := by omega
  exact ⟨firstLayer code injective dense (lpn _ (le_trans (by poly) hL)) votes ⟨hδ, sure⟩
    (by simp only [Fintype.card_prod, Fintype.card_fin]; omega) deep values ⟨two, hg, hn, by rwa [Fintype.card_fin], hI⟩⟩

/-- The decoding problem that is used for the base `s`. It is far harder than 2 ^ j, and yet its errors fit into the key. -/
theorem exists_instances {κ μ D : ℕ} (hard : PolylogDecodingForPrograms κ μ D) (D0 : 0 < D) (lt : μ < κ) (gap : κ + D < 2 * μ) :
    ∃ G Q Λ T, T + Λ ≤ G + Q ∧ Λ + 5 ≤ Q ∧ 0 < Λ ∧ (0 < G ∧ G < Q) ∧ ∀ᶠ s in atTop, ∃ t y, t ≤ s ^ T ∧ t ^ 2 < s ^ G * y ∧
      s ^ G * y + 1 ≤ 2 ^ s ^ Λ ∧ ProgramHard (decoding (s ^ G * y + 1) t).adv (2 ^ s ^ (Q + 2)) := by
  obtain ⟨G, hG⟩ : ∃ G, G + 2 + 2 = 8 * μ := ⟨8 * μ - 4, by omega⟩
  obtain ⟨n₀, hard⟩ := eventually_atTop.1 hard
  refine ⟨G, G + 2, 8 * D + 1, 8 * κ, by omega, by omega, by omega, by omega, ?_⟩
  filter_upwards [Large.pow_le_two_pow 1 (8 * κ * 2 + 2), eventually_ge_atTop (n₀ + 2)] with s big large
  replace big := (one_mul _).ge.trans (big.trans (two_pow_le (Nat.le_self_pow (show 8 * D ≠ 0 by omega) s)))
  obtain ⟨y, lo, hi, log⟩ := exists_length (l := s ^ (8 * D)) (Nat.pow_pos (n := G) (show 0 < s by omega))
    (le_trans (show s ^ G + 1 + 1 ≤ _ by poly) big)
  replace big := big.trans lo
  have swap (k) : (s ^ (8 * D)) ^ k = (s ^ (8 * k)) ^ D := by rw [← pow_mul, ← pow_mul, mul_right_comm]
  obtain ⟨t, -, few, hard⟩ := hard _ (le_trans (le_trans (by omega) (Nat.le_self_pow (by omega) s)) big)
  rw [log, swap] at few hard
  replace few := (Nat.pow_le_pow_iff_left D0.ne').1 few
  have sparse : t ^ 2 + 2 ≤ s ^ G * y + 1 := le_trans (by poly) big
  exact ⟨t, y, few, by omega, hi.trans (two_pow_le (by poly)), hard _ (by rw [hG])⟩

end ErrorPositions

open ErrorPositions in
/-- **Polylog-Decoding gives short keys.** -/
theorem PolylogDecodingForPrograms.shortKeys [Subroutines] {κ μ D : ℕ} (hard : PolylogDecodingForPrograms κ μ D) (D0 : 0 < D)
    (lt : μ < κ) (gap : κ + D < 2 * μ) : ShortKeys := by
  intro R C R0 hC
  obtain ⟨G, Q, Λ, T, fits, hΛ, Λ0, hG, instances⟩ := exists_instances hard D0 lt gap
  obtain ⟨p, A, n₀, p0, p1, A0, lpn⟩ := constant_noise_lpn 1
  obtain ⟨d, rate⟩ := Correctable.of_lt_half p0 p1
  obtain ⟨u₀, lists⟩ := eventually_atTop.1 (hard.lists D0 (by omega) C)
  obtain ⟨k₀, slow⟩ := eventually_atTop.1 (Large.pow_le_two_pow 5 1)
  obtain ⟨M, hM⟩ : ∃ M, (Q + 2) * κ = M := ⟨_, rfl⟩
  filter_upwards [Large.base (E := Q) (by omega) (instances.and ((Large.pow_le_two_pow 1 (2 * Q + 2 * M + 5)).and
    (eventually_ge_atTop (n₀ + k₀ + d + R + C * A + 2)))), eventually_ge_atTop (u₀ + 1)]
    with j ⟨s, ⟨⟨t, y, ht, sparse, short, decoding⟩, big, s_large⟩, lo, _, hi⟩ j_large
  replace hi := hi.le
  rw [one_mul] at big
  obtain ⟨two, _, _⟩ : 2 ≤ s ∧ R ≤ s ∧ C * A ≤ s := by omega
  have g0 : 0 < s ^ G := Nat.pow_pos (by omega)
  have j0 : 0 < j := by omega
  -- The number of summands is polynomial in `s`, so it may be raised to the number of segments.
  have logs : (j * R) ^ κ ≤ s ^ M := by rw [← hM, pow_mul]; exact Nat.pow_le_pow_left (by poly) κ
  have tree : (j ^ 2 * (2 * ((j * R) ^ κ) ^ 2) + 1) ^ s ^ G ≤ 2 ^ j :=
    (Nat.pow_le_pow_left (le_trans (by poly) big) _).trans (by rw [← pow_mul]; exact two_pow_le (le_trans (by poly) lo))
  refine ⟨s ^ G, 2 * ((j * R) ^ κ) ^ 2, g0, by positivity, tree, ?key, ?pads⟩
  case pads =>
    refine .of_polynomial R0 (by omega) (le_trans ?_ ((Nat.le_self_pow g0.ne' _).trans tree))
      (lists _ ?_ _ _ (by rw [Nat.log_pow one_lt_two]) le_rfl)
    · exact (Nat.le_mul_of_pos_left _ (Nat.pow_pos j0)).trans (Nat.le_succ _)
    · exact le_trans (by omega) ((Nat.le_mul_of_pos_right j R0).trans Nat.lt_two_pow_self.le)
  case key =>
    have deep : 7 * s ^ Λ + 2 ≤ j := le_trans (by poly) lo
    have twice : 2 * (s ^ G * y + 1) ≤ 2 ^ j := le_trans (by rw [pow_succ]; omega) (two_pow_le (show s ^ Λ + 1 ≤ j by omega))
    have level : ((2 ^ j) ^ C) ^ A ≤ 2 ^ s ^ (Q + 2) := by
      rw [← pow_mul, ← pow_mul]; exact two_pow_le (by poly)
    have long : s ≤ s ^ G * y := by
      rcases Nat.eq_zero_or_pos y with rfl | y0
      exacts [by omega, le_trans (by poly) (Nat.le_mul_of_pos_right _ y0)]
    replace lpn := fun (m N : Type) [Fintype m] [Fintype N] card (hm : #m ≤ (2 ^ j) ^ C) =>
      lpn (s ^ G * y + 1) (by omega) t _ m N (by omega) card (twice.trans (Nat.le_self_pow (by omega) _)) hm
        (decoding.mono (by positivity) level)
    -- A segment lists three times its share of the errors, and `s` more.
    have bits : s ^ Λ * (3 * (t / s ^ G + 1) + s) ≤ j * 20 := by
      have share : s ^ Λ * (t / s ^ G) ≤ s ^ Q := Nat.le_of_mul_le_mul_left (by
        rw [mul_left_comm, ← pow_add]
        exact (Nat.mul_le_mul_left _ ((Nat.mul_div_le t (s ^ G)).trans ht)).trans (by poly)) g0
      have more : s ^ Λ * s ≤ s ^ Q := by poly
      rw [mul_add, mul_left_comm, mul_add]
      omega
    have share : 3 * t ≤ (3 * (t / s ^ G + 1) + s) * s ^ G := by
      have := Nat.lt_mul_div_succ t g0
      rw [add_mul, mul_assoc, mul_comm _ (s ^ G)]
      omega
    have : s ≤ s ^ Λ := Nat.le_self_pow Λ0.ne' s
    have := Nat.le_self_pow two_ne_zero t
    replace slow := slow (s ^ Λ) (by omega)
    rw [pow_one] at slow
    exact ⟨s ^ G * y, p, by omega,
      exists_firstLayer (rate.mono (by omega)) (fun m _ hm => (lpn m _ (by simp) hm).1) (by omega) short share
        (le_trans (by poly) (big.trans (two_pow_le (Nat.le_add_left ..)))) bits deep (by omega)
        (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega)),
      rate.mono (by omega), fun m _ hm => (lpn m _ (by simp) hm).2⟩

end DecodingToLWE
