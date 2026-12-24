import DecodingToLWE.LongLists.BatchEncryption
import DecodingToLWE.LongLists.FromExpDecoding.MarkedParts
import DecodingToLWE.LongLists.FromExpDecoding.TinyProblems
import DecodingToLWE.Translation.Stages

/-! # Short keys from Exp-Decoding (Lemma 9.2, Step 3)

To resist attacks of size z ^ C, take a decoding problem whose number of errors is a large multiple of j = log z. Its key is
cut into segments of O(j) bits. So the number of segments is a constant that depends on C, and nothing else does. With a
constant number of segments the pads may have a small power of z summands, and Binary-Lists provides those. -/

noncomputable section
namespace DecodingToLWE
open Classical Filter
variable [Subroutines]

/-- For a constant number `g` of segments, Binary-Lists gives pads with few enough summands, namely z ^ (1 / 2g). -/
theorem BinaryListsForPrograms.few_summands (binary : BinaryListsForPrograms) {g R C : ℕ} (g0 : 0 < g) (R0 : 0 < R) (hC : 2 ≤ C) :
    ∀ᶠ j in atTop, ∃ w, 0 < w ∧ (j ^ 2 * w + 1) ^ g ≤ 2 ^ j ∧ BinaryListsAreHard (j * R) w ((2 ^ j) ^ C) := by
  obtain ⟨u₀, binary⟩ := binary (R * (4 * g)) C
  obtain ⟨i₀, slow⟩ := eventually_atTop.1 (Large.pow_le_two_pow ((4 * g) ^ 2 + 1) 2)
  filter_upwards [eventually_ge_atTop ((i₀ + 1) * (2 * g)), eventually_ge_atTop u₀] with j large large'
  have hi₀ : i₀ + 1 ≤ j / (2 * g) := (Nat.le_div_iff_mul_le (by omega)).2 large
  have above := Nat.lt_mul_div_succ j (show 0 < 2 * g by omega)
  have below := Nat.mul_div_le j (2 * g)
  have le := Nat.div_le_self j (2 * g)
  generalize j / (2 * g) = i at hi₀ above below le
  replace above : j ≤ 4 * g * i := by linarith only [above, Nat.mul_le_mul_left g (show 1 ≤ i by omega)]
  have digits : j ^ 2 + 1 ≤ 2 ^ i :=
    le_trans (by linarith only [Nat.pow_le_pow_left above 2, Nat.pow_le_pow_left (show 1 ≤ i by omega) 2]) (slow i (by omega))
  have rows : u₀ ≤ 2 ^ (j * R) := large'.trans ((Nat.le_mul_of_pos_right j R0).trans Nat.lt_two_pow_self.le)
  refine ⟨2 ^ i, Nat.two_pow_pos i, ?_, .of_polynomial R0 hC (Nat.pow_le_pow_right two_pos le) (binary _ rows _ _ ?_ le_rfl)⟩
  · calc (j ^ 2 * 2 ^ i + 1) ^ g ≤ (2 ^ i * 2 ^ i) ^ g :=
          Nat.pow_le_pow_left (by linarith only [Nat.mul_le_mul_right (2 ^ i) digits, Nat.two_pow_pos i]) g
      _ ≤ 2 ^ j := by rw [← pow_add, ← pow_mul]; exact Nat.pow_le_pow_right two_pos (by linarith only [below])
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by linarith only [Nat.mul_le_mul_left R above])

/-- A hard subset sum with `g j` lists of five parts each gives a key of `g` segments with `5 ^ j` values. -/
theorem MarkedParts.exists_firstLayer {g j y n k r w L : ℕ} [NeZero (5 * y)]
    (hard : ProgramHard (subsetSumIn (Fin r → ZMod 2) (Fin w) (ZMod (5 * y))).adv (L ^ 30)) (g0 : 0 < g) (lists : w ≤ g * j)
    (rows : g * j * y + g * n ≤ r) (tiny : r ≤ 2 ^ k) (deep : 23 * (k + 1) ^ 2 ≤ j) (hL : 2 ^ j ≤ L) :
    n ≤ 2 ^ j ∧ Nonempty (FirstLayer g n j ((2 ^ j) ^ 20) L) := by
  have y0 : 0 < y := by have := NeZero.ne (5 * y); omega
  have : NeZero y := ⟨y0.ne'⟩
  have := Nat.le_self_pow two_ne_zero (k + 1)
  obtain ⟨_, _, _, _, _⟩ : 5 ≤ 2 ^ j ∧ g ≤ 2 ^ j ∧ j ≤ 2 ^ j ∧ y ≤ 2 ^ j ∧ n ≤ 2 ^ j := by
    have : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right two_pos (by omega)
    have : j < 2 ^ j := Nat.lt_two_pow_self
    have := Nat.le_mul_of_pos_right g (show 0 < j by omega)
    have := Nat.le_mul_of_pos_right (g * j) y0
    have := Nat.le_mul_of_pos_left y (show 0 < g * j by omega)
    have := Nat.le_mul_of_pos_left n g0
    omega
  obtain ⟨_, _, _, _⟩ : g ≤ L ∧ j ≤ L ∧ y ≤ L ∧ n ≤ L := by omega
  refine ⟨‹_›, ⟨firstLayer (S := Fin j) (Q := Fin 5) (R := Fin y)
    (hard.subsetSum_mono (by simpa using rows) (by simpa using lists) (by simp [ZMod.card]) (by omega) (by poly)) ?_ deep ?_ ?_⟩⟩
  all_goals simp only [Fintype.card_prod, Fintype.card_fin]
  · omega
  · rw [← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_left (by norm_num) j
  · omega

/-- **Exp-Decoding and Binary-Lists give short keys.** -/
theorem ExpDecodingForPrograms.shortKeys {β : ℝ} (hard : ExpDecodingForPrograms β) (hβ : 1 < β)
    (binary : BinaryListsForPrograms) : ShortKeys := by
  intro R C R0 hC
  obtain ⟨h, h0, subsetSum⟩ := hard.subsetSum hβ
  obtain ⟨c, c0, lpn⟩ := hard.lpn hβ
  -- LPN comes from decoding `c C j` errors. The first layer must hold its secrets, so it comes from a much larger number `G j`.
  obtain ⟨G₀, longer⟩ := eventually_atTop.1 (halfLength_mul hβ (4 * h) (c * C))
  obtain ⟨a, ha⟩ : ∃ a, G₀ + C * 30 ≤ a := ⟨_, le_rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = h * a := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = 2 * h * G := ⟨_, rfl⟩
  have aG : a ≤ G := (Nat.le_mul_of_pos_left _ h0).trans hG.ge
  have G0 : 0 < G := by omega
  have g0 : 0 < g := hg ▸ Nat.mul_pos (by omega) G0
  have cC : 0 < c * C := Nat.mul_pos c0 (by omega)
  have errors {m : ℕ} (m0 : 0 < m) {p : ℕ → Prop} (H : ∀ᶠ t in atTop, p t) : ∀ᶠ j in atTop, p (m * j) :=
    (tendsto_id.const_mul_atTop' m0).eventually H
  filter_upwards [errors G0 subsetSum, errors cC (lpn (c * C * 3) (by omega)), halfLength_log β G0,
    binary.few_summands g0 R0 (show 2 ≤ C by omega), eventually_ge_atTop 2]
    with j subsetSum ⟨n, hn, lpn⟩ ⟨k, tiny, deep⟩ ⟨w, w0, tree, lists⟩ large
  have two : 2 ≤ 2 ^ j := Nat.le_self_pow (by omega) 2
  obtain ⟨y, _, half, subsetSum⟩ := subsetSum (j * a) (by rw [hG]; ring)
  have rows : g * j * y + g * n ≤ halfLength β (G * j) := by
    rw [hg]; linarith only [half, longer G (by omega) j, Nat.mul_le_mul_left (h * G) hn]
  have level : ((2 ^ j) ^ C) ^ 30 ≤ 2 ^ (j * a) := by rw [pow_mul 2 j a]; poly
  obtain ⟨small, first⟩ := MarkedParts.exists_firstLayer (subsetSum.mono (by positivity) level) g0
    (le_of_eq (by rw [hg]; ring)) rows tiny deep (by poly)
  rw [show c * C * j / c = j * C by rw [mul_assoc, Nat.mul_div_cancel_left _ c0, mul_comm], pow_mul] at lpn
  have bias : c * C * j ≤ c * C * 3 * (j / 2) := by rw [mul_assoc _ 3]; exact Nat.mul_le_mul_left _ (by omega)
  exact ⟨g, w, g0, w0, tree, ⟨n, _, small, first, (Correctable.of_bias (j / 2)).mono (by omega), lpn _ bias⟩, lists⟩

end DecodingToLWE
