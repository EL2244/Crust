import LogDepthKeys.Affine.Discount
import LogDepthKeys.Affine.Sumcheck
import LogDepthKeys.Affine.Rounds
import LogDepthKeys.Affine.Consequences
import Shared.LinearAlgebra.GrowthTactic

/-!
# The encoded messages (Theorem 7.8)

Alongside the encoded messages we build a decoding circuit, which computes the extension of the last plain message from
them. The next sender replaces her message by labels of the outputs of this circuit (`exists_extension`), and these by
labels of its inputs (`DecodedBy.through_circuit`). Undoing the two replacements is again a decoding circuit, because
its gates decode themselves (`selfDecoding`).

With `a ≈ L / q` blocks, `M` messages need about `M a` layers, each of which multiplies the number of labels by
`2 ^ O(M w)`. So all messages together multiply the size by `2 ^ O(M³ a w)`, which is `2 ^ O(L)` once `M³ w ≤ q`. This
last inequality is what the discount of Lemma 11.2 provides. As in the paper, `q / w` is about `L ^ (1/16)`, which
allows `L ^ (1/50)` messages.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Filter

variable {ι : Type} [Fintype ι] {n q w M s s' : ℕ} {d d' : ℝ}

theorem AffineEncoding.Sendable.mono {E : AffineEncoding ι M} (h : E.Sendable s d) (hs : s ≤ s') (hd : d ≤ d') :
    E.Sendable s' d' :=
  fun sender => (h sender).imp fun _ ⟨size, depth, same⟩ => ⟨size.trans hs, depth.mono hd, same⟩

theorem AffineEncoding.Decodable.mono {E : AffineEncoding ι M} (h : E.Decodable s d) (hs : s ≤ s') (hd : d ≤ d') :
    E.Decodable s' d' :=
  fun j hj i => (h j hj i).imp fun _ => And.imp_left (·.mono hs hd)

namespace DiscountCode

variable (𝒟 : DiscountCode n q w)

include 𝒟 in
/-- **The construction,** with explicit parameters. After `j` messages the decoding circuit has codeword degree `2 j`,
formulas of depth `9 w j`, size `2 ^ (3 q a + j e)` and `j (3 w + a + 1)` layers. -/
theorem exists_affineEncoding {a e : ℕ} (degree : 2 * M ≤ n) (formulas : 9 * w * M ≤ q) (ha : 1 ≤ a)
    (hι : Fintype.card ι ≤ 2 ^ (q * a)) (he : q + M * (3 * w + a + 1) * (9 * w * M) + 8 * w ^ 2 + 4 ≤ e)
    (hs : 3 * (q * a) + M * e ≤ s) :
    ∃ E : AffineEncoding ι M, E.length = 2 ^ s ∧ E.coins = 2 ^ s * 2 ∧
      E.Decodable (M * 2 ^ s + 2 ^ s * 2 ^ (q + q)) (M * (3 * w + a + 1) * (q + q) : ℕ) := by
  obtain ⟨μ, ext, systematic, sumcheck⟩ := 𝒟.exists_extension ι ha hι
  have hw := 𝒟.one_le
  have size {j} (hj : j ≤ M) : 2 ^ (3 * (q * a) + j * e) ≤ 2 ^ s :=
    Nat.pow_le_pow_right two_pos (le_trans (by gcongr) hs)
  have shallow {j} (hj : j ≤ M) : 9 * w * j ≤ q := (Nat.mul_le_mul_left _ hj).trans formulas
  refine exists_affineEncoding_of_step (fun j S v => Computes (𝒟.gate (2 * j) (9 * w * j)) S (2 ^ (3 * (q * a) + j * e))
    (j * (3 * w + a + 1)) (bitsOf fun y => ext (v y))) ?start (fun j hj S v circuit => ?step)
      fun j hj S v circuit => ?decode
  case start => exact ⟨∅, by simp, Set.forall_mem_range.2 fun _ => .const _⟩
  case step =>
    -- Replace the message by labels of the outputs of the decoding circuit, and then by labels of its inputs.
    have room : 2 ^ (3 * (q * a)) ≤ 2 ^ (3 * (q * a) + j * e) := Nat.pow_le_pow_right two_pos (by omega)
    have byOutputs := ReplacedBy.mono (sumcheck v) subset_rfl room fun _ _ sums =>
      (sums.mono room le_rfl).mono_kind (kind' := 𝒟.gate (2 * j + 2) (9 * w * j + 9 * w))
        fun _ _ h => gate_mono h (by omega) (by omega)
    have rate : j * (3 * w + a + 1) * (9 * w * j + 6 * w + 2) ≤ M * (3 * w + a + 1) * (9 * w * M) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hj.le)
        (by linarith [Nat.mul_le_mul_left (9 * w) (Nat.add_one_le_of_lt hj)])
    have byInputs := (𝒟.selfDecoding (by omega) (shallow hj.le)).through_circuit
      (goal := fun v => bitsOf fun y => ext (v y)) (s' := 3 * (q * a) + (j + 1) * e) (q := q) circuit byOutputs
      (by simp [𝒟.card_cube]) (by linarith)
    exact byInputs.mono subset_rfl (size hj) fun _ _ h => h.mono le_rfl (by linarith)
  case decode =>
    -- Each gate is a formula of depth `2 q`.
    refine ((circuit.mono (size hj) (Nat.mul_le_mul_right _ hj)).circ fun _ _ h =>
      (hasDepth_of_gate h).mono (Nat.add_le_add_right (shallow hj) q)).mono_outputs (Set.range_subset_iff.2 fun i => ?_)
    exact (systematic i).imp fun p hp => funext fun _ => hp _

include 𝒟 in
/-- If `M³ w ≤ q` and `q w ≤ L`, up to constants, then the messages have length `2 ^ (4 L)`. -/
theorem exists_short_affineEncoding {L : ℕ} (degree : 2 * M ≤ n) (rate : 18 * M ^ 3 * w ≤ q) (hints : 20 * (q * w) ≤ L)
    (hι : Fintype.card ι ≤ 2 ^ L) :
    ∃ E : AffineEncoding ι M, E.length ≤ 2 ^ (4 * L) ∧ E.coins ≤ 2 ^ (5 * L) ∧
      E.Decodable (2 ^ (5 * L)) (5 * M * L : ℕ) := by
  have hw := 𝒟.one_le
  have hq : 1 ≤ q := le_trans (by omega) 𝒟.small
  have formulas : 18 * M * w ≤ q := le_trans (by gcongr; exact Nat.le_self_pow three_ne_zero M) rate
  have few : 18 * M ≤ q := (Nat.le_mul_of_pos_right _ hw).trans formulas
  have small : q ≤ q * w := Nat.le_mul_of_pos_right q hw
  obtain ⟨a, ha, enough, tight⟩ : ∃ a, 1 ≤ a ∧ L ≤ q * a ∧ q * a ≤ L + q :=
    ⟨L / q + 1, Nat.succ_pos _, (Nat.lt_mul_div_succ L hq).le, Nat.add_le_add_right (Nat.mul_div_le L q) q⟩
  obtain ⟨E, length, coins, decodable⟩ := 𝒟.exists_affineEncoding (s := 4 * L) degree (by linarith) ha
    (Size.mono hι enough) le_rfl <| by
      linarith [Nat.mul_le_mul_left (3 * w + a + 1) rate, Nat.mul_le_mul_left M 𝒟.large, Nat.mul_le_mul_left w formulas]
  refine ⟨E, length.le, coins.trans_le (Size.mul (b := 1) le_rfl le_rfl (by omega)), decodable.mono ?size ?depth⟩
  case size => exact Size.add (Size.mul (Size.of_le le_rfl) le_rfl le_rfl) (pow_add ..).ge (by omega)
  case depth =>
    have layers : (3 * w + a + 1) * (q + q) ≤ 5 * L := by linarith
    exact Nat.cast_le.2 (by linarith [Nat.mul_le_mul_left M layers])

/-- If `M ≤ L ^ (1/50)` and `2 ^ k` is about `L ^ (1/16)`, then `M³ k = o(2 ^ k)`, because `3 · 16 < 50`. -/
theorem eventually_few_messages (A : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ M, M ^ 50 ≤ (2 ^ 16) ^ (k + 1) → A * k * M ^ 3 ≤ 2 ^ k := by
  have room (e B : ℕ) : ∀ᶠ k : ℕ in atTop, (A * k) ^ e * B ≤ 2 ^ (2 * k) := by growth
  filter_upwards [room 50 (2 ^ 48)] with k room M hM
  refine (Nat.pow_le_pow_iff_left (n := 50) (by omega)).1 ?_
  calc _ = (A * k) ^ 50 * (M ^ 50) ^ 3 := by ring
    _ ≤ (A * k) ^ 50 * (2 ^ (16 * (k + 1))) ^ 3 := by rw [pow_mul]; gcongr
    _ = (A * k) ^ 50 * 2 ^ 48 * 2 ^ (48 * k) := by ring
    _ ≤ 2 ^ (2 * k) * 2 ^ (48 * k) := by gcongr
    _ = _ := by ring

/-- There is a suitable code. As in the paper, `m = 2 ^ k` is the largest power of two below `L ^ (1/16)`. -/
theorem exists_suitable : ∀ᶠ L : ℕ in atTop, ∀ M, M ^ 50 ≤ L →
    ∃ q w, Nonempty (DiscountCode (2 * M) q w) ∧ 18 * M ^ 3 * w ≤ q ∧ 20 * (q * w) ≤ L := by
  obtain ⟨C, hC, codes⟩ := exists_code_hasDiscount
  have room : ∀ᶠ k : ℕ in atTop, 1 ≤ k ∧ 20 * C * k ^ 13 ≤ 2 ^ k := by growth
  have log := Nat.tendsto_log_atTop (by omega : 1 < 2 ^ 16)
  filter_upwards [log.eventually room, log.eventually (eventually_few_messages (36 * C)), eventually_ne_atTop 0]
    with L ⟨hk, room⟩ few hL M hM
  have below := Nat.pow_log_le_self (2 ^ 16) hL
  have one := few 1 (Nat.pow_pos (by omega))
  replace few := few M (hM.trans (Nat.lt_pow_succ_log_self (by omega) L).le)
  generalize Nat.log (2 ^ 16) L = k at *
  have hCk : k ≤ C * k := Nat.le_mul_of_pos_left k hC
  obtain ⟨K, Γ, _, _, _, _, 𝒞, χ, hχ, cube, discount⟩ := codes k hk (2 * M)
    (by linarith [Nat.mul_le_mul (hk.trans hCk) (Nat.le_self_pow three_ne_zero M)])
  -- The ratio `q / w` is about `m / k`, and `q` is at most `m⁸ k⁶`.
  have ratio {B : ℕ} (h : B * (C * k) + k ≤ 2 ^ k) :
      B * (C * (2 ^ k * k) ^ 7) ≤ (2 ^ k * k) ^ 6 * (2 ^ k * (2 ^ k - k)) :=
    calc _ = (2 ^ k * k) ^ 6 * (2 ^ k * (B * (C * k))) := by ring
      _ ≤ _ := by gcongr; omega
  have hq : (2 ^ k * k) ^ 6 * (2 ^ k * (2 ^ k - k)) ≤ (2 ^ k) ^ 8 * k ^ 6 :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))).trans_eq (by ring)
  refine ⟨_, _, ⟨K, Γ, 𝒞, χ, hχ, cube, ratio (by linarith), hq.trans ?large, discount⟩, ratio (by linarith), ?hints⟩
  case large =>
    calc _ = 1 ^ 2 * (2 ^ k) ^ 8 * k ^ 6 := by ring
      _ ≤ C ^ 2 * (2 ^ k) ^ 14 * k ^ 14 := by have := Nat.two_pow_pos k; gcongr <;> omega
      _ = _ := by ring
  case hints =>
    calc _ ≤ 20 * ((2 ^ k) ^ 8 * k ^ 6 * (C * (2 ^ k * k) ^ 7)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq)
      _ = 20 * C * k ^ 13 * (2 ^ k) ^ 15 := by ring
      _ ≤ 2 ^ k * (2 ^ k) ^ 15 := by gcongr
      _ ≤ L := by rwa [← pow_succ', pow_right_comm]

end DiscountCode

/-- **Theorem 7.8**, for messages of at most `2 ^ L` bits. -/
theorem eventually_affineEncoding : ∀ᶠ L : ℕ in atTop, ∀ (M : ℕ) (ι : Type) [Fintype ι], M ^ 50 ≤ L →
    Fintype.card ι ≤ 2 ^ L → ∃ E : AffineEncoding ι M, E.length ≤ 2 ^ (4 * L) ∧ E.coins ≤ 2 ^ (5 * L) ∧
      E.Decodable (2 ^ (5 * L)) (5 * M * L : ℕ) :=
  DiscountCode.exists_suitable.mono fun _ codes M _ _ hM hι =>
    let ⟨_, _, ⟨𝒟⟩, rate, hints⟩ := codes M hM
    𝒟.exists_short_affineEncoding le_rfl rate hints hι

/-- The same with one constant for all bounds, which is the form in which the protocol uses it. -/
theorem exists_affineEncoding : ∃ C : ℕ, ∀ (M L : ℕ) (ι : Type) [Fintype ι], (M + 2) ^ C ≤ L → Fintype.card ι ≤ 2 ^ L →
    ∃ E : AffineEncoding ι M, E.length ≤ 2 ^ (C * L) ∧ E.coins ≤ 2 ^ (C * L) ∧
      E.Decodable (2 ^ (C * L)) (C * M * L : ℕ) := by
  obtain ⟨L₀, encodings⟩ := eventually_affineEncoding.exists_forall_of_atTop
  refine ⟨L₀ + 50, fun M L ι _ hL hι => ?_⟩
  have le {i : ℕ} (h : i ≤ L₀ + 50) : (M + 2) ^ i ≤ L := (Nat.pow_le_pow_right (by omega) h).trans hL
  obtain ⟨E, length, coins, decodable⟩ := encodings L ((Nat.lt_pow_self (by omega)).le.trans (le (by omega))) M ι
    ((Nat.pow_le_pow_left (by omega) 50).trans (le (by omega))) hι
  exact ⟨E, Size.mono length (by gcongr; omega), Size.mono coins (by gcongr; omega),
    decodable.mono (Size.mono le_rfl (by gcongr; omega)) (by gcongr; omega)⟩

/-- **Theorem 7.8 and Corollary 7.9 (a).** -/
theorem affine_messages : AffineMessages := by
  refine ⟨230, ?_⟩
  filter_upwards [((tendsto_add_atTop_nat 1).comp (Nat.tendsto_log_atTop one_lt_two)).eventually
    eventually_affineEncoding, eventually_ge_atTop 16] with N encodings hN M hM
  -- Round `log N` up to an integer `L`.
  have fits : Fintype.card (Fin N) ≤ 2 ^ (Nat.log 2 N + 1) := by simpa using (Nat.lt_pow_succ_log_self one_lt_two N).le
  have tight : 2 ^ (Nat.log 2 N + 1) ≤ N * 2 := Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 (by omega))
  have few : M ^ 50 ≤ Nat.log 2 N + 1 := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos M.cast_nonneg (Real.logb_two_natCast_nonneg N) (by norm_num)] at hM
    exact_mod_cast hM.trans (Real.logb_lt_natLog_two_add_one N).le
  have logarithmic : (Nat.log 2 N + 1 : ℕ) ≤ 2 * Real.logb 2 N := by
    push_cast
    linarith [Real.natLog_two_le_logb N, Real.one_le_logb (x := N) one_lt_two (mod_cast (by omega))]
  have positive := (Nat.log 2 N).add_one_pos
  rw [Function.comp_apply] at encodings
  generalize Nat.log 2 N + 1 = L at *
  have polynomial {k} (hk : k ≤ L * 115) : 2 ^ k ≤ N ^ 230 :=
    calc _ ≤ (2 ^ L) ^ 115 := (Nat.pow_le_pow_right two_pos hk).trans (pow_mul ..).le
      _ ≤ (N * N) ^ 115 := Nat.pow_le_pow_left (tight.trans (Nat.mul_le_mul_left N (by omega))) _
      _ = _ := by ring
  obtain ⟨E, length, coins, decodable⟩ := encodings M (Fin N) few fits
  have hM : M ≤ L := (Nat.le_self_pow (by omega) M).trans few
  have sendable := E.sendable (L := 5 * L) (by omega) (Size.mono fits (by omega)) coins (Size.mono length (by omega))
  refine ⟨E, length.trans ?_, coins.trans (polynomial (by omega)), sendable.mono (polynomial (by omega)) ?_,
    decodable.mono (polynomial (by omega)) ?_⟩
  · calc _ ≤ (N * 2) ^ 4 := (pow_mul' ..).trans_le (Nat.pow_le_pow_left tight 4)
      _ = N ^ 4 * 16 := by ring
      _ ≤ N ^ 4 * N := by gcongr
  · push_cast
    linarith
  · push_cast
    nlinarith [M.cast_nonneg (α := ℝ), L.cast_nonneg (α := ℝ)]

end LogDepthKeys
