import ArbitraryGates.Level
import ArbitraryGates.Recursion.Oracle

/-! # All levels (Corollary 9.3)

From one level to the next the addresses become `L` times as long, and the cost per bit grows only by a factor of
O(log L). The accuracy per bit stays the same, so the errors do not build up.

We have no control over the number of blocks that a predictor handles. So everything is stated for all multiples of
some number of blocks or arrays. The paper uses powers of two for this purpose. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {K L T b j l x κ κ' : ℕ}

theorem addressLength_eq (L j : ℕ) : addressLength L j = L ^ 14 * L ^ (j + 1) := by rw [addressLength]; ring

/-- The level with the address length `b` has lucky guessers, with `K` gates for each bit of the words. For ν such bits
their chance is 2^(-2ν/L¹⁵). -/
def IsLuckyLevel (L b K : ℕ) : Prop :=
  ∃ T > 0, ∀ n, HasLuckyGuesser (sortEach (Fin (n * T)) (2 * 2 ^ b) (3 * b) (Word (128 * L * b)))
    (n * T * (2 * 2 ^ b) * (K * (128 * L * b))) (n * T * (2 * 2 ^ b) * (256 * (b / L ^ 14)))

/-- The paper's hypothesis (Predictors) makes a level lucky. -/
theorem isLuckyLevel_of_predictor {predictor : Keys L j T × Words L j T × Words L j T → F2} (base : 0 < L)
    (blocks : 0 < T) (circuit : HasCirc predictor (K * len (Words L j T)))
    (correlated : (2 : ℝ) ^ (-(len (Words L j T) / L ^ 15 : ℝ)) ≤ correlation predictor (sortingForm L j T)) :
    IsLuckyLevel L (addressLength L j) (2 * K + 14) := by
  have length : len (Words L j T) = 128 * (T * blockLength L j * L ^ (j + 1)) * L ^ 15 := by
    lengths
    rw [wordLength, addressLength]
    ring
  have pos : 0 < len (Words L j T) := by rw [length, blockLength]; positivity
  rw [length, Nat.cast_mul, Nat.cast_pow, mul_div_cancel_right₀ _ (by positivity), Real.rpow_neg two_pos.le,
    Real.rpow_natCast, ← one_div] at correlated
  have guesser := guesser_of_predictor circuit correlated
  refine ⟨T, blocks, fun n => (guesser.copies finProdFinEquiv).mono ?_ ?_⟩
  · lengths at pos ⊢
    rw [blockLength, wordLength] at pos ⊢
    linarith [Nat.mul_le_mul_left n (Nat.succ_le_of_lt pos)]
  · rw [Nat.div_eq_of_eq_mul_right (by positivity) (addressLength_eq L j), blockLength, Fintype.card_fin]
    linarith

/-- Signed sums route at the address length `b` with `κ` gates per bit, if the number of arrays is divisible enough. -/
def RoutesInBulk (L b κ : ℕ) : Prop := ∃ G > 0, ∀ n > 0, RoutesCheaply L b κ (n * G)

theorem RoutesInBulk.mono (h : RoutesInBulk L b κ) (le : κ ≤ κ') : RoutesInBulk L b κ' :=
  h.imp fun _ h => ⟨h.1, fun n pos => (h.2 n pos).mono le⟩

/-- **The bottom of the recursion.** An array has a constant size, so some circuit routes it exactly. -/
theorem exists_routesInBulk (base : 0 < L) (pos : 0 < b) : ∃ κ, RoutesInBulk L b κ := by
  obtain ⟨s, routes⟩ := exists_routes b (64 * (L * b)) (b / (4 * L))
  exact ⟨s + 1, 1, one_pos, fun n _ => Approximable.mono (routes _ _) (by cost [s.le_add_right 1]) le_rfl⟩

/-- **One step of the recursion** multiplies the address length by `L`, and the cost per bit only by O(log L). -/
theorem RoutesInBulk.next (h : RoutesInBulk L b κ) (lucky : IsLuckyLevel L (L * b) K) (power : L = 2 ^ l)
    (large : 128 ≤ l) (length : b = L ^ 14 * x) (long : 7 ≤ b) (cheap : K + 8 ≤ κ) :
    RoutesInBulk L (L * b) (2 ^ 233 * l * κ) := by
  obtain ⟨G, _, routes⟩ := h
  obtain ⟨T, _, lucky⟩ := lucky
  obtain ⟨pos, gain⟩ : 0 < L ∧ 0 < x := by constructor <;> exact Nat.pos_of_ne_zero (by rintro rfl; omega)
  have base : 4 ∣ L := power ▸ pow_dvd_pow 2 (by omega : 2 ≤ l)
  have more : L * b / L ^ 14 = L * x := Nat.div_eq_of_eq_mul_right (by positivity) (by rw [length]; ring)
  refine ⟨4 * L ^ 6 * T * G, by positivity, fun n _ => ?_⟩
  have : Nonempty (Fin (n * (4 * L ^ 6 * T * G))) := ⟨0, by positivity⟩
  -- With the level below as an oracle, a program routes the new level.
  obtain ⟨O, price, rate, R, removable⟩ := (routes (4 * n * T * 2 ^ (L * b - b)) (by positivity)).exists_oracle
    base length long (by positivity) (by omega)
  obtain ⟨F, runs, close⟩ := one_level (T := Fin (n * (4 * L ^ 6 * T * G))) (x := L * x) R
    { power := ⟨l, large, power⟩
      length := by rw [length]; ring
      long := Nat.le_mul_of_pos_right L gain
      calls := ⟨4 * n * T * G, show 4 ≤ _ by cost, by lengths; ring, by ring⟩ }
    (by lengths; ring) rfl (by rw [← rate]; ring) <| (lucky (2 * n * L ^ 6 * G)).mono
      (Nat.mul_le_mul (by lengths; linarith) (by linarith [Nat.mul_le_mul_right (L * (L * b)) (show K ≤ κ by omega)]))
      (by rw [more]; lengths; linarith)
  rw [RoutesCheaply, more, Nat.mul_div_assoc L (dvd_length base length)]
  rw [Fintype.card_fin] at runs close
  generalize positions : n * (4 * L ^ 6 * T * G) * 2 ^ (L * b) = N at *
  -- It costs as much as O(L⁷) calls, and their accuracies add up to more than we need.
  obtain ⟨total, accuracy⟩ : 2 ^ (129 + l * 7) * O.price = 2 ^ 129 * (N * (κ * (64 * (L * (L * b))))) ∧
      2 ^ (129 + l * 7) * (4 * n * T * 2 ^ (L * b - b) * G * 2 ^ b * x) = 2 ^ 129 * (N * (L * x)) := by
    rw [pow_add, pow_mul 2 l, ← power, price, ← positions, ← Nat.pow_sub_mul_pow 2 (Nat.le_mul_of_pos_left b pos)]
    constructor <;> ring
  have : 0 < N * (L * x) := by rw [← positions]; positivity
  -- Removing them costs the factor log L.
  obtain ⟨F', size, close'⟩ := removable (129 + l * 7) (runs.le (by rw [total]; linarith))
  refine ⟨F', size.mono ?_, (close'.mono (by omega)).trans close⟩
  rw [total]
  linarith [Nat.mul_le_mul_right (N * (κ * (64 * (L * (L * b))))) (show 129 + l * 7 + 1 ≤ 16 * l by omega)]

/-- **Corollary 9.3.** If the first `t` levels are lucky, the last is routed with O((C log L)ᵗ K) gates per bit. The
constant `C` does not depend on `L`. -/
theorem all_levels : ∃ C, ∀ l ≥ 128, ∀ L, L = 2 ^ l → ∃ κ, ∀ K t,
    (∀ j ≥ 1, j ≤ t → IsLuckyLevel L (addressLength L j) K) →
    RoutesInBulk L (addressLength L t) ((C * l) ^ t * (K + κ)) := by
  refine ⟨2 ^ 233, fun l large L power => ?_⟩
  have long (j : ℕ) : 15 + j < addressLength L j := Nat.lt_pow_self (power ▸ Nat.one_lt_two_pow (by omega))
  obtain ⟨κ, bottom⟩ := exists_routesInBulk (power ▸ l.two_pow_pos) (long 0).pos
  refine ⟨κ + 8, fun K t lucky => ?_⟩
  induction t with
  | zero => exact bottom.mono (by rw [pow_zero]; omega)
  | succ t below =>
    have top := lucky (t + 1) (by omega) le_rfl
    rw [show addressLength L (t + 1) = L * addressLength L t from Nat.pow_succ'] at top ⊢
    exact ((below fun j one le => lucky j one (by omega)).next top power large (addressLength_eq L t)
      ((long t).le.trans' (by omega)) ((Nat.le_mul_of_pos_left _ (by positivity)).trans' (by omega))).mono
      (le_of_eq (by ring))

end ArbitraryGates
