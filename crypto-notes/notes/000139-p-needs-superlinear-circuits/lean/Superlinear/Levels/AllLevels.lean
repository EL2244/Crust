import Superlinear.Levels.NextLevel
import Superlinear.Levels.Predictor
import Superlinear.Levels.Codes
import Shared.LinearAlgebra.GrowthTactic

/-! # All levels (Section 19.2)

Level `j` has addresses of `L ^ j * d` bits, where `d = digitLength L` is a fixed power of `L`. Level 0 is made of
gates, at a cost for each bit that is another fixed power of `L`. Every further level needs a predictor for the address
length below it. It multiplies the cost by a number that does not depend on `L`, and the price of removing the oracle by
`O(log L)`. So for every `J`, if `L` is large enough, all `J` levels together cost at most one more factor `L`.

The paper counts gates apart from oracle calls, to see that the gates of the predictors and generators add up over the
levels and do not multiply. Here level 0 is charged so much for each bit that these gates cost only a few passes. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset Filter
set_option synthInstance.maxSize 4096
variable {O : Oracle} {N N' K l L d j κ κ' scale : ℕ}

/-- **The paper's hypothesis (Predictor).** There is a signed predictor for the address length of level `j`, with
`d ^ K` gates for each bit and a correlation of 1/4 for each word. -/
def PredictorAt (K L j : ℕ) : Prop := ¬NoSignedPredictor K (digitLength L) (L ^ j * digitLength L)

/-- The oracle `O` has reached level `j`. In batches of `N`, the following tools cost `κ` for each bit. -/
structure Level (O : Oracle) (N L d j κ : ℕ) : Prop where
  batch : 0 < N
  /-- Permuting at every level up to `j`, for words that are `L` times as long as the addresses. -/
  permutes : ∀ i ≤ j, Permutes O N (L ^ i * d) κ (L * (L ^ i * d))
  /-- Multiprefix sums at level `j`, for words that are `L²` times as long as the addresses. -/
  multiprefix : Multiprefix O N (L ^ j * d) κ (L * (L * (L ^ j * d)))

namespace Level

theorem mono (h : Level O N L d j κ) (le : κ ≤ κ') : Level O N L d j κ' :=
  ⟨h.batch, fun i hi => (h.permutes i hi).mono le le_rfl, h.multiprefix.mono le le_rfl⟩

theorem of_dvd (h : Level O N L d j κ) (batch : N ∣ N') (pos : 0 < N') : Level O N' L d j κ :=
  ⟨pos, fun i hi => (h.permutes i hi).of_dvd batch, h.multiprefix.of_dvd batch⟩

/-! ## The predictor of a level -/

/-- A predictor reads an address as `r` digits of `u` bits: either as one digit or as digits of `d` bits. In both cases
`O(j)` passes find its sort keys (Lemma 18.5). -/
theorem finds_keys {r u : ℕ} (level : Level O N L d j κ) (base : 2 ≤ L) (pos : 0 < d) (length : r * u = L ^ j * d)
    (digits : u = L ^ j * d ∨ u = d) :
    r ≤ L ^ j ∧ FindsKeys O N r u (Word (2 * u)) 0 r ((11 * j + 1) * (κ * 2 ^ (r * u) * (L * (L ^ j * d)))) := by
  have long : 0 < L ^ j * d := by positivity
  rcases digits with rfl | rfl
  · obtain rfl : r = 1 := Nat.eq_of_mul_eq_mul_right long (by omega)
    have finder := FindsKeys.one (K := Word (2 * (L ^ j * d))) (s := 0) (level.permutes j le_rfl) le_rfl
      (by lengths; gcongr)
    exact ⟨Nat.pos_of_mul_pos_right long, finder.le (Nat.le_mul_of_pos_left _ (by omega))⟩
  · obtain rfl := Nat.eq_of_mul_eq_mul_right pos length
    have finder := findsKeys (r := L ^ j) level.multiprefix.pos pos base (len_word _).le j
      (fun i hi => (level.permutes i hi).mono le_rfl (le_of_eq (by ring))) 0 (by omega)
    exact ⟨le_rfl, finder.le (le_of_eq (by ring))⟩

/-- The cost in Lemma 18.4, for `m` positions with addresses of `b` bits. The `4 L²` copies of a predictor with `c`
gates for each bit cost one pass. -/
theorem copies_le_pass {b c m : ℕ} (base : 2 ≤ L) (pos : 0 < c * (m * b)) (affordable : 14 * L * c ≤ κ) :
    4 * (L * L) * (c * (m * b) + 2) + 2 ≤ m * (κ * (L * b)) := by
  linarith only [Nat.mul_le_mul_right (L * (m * b)) affordable, Nat.le_mul_of_pos_right (L * L) pos,
    Nat.mul_le_mul base base]

/-- The weight in Lemma 18.4. For each position, every copy loses a factor 4, and so does every digit. -/
theorem weight_le {r R : ℕ} (base : 2 ≤ L) (pos : 0 < R) (few : r ≤ R) : 8 * L ^ 2 + 2 * r ≤ 10 * (L ^ 2 * R) := by
  linarith only [few, Nat.le_mul_of_pos_left R (by positivity : 0 < L ^ 2), Nat.le_mul_of_pos_right (L ^ 2) pos]

/-- **Lemmas 18.4 and 18.5 at level `j`.** A signed predictor for the address length of the level becomes a predictor
for its cells, with words that are `4 L²` times as long, whenever the number of positions is a multiple of some `q`. -/
theorem hasPredictor (level : Level O N L d j κ) (given : ¬NoSignedPredictor K d (L ^ j * d)) (power : L = 2 ^ l)
    (base : 2 ≤ L) (pos : 0 < d) (affordable : 14 * L * d ^ K ≤ κ) : ∃ q > 0, ∀ m > 0, q ∣ m →
      HasPredictor O m (L ^ j * d) (4 * (L * (L * (L ^ j * d)))) ((11 * j + 2) * κ * (L * (L ^ j * d)))
        (10 * (L ^ 2 * L ^ j)) := by
  classical
  simp only [NoSignedPredictor, not_forall, not_lt] at given
  obtain ⟨T, _, r, u, lists, length, digits, keys, e, cheap, bounded, correlated⟩ := given
  have : Nonempty T := Fintype.card_pos_iff.1 (Nat.pos_of_isPowerOfTwo lists)
  obtain ⟨few, finder⟩ := level.finds_keys base pos length digits
  have long : 0 < L ^ j * d := by positivity
  generalize L ^ j * d = b at *
  have cell : Fintype.card (Address r u) = 2 ^ b := by rw [card_strings, ← length]; lengths
  have positions : Fintype.card (Position T r u) = Fintype.card T * 2 ^ b := by rw [Fintype.card_prod, cell]
  have nonempty : 0 < Fintype.card T * 2 ^ b := positions ▸ Fintype.card_pos
  -- On the lists `T`, find the keys and multiply `4 L²` copies of the predictor.
  have copies : 2 ^ (2 * l + 2) = 4 * (L * L) := by rw [power]; ring
  have once := predicts_of_keys finder keys cheap bounded (by rwa [positions]) (2 * l + 2)
  refine ⟨N * (Fintype.card T * 2 ^ b), Nat.mul_pos level.batch nonempty, ?_⟩
  rintro _ some ⟨k, rfl⟩
  refine ⟨Address r u, Fin (2 ^ (2 * l + 2)) → Word b, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, by simpa using length, by lengths; rw [copies]; ring, fun ι _ _ C size => ?_⟩
  -- Do that `N * k` times side by side.
  have many := once.many C (N * k) (Nat.mul_pos level.batch (Nat.pos_of_mul_pos_left some))
    (by rw [size, cell]; ring) (dvd_mul_right N k)
  refine many.mono ?_ ?_
  · have cost := copies_le_pass base (Nat.mul_pos (Nat.pow_pos pos) (Nat.mul_pos nonempty long)) affordable
    rw [copies, length]
    linarith only [Nat.mul_le_mul_left (N * k) cost]
  · have weight := weight_le base (by positivity) few
    rw [positions, copies]
    linarith only [Nat.mul_le_mul_left (N * k * (Fintype.card T * 2 ^ b)) weight]

/-! ## From one level to the next -/

/-- Suppose that a new oracle answers the old calls and permutes the arrays of level `j + 1`. Then it has reached that
level: the old tools carry over, and radix sort gives the new multiprefix sums. -/
theorem of_permutes {O' : Oracle} {n : ℕ} (level : Level O N L d j κ) (base : 3 ≤ L) (long : 2 ≤ d) (pos : 0 < n)
    (includes : Runs O' n O.kernel (2 * O.price)) (same : O'.guessPrice = O.guessPrice)
    (P : Permutes O' n (L * (L ^ j * d)) (2 ^ 19 * κ) (L * (L * (L ^ j * d)))) :
    Level O' (n * N) L d (j + 1) (2 ^ 28 * κ) := by
  have next : L ^ (j + 1) * d = L * (L ^ j * d) := by ring
  replace P := P.of_dvd (dvd_mul_right n N)
  refine ⟨Nat.mul_pos pos level.batch, fun i hi => ?_, ?_⟩
  · rcases Nat.le_succ_iff.1 hi with old | rfl
    · exact ((level.permutes i old).change_oracle includes same).mono (by omega) le_rfl
    · exact next ▸ P.mono (by omega) le_rfl
  have M := (level.multiprefix.change_oracle includes same).mono (by omega : 2 * κ ≤ 2 ^ 19 * κ) le_rfl
  have longer : d ≤ L ^ j * d := Nat.le_mul_of_pos_left d (by positivity)
  obtain ⟨b, addresses⟩ : ∃ b, L ^ j * d = b + 1 := ⟨L ^ j * d - 1, by omega⟩
  rw [next]
  rw [addresses] at M P longer ⊢
  have wider := And.intro (Nat.mul_le_mul_right (b + 1) base) (Nat.mul_le_mul_right (L * (b + 1)) base)
  have digits : 2 * (L * (b + 1)) ≤ b * (4 * L) := by linarith only [Nat.mul_le_mul_left L (by omega : 1 ≤ b)]
  exact (M.of_permutes P (D := L) (by omega) (by omega) digits (by omega)).mono (by omega) le_rfl

/-- **One level from one predictor.** The cost `κ` for each bit must cover the generators and the predictor, and the
price of a guessed bit must lie in the window of `Sizes`. Then the next level costs `O(j)` times as much. -/
theorem next (level : Level O N L (digitLength L) j κ) (removable : O.Removable scale) (predictor : PredictorAt K L j)
    (power : L = 2 ^ l) (large : IsLarge L) (codes : GoodCodes L) (generators : L ^ 4 ≤ κ)
    (affordable : 14 * L * digitLength L ^ K ≤ κ) (dear : (11 * j + 2) * κ * digitLength L ≤ L ^ 2 * O.guessPrice)
    (cheap : L * O.guessPrice ≤ κ * digitLength L) : ∃ (O' : Oracle) (N' : ℕ), O'.guessPrice = O.guessPrice ∧
      O'.Removable (2 ^ 40 * (l + 1) * scale) ∧
      Level O' N' L (digitLength L) (j + 1) (2 ^ 28 * ((11 * j + 2) * κ)) := by
  have base := large.large
  have long := le_digitLength L
  obtain ⟨q, pos, predicts⟩ := level.hasPredictor predictor power (by omega) (by omega) affordable
  -- Charge more for the tools, so that the predictor with its keys costs one pass.
  have more : κ ≤ (11 * j + 2) * κ := Nat.le_mul_of_pos_left κ (by omega)
  have tools := (level.mono more).of_dvd (dvd_mul_left N q) (Nat.mul_pos pos level.batch)
  let S : Sizes O :=
    { L, r := L ^ j, κ := (11 * j + 2) * κ, large, codes, digits := Nat.pow_pos large.pos,
      generators := generators.trans more, dear, cheap := cheap.trans (Nat.mul_le_mul_right _ more) }
  obtain ⟨O', n, nonempty, P, includes, same, removable'⟩ := next_level S power removable tools.batch
    (tools.permutes j le_rfl) tools.multiprefix fun m some multiple => predicts m some (dvd_of_mul_right_dvd multiple)
  exact ⟨O', _, same, removable', tools.of_permutes (by omega) (by omega) nonempty includes same P⟩

/-- A bound on the factor by which each of `J` levels multiplies the cost. It does not depend on `L`. -/
def growth (J : ℕ) : ℕ := 2 ^ 28 * (11 * J + 2)

/-- **The induction over the levels.** As long as the cost has grown by a factor of at most `L`, one price `H` for a
guessed bit serves all levels. -/
theorem climb {J H : ℕ} (start : Level (.none H) 1 L (digitLength L) 0 κ) (predictors : ∀ j < J, PredictorAt K L j)
    (power : L = 2 ^ l) (large : IsLarge L) (codes : GoodCodes L) (generators : L ^ 4 ≤ κ)
    (affordable : 14 * L * digitLength L ^ K ≤ κ) (pos : 0 < H) (price : κ * digitLength L = L * H)
    (slow : growth J ^ J ≤ L) (j : ℕ) (le : j ≤ J) : ∃ (O : Oracle) (N : ℕ), O.guessPrice = H ∧
      O.Removable ((2 ^ 40 * (l + 1)) ^ j * H) ∧ Level O N L (digitLength L) j (growth J ^ j * κ) := by
  induction j with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul]
    exact ⟨_, 1, rfl, Oracle.none_removable pos, start⟩
  | succ j ih =>
    obtain ⟨O, N, rfl, removable, level⟩ := ih (by omega)
    have grows : 0 < growth J := by unfold growth; omega
    -- The cost stays between `κ` and `L * κ`.
    have low : κ ≤ growth J ^ j * κ := Nat.le_mul_of_pos_left κ (Nat.pow_pos grows)
    have step : 2 ^ 28 * ((11 * j + 2) * (growth J ^ j * κ)) ≤ growth J ^ (j + 1) * κ := by
      rw [Nat.pow_succ' (n := j), Nat.mul_assoc (growth J), ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by unfold growth; omega)
    have high : (11 * j + 2) * (growth J ^ j * κ) ≤ L * κ :=
      le_trans (by omega) (Nat.mul_le_mul_right κ ((Nat.pow_le_pow_right grows le).trans slow))
    obtain ⟨O', N', same, removable', level'⟩ := level.next removable (predictors j le) power large codes
      (generators.trans low) (affordable.trans low)
      (dear := (Nat.mul_le_mul_right _ high).trans_eq (by rw [Nat.mul_assoc, price]; ring))
      (cheap := price ▸ Nat.mul_le_mul_right _ low)
    refine ⟨O', N', same, ?_, level'.mono step⟩
    rwa [Nat.pow_succ' (n := j), Nat.mul_assoc (2 ^ 40 * (l + 1))]

/-- **Level 0** needs no oracle. Gates handle addresses of 20 bits, and the tools for longer arrays do the rest. -/
theorem by_gates : ∃ C, ∀ (O : Oracle) (L d : ℕ), 3 ≤ L → IsLarge d → Level O 1 L d 0 (exactFactor d * C) := by
  obtain ⟨C, short⟩ := multiprefix_by_gates 20
  refine ⟨C, fun O L d base large => ?_⟩
  have long := large.large
  have wide := Nat.mul_le_mul_right d base
  have start : Multiprefix O 1 20 C (L * d) := short O 1 (L * d) (by omega)
  obtain ⟨P, M⟩ := start.longer_by (B := d) large le_rfl (by omega) (by omega) (by omega)
  refine ⟨one_pos, fun i hi => ?_, ?_⟩
  · simpa [Nat.le_zero.1 hi] using P
  · simpa using M.mono le_rfl (Nat.le_mul_of_pos_left _ (by omega : 0 < L))

end Level

/-! ## All levels together -/

/-- **All levels.** For large `L`, predictors at the first `J` levels give a removable oracle that has reached level
`J`. The cost for each bit and the price of removal are at most `L ^ e`, where `e` does not depend on `J`. -/
theorem all_levels (K : ℕ) : ∃ e, ∀ J, ∀ᶠ l : ℕ in atTop, ∀ L, L = 2 ^ l → (∀ j < J, PredictorAt K L j) →
    ∃ (O : Oracle) (N : ℕ), O.Removable (L ^ e) ∧ Level O N L (digitLength L) J (L ^ e) := by
  obtain ⟨a, two, digits⟩ := digitLength_eq_pow
  obtain ⟨C, byGates⟩ := Level.by_gates
  obtain ⟨L₀, codes⟩ := eventually_atTop.1 eventually_goodCodes
  -- At level 0 we charge `L ^ (y + 1)` for each bit, which covers its gates, the predictors and the generators.
  obtain ⟨y, forGates, forPredictors, forGenerators⟩ : ∃ y, a * 145 ≤ y ∧ a * K + 1 ≤ y ∧ 3 ≤ y :=
    ⟨a * 145 + a * K, by omega⟩
  refine ⟨y + a + 1, fun J => ?_⟩
  have polylog : ∀ᶠ l : ℕ in atTop, (2 ^ 40 * (l + 1)) ^ J ≤ 2 ^ l := by growth
  filter_upwards [eventually_isLarge, eventually_ge_atTop (L₀ + C + Level.growth J ^ J + 14), polylog]
    with l large constants removal L power predictors
  replace constants := constants.trans Nat.lt_two_pow_self.le
  rw [← power] at large constants removal
  have higher {i k : ℕ} (le : i ≤ k) : L ^ i ≤ L ^ k := Nat.pow_le_pow_right large.pos le
  have start : Level (.none (L ^ (y + a))) 1 L (digitLength L) 0 (L ^ (y + 1)) := by
    rw [digits]
    refine (byGates _ L (L ^ a) (by omega) (large.pow (by omega))).mono ?_
    rw [exactFactor, ← Nat.pow_mul]
    exact Nat.mul_le_mul (higher forGates) (by omega)
  have affordable : 14 * L * digitLength L ^ K ≤ L ^ (y + 1) :=
    calc _ = L ^ (a * K + 1) * 14 := by rw [digits]; ring
      _ ≤ L ^ y * L := Nat.mul_le_mul (higher forPredictors) (by omega)
  -- The `J` levels multiply the cost and the price of removal by at most `L`.
  obtain ⟨O, N, -, removable, level⟩ := start.climb predictors power large (codes L (by omega)) (higher (by omega))
    affordable (Nat.pow_pos large.pos) (price := by rw [digits]; ring) (slow := by omega) J le_rfl
  refine ⟨O, N, removable.mono ?_, level.mono ?_⟩ <;> rw [Nat.pow_succ' (n := y + a)]
  · exact Nat.mul_le_mul_right _ removal
  · exact Nat.mul_le_mul (by omega) (higher (by omega))

end Superlinear.Recursion
