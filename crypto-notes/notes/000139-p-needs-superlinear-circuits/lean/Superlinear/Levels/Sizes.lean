import Superlinear.Levels.Generators
import Superlinear.Routing.LongerArrays

/-! # The parameters of one level

This file chooses the parameters for Lemmas 18.10 and 19.2 and checks the inequalities between them, so that the files
that follow can keep to the programs. As in the paper, every quantity is measured in powers of one large number `L`, the
factor by which addresses grow from level to level. Most exponents are not the paper's. -/

noncomputable section
namespace Superlinear.Recursion
variable {O : Oracle} {L : ℕ}

/-- `L` is a power of two that is larger than all our absolute constants. -/
structure IsLarge (L : ℕ) : Prop where
  power : L.isPowerOfTwo
  large : 2 ^ 200 ≤ L

namespace IsLarge

theorem pos (h : IsLarge L) : 0 < L := Nat.pos_of_isPowerOfTwo h.power

/-- A factor `L` absorbs any constant. -/
theorem absorbs (h : IsLarge L) (n : ℕ) : 2 ^ 200 * n ≤ L * n := Nat.mul_le_mul_right n h.large

/-- So of two powers of `L`, only the higher one counts. -/
theorem dominates (h : IsLarge L) (i j n : ℕ) (lt : i < j := by omega) : 2 ^ 200 * (L ^ i * n) ≤ L ^ j * n :=
  calc 2 ^ 200 * (L ^ i * n) ≤ L * (L ^ i * n) := h.absorbs _
    _ = L ^ (i + 1) * n := by ring
    _ ≤ L ^ j * n := Nat.mul_le_mul_right n (Nat.pow_le_pow_right h.pos lt)

theorem pow (h : IsLarge L) {a : ℕ} (pos : a ≠ 0) : IsLarge (L ^ a) :=
  ⟨h.power.elim fun l power => ⟨l * a, by rw [power, Nat.pow_mul]⟩, h.large.trans (Nat.le_self_pow pos L)⟩

end IsLarge

theorem eventually_isLarge : ∀ᶠ l : ℕ in Filter.atTop, IsLarge (2 ^ l) :=
  Filter.eventually_atTop.2 ⟨200, fun l large => ⟨⟨l, rfl⟩, Nat.pow_le_pow_right two_pos large⟩⟩

/-! ## Four powers of `L` -/

/-- Without a predictor, addresses that are `L` times as long cost this factor more for each bit. The exponent is that
of `Multiprefix.longer`, plus one for its constants. -/
def exactFactor (L : ℕ) : ℕ := L ^ 145

/-- Lemma 17.3(c), with its constants absorbed: both tools for addresses that are up to `2 L` times as long. -/
theorem Multiprefix.longer_by {N b B κ w : ℕ} (M : Multiprefix O N b κ w) (large : IsLarge L) (long : 20 ≤ b)
    (low : b ≤ B) (high : B ≤ 2 * (L * b)) (wide : 2 * B < w) :
    Permutes O N B (exactFactor L * κ) w ∧ Multiprefix O N B (exactFactor L * κ) w := by
  obtain ⟨l, power⟩ := large.power
  have digits : 200 ≤ l := (Nat.pow_le_pow_iff_right one_lt_two).1 (large.large.trans_eq power)
  have cost : 2 ^ (144 * (l + 1) + 24) * κ ≤ exactFactor L * κ := by
    rw [exactFactor, power, ← Nat.pow_mul]
    exact Nat.mul_le_mul_right κ (Nat.pow_le_pow_right two_pos (by omega))
  obtain ⟨P, M⟩ := M.longer (l + 1) long low (by rwa [Nat.pow_succ', ← power, Nat.mul_assoc]) wide
  exact ⟨P.mono cost le_rfl, M.mono cost le_rfl⟩

/-- Sparse mail is affordable if it serves one item in this many. It divides the cost of the exact tools by
`exactFactor L * L ^ 3`, and needs the square of that factor, with room for a constant. -/
def rarity (L : ℕ) : ℕ := L * (exactFactor L * L ^ 3) ^ 2

/-- The bits of accuracy that the approximate program has for each digit of each address. Lemma 19.2 needs more of them
the more expensive the exact program is. -/
def digitAccuracy (L : ℕ) : ℕ := exactFactor L * L ^ 5

/-- The length `d` of a digit, which is also the address length of level 0, the paper's `Lᵃ`. (The paper's `d` is half
of that.) An exceptional item adds as many bits of accuracy as the generators have, a fraction `1 / L ^ 15` of the
address length. This must be enough for the `rarity L` items that it stands for. -/
def digitLength (L : ℕ) : ℕ := L ^ 15 * (L * (rarity L * digitAccuracy L))

theorem digitLength_eq_pow : ∃ a ≥ 2, ∀ L, digitLength L = L ^ a :=
  ⟨463, by omega, fun L => by unfold digitLength rarity digitAccuracy exactFactor; ring⟩

theorem le_digitLength (L : ℕ) : L ≤ digitLength L := by
  obtain ⟨a, two, digits⟩ := digitLength_eq_pow
  exact digits L ▸ Nat.le_self_pow (by omega) L

/-! ## The sizes of a level -/

/-- The free parameters of a level. The price of a guessed bit has to lie in a window. A bit of accuracy is worth as
much as a guessed bit, so the price must be high enough for Lemma 19.2. It must also be low enough that we can afford to
divide by the weight of the predictor. -/
structure Sizes (O : Oracle) where
  /-- The factor by which the addresses grow. -/
  L : ℕ
  /-- The number of digits in an address. It is `L ^ j` at level `j`. -/
  r : ℕ
  /-- What the tools of this level cost for each bit. -/
  κ : ℕ
  large : IsLarge L
  codes : GoodCodes L
  digits : 0 < r
  /-- This is enough to pay for the gates of the generators too. -/
  generators : L ^ 4 ≤ κ
  /-- The lower end of the window. -/
  dear : κ * digitLength L ≤ L ^ 2 * O.guessPrice
  /-- The upper end. -/
  cheap : L * O.guessPrice ≤ κ * digitLength L

namespace Sizes
variable (S : Sizes O)

/-- The address length of this level. -/
def b : ℕ := S.r * digitLength S.L

/-- The address length of the next level. Seeds fit into words of this length. -/
def B : ℕ := S.L * S.b

/-- The word length of the next level. -/
def W : ℕ := S.L * S.B

/-- The number of items in a batch of `n` arrays of the next level. -/
def items (n : ℕ) : ℕ := n * 2 ^ S.B

/-- What one pass of the oracle over seeds costs for each item. A pass over words costs `L` times as much. -/
def pass : ℕ := S.κ * S.B

/-- The predictor has the correlation `1 / 2 ^ μ` for each item. -/
def μ : ℕ := 10 * (S.L ^ 2 * S.r)

/-- The approximate program will have `E` bits of accuracy for each item. -/
def E : ℕ := S.r * digitAccuracy S.L

/-- The generators of masks and of directions have the bias `1 / 2 ^ x`. -/
def x : ℕ := S.L * (rarity S.L * S.E)

theorem b_eq : S.b = S.L ^ 15 * S.x := by unfold b x E digitLength; ring

theorem B_eq : S.B = S.L ^ 16 * S.x := by rw [B, b_eq]; ring

theorem W_eq : S.W = S.L ^ 17 * S.x := by rw [W, B_eq]; ring

theorem word_pass : S.κ * S.W = S.L * S.pass := Nat.mul_left_comm _ _ _

theorem rarity_pos : 0 < rarity S.L :=
  have pos := S.large.pos
  Nat.mul_pos pos (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos pos) (Nat.pow_pos pos)))

/-- The sizes in increasing order. Most side conditions follow from these inequalities by linear arithmetic, so many
proofs begin with `cases S.increasing`. -/
structure Increasing : Prop where
  L_le : 2 ^ 200 ≤ S.L ∧ S.L ≤ S.L * S.μ
  weight_le : 1000 * (S.L * S.μ) ≤ S.E
  E_le : S.E ≤ S.x
  x_le : 2 ^ 200 * S.x ≤ S.b
  b_le : 2 ^ 200 * S.b ≤ S.B
  B_le : 2 ^ 200 * S.B ≤ S.W
  W_le : S.W ≤ S.pass
  guess_le : 2 ^ 200 * O.guessPrice ≤ S.pass
  pass_le : 2 ^ 200 * S.pass ≤ S.L * S.pass

/-- `L² r` guessed bits for each item cost no more than a pass. -/
theorem guesses_le_pass : O.guessPrice * (S.L ^ 2 * S.r) ≤ S.pass :=
  calc O.guessPrice * (S.L ^ 2 * S.r) = S.L * O.guessPrice * (S.L * S.r) := by ring
    _ ≤ S.κ * digitLength S.L * (S.L * S.r) := Nat.mul_le_mul_right _ S.cheap
    _ = S.pass := by unfold pass B b; ring

theorem increasing : S.Increasing := by
  have pos := S.large.pos
  have digits := S.digits
  refine ⟨⟨S.large.large, Nat.le_mul_of_pos_right _ (by unfold μ; positivity)⟩, ?_, ?_, ?_, S.large.absorbs _,
    S.large.absorbs _, Nat.mul_le_mul_right _ ((Nat.le_self_pow (by omega) S.L).trans S.generators), ?_,
    S.large.absorbs _⟩
  · have exact : S.L ^ 5 * S.r ≤ exactFactor S.L * (S.L ^ 5 * S.r) := Nat.le_mul_of_pos_left _ (Nat.pow_pos pos)
    unfold μ E digitAccuracy
    linarith only [exact, S.large.dominates 3 5 S.r, Nat.zero_le (S.L ^ 3 * S.r)]
  · exact (Nat.le_mul_of_pos_left _ S.rarity_pos).trans (Nat.le_mul_of_pos_left _ pos)
  · simpa only [b_eq, Nat.pow_zero, Nat.one_mul] using S.large.dominates 0 15 S.x
  · calc 2 ^ 200 * O.guessPrice ≤ S.L * O.guessPrice := S.large.absorbs _
      _ ≤ S.L * O.guessPrice * (S.L * S.r) := Nat.le_mul_of_pos_right _ (Nat.mul_pos pos digits)
      _ ≤ S.pass := le_of_eq_of_le (by ring) S.guesses_le_pass

theorem x_pos : 0 < S.x := by cases S.increasing; omega

theorem rarity_le : rarity S.L ≤ S.x :=
  (Nat.le_mul_of_pos_right _ (by cases S.increasing; omega)).trans (Nat.le_mul_of_pos_left _ S.large.pos)

/-- For each item, the two butterflies have the weight `1 / 2 ^ (8 * L * μ)`. Choosing a random position and dividing by
this weight, as Lemma 18.9 does, cost a constant number of passes over words. -/
theorem division_affordable :
    8 * S.B + (2 * O.guessPrice + 28) * (4 * (S.L * S.μ)) + 7 * S.E + 18 ≤ 100 * (S.L * S.pass) := by
  have gates : 8 * S.B + 112 * (S.L * S.μ) + 7 * S.E + 18 ≤ 20 * (S.L * S.pass) := by cases S.increasing; omega
  unfold μ at gates ⊢
  linarith only [gates, Nat.mul_le_mul_left S.L S.guesses_le_pass]

/-- **The first half of (18.2).** If `t` of `m` items may be exceptional, the signed measure has `x * t` bits of
accuracy. This covers the accuracy that we want, the division by the weights, and the norms. -/
theorem errors {m t : ℕ} (pos : 0 < m) (exceptions : m ≤ rarity S.L * t) :
    m * S.E + 8 * (m * (S.L * S.μ)) + 5 * m + 2 * S.L + 6 ≤ S.x * t :=
  have losses : 8 * (S.L * S.μ) + 2 * S.L + 11 ≤ S.E := by cases S.increasing; omega
  calc _ ≤ 2 * (m * S.E) := by linarith only [Nat.mul_le_mul_left m losses, Nat.le_mul_of_pos_left S.L pos, pos]
    _ ≤ S.L * (rarity S.L * t * S.E) :=
      Nat.mul_le_mul (by have := S.large.large; omega) (Nat.mul_le_mul_right _ exceptions)
    _ = S.x * t := by unfold x; ring

/-- **The condition (Number of steps) of Lemma 19.2.** At the price of a guessed bit, the accuracy is worth many times
the cost of the exact program. -/
theorem accuracy_pays : 2 ^ 200 * (exactFactor S.L * (S.L * S.pass)) ≤ O.guessPrice * S.E :=
  calc 2 ^ 200 * (exactFactor S.L * (S.L * S.pass)) ≤ S.L * (exactFactor S.L * (S.L * S.pass)) := S.large.absorbs _
    _ = S.κ * digitLength S.L * (exactFactor S.L * S.L ^ 3 * S.r) := by unfold pass B b; ring
    _ ≤ S.L ^ 2 * O.guessPrice * (exactFactor S.L * S.L ^ 3 * S.r) := Nat.mul_le_mul_right _ S.dear
    _ = O.guessPrice * S.E := by unfold E digitAccuracy; ring

/-- Sparse mail moves words, and should cost no more than a pass over seeds. A cost `κ₀ = κ / L²` for each bit will
do. -/
theorem exists_mail_rate : ∃ κ₀, S.κ ≤ S.L ^ 3 * κ₀ ∧ 2 ^ 100 * (κ₀ * S.W + O.guessPrice) ≤ S.pass := by
  have square : 0 < S.L ^ 2 := Nat.pow_pos S.large.pos
  obtain ⟨κ₀, pos, below, above⟩ : ∃ κ₀, 0 < κ₀ ∧ S.L ^ 2 * κ₀ ≤ S.κ ∧ S.κ < S.L ^ 2 * (κ₀ + 1) :=
    ⟨S.κ / S.L ^ 2, Nat.div_pos ((Nat.pow_le_pow_right S.large.pos (by omega)).trans S.generators) square,
      Nat.mul_div_le _ _, Nat.lt_mul_div_succ _ square⟩
  have words : S.L * (κ₀ * S.W) ≤ S.pass := le_of_eq_of_le (by unfold W; ring) (Nat.mul_le_mul_right S.B below)
  refine ⟨κ₀, ?_, ?_⟩
  · linarith only [above, S.large.dominates 2 3 κ₀, Nat.le_mul_of_pos_right (S.L ^ 2) pos, square]
  · have := S.large.absorbs (κ₀ * S.W)
    have := S.increasing.guess_le
    omega

end Sizes

end Superlinear.Recursion
