import Superlinear.Levels.Shift
import Superlinear.Levels.Sizes

/-! # An approximate permutation for the next level (Lemma 18.10)

An address of the next level consists of `L` parts of `b` bits, and its words are `L` times as long again. Each of the
`L` layers of a butterfly sends little more than seeds through the oracle, and these fit into words that are `L` times
shorter. The shift sends whole words, but only a constant number of times. So the addresses become `L` times as long,
while the cost for each bit grows by a constant factor. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset Cells
set_option synthInstance.maxSize 4096
variable {O : Oracle} {n t : ℕ}

/-- However `m` positions are divided into cells with addresses of `b` bits, there is a predictor for words of `w` bits.
For each position it costs `c` and has the correlation `1 / 2 ^ μ`. -/
def HasPredictor (O : Oracle) (m b w c μ : ℕ) : Prop :=
  ∃ (A ω : Type) (_ : Strings A) (_ : Fintype A) (_ : Strings ω) (_ : Fintype ω) (_ : AddCommGroup ω)
    (_ : LinearBits ω), len A = b ∧ len ω = w ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Cells ι A), Fintype.card ι = m → Predicts O 1 C ω (m * c) (m * μ)

/-! ## The generators -/

namespace Sizes
variable (S : Sizes O)

theorem card_positions (n : ℕ) {A : Type} [Strings A] [Fintype A] (addresses : len A = S.B) :
    Fintype.card (Fin n × A) = S.items n := by
  rw [Fintype.card_prod, Fintype.card_fin, card_strings A, addresses, items]

/-- A seed that is no longer than an address of this level yields a mask for several words of the next. -/
theorem exists_mask_generator (Ω : Type) [Strings Ω] [Fintype Ω] [AddCommGroup Ω] [LinearBits Ω]
    (fits : len Ω ≤ 8 * S.W) : ∃ (Seed : Type) (_ : Strings Seed) (_ : Fintype Seed) (G : Seed → Ω),
      len Seed ≤ S.b ∧ HasCirc G S.pass ∧ SmallBias G (1 / 2 ^ S.x) := by
  have enough : len Ω ≤ S.L ^ 9 * S.L ^ 9 * S.x := by
    linarith only [fits, S.W_eq, S.large.dominates 17 18 S.x, Nat.zero_le S.W]
  obtain ⟨Seed, _, _, G, seeds, circuit, bias⟩ := S.codes.generator S.x_pos (S.L ^ 9) Ω enough
  refine ⟨Seed, inferInstance, inferInstance, G, ?_, circuit.mono ?_, bias⟩
  · linarith only [seeds, S.b_eq, S.large.dominates 10 15 S.x, Nat.zero_le (len Seed)]
  · refine le_trans ?_ (Nat.mul_le_mul_right S.B S.generators)
    rw [S.B_eq]
    linarith only [S.large.dominates 19 20 S.x, Nat.zero_le (S.L ^ 19 * S.x)]

/-- The sizes in `GoodCodes.directions`, each far smaller than the next: the exponent of the bias, a direction, the
error exponent of the sampler, a seed of the sampler, and an address. -/
theorem directions_short : 2 ^ 200 * S.x ≤ S.L ^ 9 * S.x ∧ 2 ^ 200 * (S.L ^ 9 * S.x) ≤ S.L ^ 10 * S.x ∧
    2 ^ 200 * (S.L ^ 10 * S.x) ≤ S.L ^ 14 * S.x ∧ 2 ^ 200 * (S.L ^ 14 * S.x) ≤ S.b :=
  ⟨by simpa only [Nat.pow_zero, Nat.one_mul] using S.large.dominates 0 9 S.x, S.large.dominates 9 10 S.x,
    S.large.dominates 10 14 S.x, (S.large.dominates 14 15 S.x).trans_eq S.b_eq.symm⟩

/-- With `2 ^ k` directions and a sampler of error `1 / 2 ^ e`, no more items overflow than sparse mail can take. -/
theorem overflow_le {m k e : ℕ} (exceptions : m ≤ rarity S.L * t) (accurate : k + S.x ≤ e) :
    (1 / 2 ^ e * (2 ^ k : ℕ) * m : ℝ) ≤ t := by
  have few : 2 ^ k * m ≤ t * 2 ^ e :=
    calc 2 ^ k * m ≤ 2 ^ k * (2 ^ S.x * t) :=
          Nat.mul_le_mul_left _ (exceptions.trans (Nat.mul_le_mul_right t (S.rarity_le.trans Nat.lt_two_pow_self.le)))
      _ = t * 2 ^ (k + S.x) := by ring
      _ ≤ t * 2 ^ e := Nat.mul_le_mul_left t (Nat.pow_le_pow_right two_pos accurate)
  rw [mul_assoc, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  exact_mod_cast few

end Sizes

/-! ## The program -/

/-- What we have at hand for permuting a batch of `n` arrays of the next level, with `t` exceptional items. -/
structure Setting (S : Sizes O) (n t : ℕ) : Prop where
  nonempty : 0 < n
  /-- The oracle permutes seeds within cells. -/
  permutes : Permutes O n S.b S.κ S.B
  /-- It also delivers whole words within cells. -/
  multiprefix : Multiprefix O n S.b S.κ S.W
  /-- A predictor for long words, with its sort keys, costs one pass over seeds. -/
  predictor : HasPredictor O (S.items n) S.b (4 * S.W) S.pass S.μ
  /-- So does sending a few long words across whole arrays. -/
  sparse : SendsSparsely O (Fin n) S.B (2 * (2 * t)) (8 * S.W) (S.items n * S.pass)
  /-- The exceptions are not too rare. -/
  exceptions : S.items n ≤ rarity S.L * t

namespace Setting
variable {S : Sizes O} (H : Setting S n t)
include H

theorem items_pos : 0 < S.items n := Nat.mul_pos H.nonempty (Nat.two_pow_pos _)

/-- **Layers.** A weighted permutation within the cells, to `E` bits of accuracy, costs a constant number of passes over
seeds. -/
theorem layer {ι A ω : Type} [Fintype ι] [DecidableEq ι] [Strings A] [Fintype A] [Strings ω] [Fintype ω]
    [AddCommGroup ω] [LinearBits ω] {C : Cells ι A} {μ : ℕ} (predictor : Predicts O 1 C ω (S.items n * S.pass) μ)
    (items : Fintype.card ι = S.items n) (cells : len A = S.b) (words : len ω = 4 * S.W) (E : ℕ)
    (accurate : E + (3 * S.items n + 3) ≤ S.x * t) :
    Weighted O C ω (3000 * (S.items n * S.pass)) (μ * 4) (1 / 2 ^ E) := by
  classical
  cases S.increasing
  have : Nonempty (Fin n) := ⟨⟨0, H.nonempty⟩⟩
  have : Nonempty ι := Fintype.card_pos_iff.1 (items ▸ H.items_pos)
  obtain ⟨Seed, _, _, G, seeds, circuit, bias⟩ := S.exists_mask_generator (ω × ω) (by rw [len_prod]; omega)
  -- An array has `2 ^ k` cells.
  obtain ⟨k, addresses⟩ : ∃ k, S.B = k + S.b := ⟨S.B - S.b, by omega⟩
  have size : Fintype.card ι = Fintype.card (Fin n) * 2 ^ k * 2 ^ S.b := by
    rw [items, Sizes.items, addresses, Fintype.card_fin]
    ring
  -- Seeds go through the oracle and exceptional masks by sparse mail. The predictor then moves the words.
  have mover := movesMasks H.permutes (addresses ▸ H.sparse) C circuit cells size (by simp) (by omega)
    (by rw [len_prod]; omega)
  have enough : E + (3 * Fintype.card ι + 3) ≤ S.x * (2 * t) :=
    items ▸ accurate.trans (Nat.mul_le_mul_left _ (by omega))
  refine (predictor.weighted mover bias enough).mono ?_ le_rfl le_rfl
  have gates : 480 * S.W + 12 * S.B + 200 * (len Seed + len ω + O.guessPrice + 1) + 16 ≤ 2500 * S.pass := by omega
  rw [items]
  unfold Sizes.pass at gates ⊢
  linarith only [Nat.mul_le_mul_left (S.items n) gates, H.items_pos, Nat.zero_le (S.items n * (S.κ * S.B))]

/-- **The butterfly.** `L` layers permute whole arrays, with a weight, for a constant number of passes over words. Each
word is accompanied by its final address. -/
theorem butterfly {A : Type} [Strings A] [Fintype A] [DecidableEq A] (addresses : len A = S.B) (E : ℕ)
    (accurate : E + 2 * S.L + (3 * S.items n + 3) ≤ S.x * t) :
    Weighted O (arrays (Fin n) A) (A × Word S.W) (4000 * (S.items n * (S.L * S.pass)))
      (4 * (S.items n * (S.L * S.μ))) (1 / 2 ^ E) := by
  cases S.increasing
  obtain ⟨A₀, ω₀, _, _, _, _, _, _, cells, words, predictor⟩ := H.predictor
  have items := S.card_positions n addresses
  have layer (C : Cells (Fin n × A) A₀) := H.layer (predictor _ C items) items cells words (E + 2 * S.L) accurate
  have errors : 2 * S.L * (1 / 2 ^ (E + 2 * S.L)) ≤ (1 : ℝ) / 2 ^ E := by
    rw [← two_pow_mul_half_pow (2 * S.L) E]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_two_pow_self.le) (by positivity)
  have layers := Weighted.butterfly (ω := A × Word S.W) layer (by positivity) S.L A (arrays (Fin n) A)
    (by rw [addresses, cells, Sizes.B]) (by lengths; omega) (errors.trans (half_pow_le_one E))
  refine layers.mono ?_ (le_of_eq (by ring)) errors
  have gates : 3 * len (A × Word S.W) + 2 ≤ 1000 * (S.L * S.pass) := by lengths; omega
  rw [items]
  linarith only [Nat.mul_le_mul_left (S.items n) gates, H.items_pos]

/-- **Shifts.** For a suitable group of addresses and a generator of small bias, the shift costs a constant number of
passes over words. An address is a cell and a place in the cell, and a seed is a direction and an offset for the
place. -/
theorem shifts : ∃ (A Seed : Type) (_ : AddCommGroup A) (_ : Strings A) (_ : LinearBits A) (_ : Fintype A)
    (_ : DecidableEq A) (_ : Strings Seed) (_ : Fintype Seed) (G : Seed → A), len A = S.B ∧ SmallBias G (1 / 2 ^ S.x) ∧
      Runs O 1 (shift t G : (Fin n × A → A × Word S.W) → _) (40000 * (S.items n * (S.L * S.pass))) := by
  classical
  cases S.increasing
  have short := S.directions_short
  have : Nonempty (Fin n) := ⟨⟨0, H.nonempty⟩⟩
  -- The three hops need room, so a cell has only a quarter of the places that the oracle can handle.
  obtain ⟨k, places⟩ : ∃ k, S.b = k + 2 := ⟨S.b - 2, by omega⟩
  obtain ⟨Γ, Ξ, Υ, _, _, _, _, _, _, _, _, _, _, D, cells, directions, samples, circuit, bias⟩ :=
    S.codes.directions S.large.pos S.x_pos (g := S.B - k) (by omega) ((Nat.sub_le _ _).trans_eq S.B_eq)
  have addresses : len (Γ × Word k) = S.B := by lengths; omega
  have items := S.card_positions n addresses
  have overflow := S.overflow_le (k := len Ξ) (e := S.L ^ 10 * S.x) H.exceptions (by omega)
  rw [← card_strings, ← items] at overflow
  have runs := runs_shift (ω := (Γ × Word k) × Word S.W) (places ▸ H.multiprefix) D circuit (addresses ▸ H.sparse)
    (by simp) (by omega) overflow (by omega) (by omega) (by lengths; omega)
  refine ⟨Γ × Word k, Ξ × Word k, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, _, addresses, bias.append (Word k), runs.le ?_⟩
  have gates : S.pass + 4 * S.W + 2 * O.guessPrice ≤ S.L * S.pass := by omega
  rw [items, ← S.W_eq, Nat.mul_left_comm S.κ, S.word_pass]
  linarith only [Nat.mul_le_mul_left (S.items n) gates, Nat.zero_le (S.items n * (S.L * S.pass))]

/-- **Lemma 18.10.** Two butterflies and a shift permute the batch, to `S.E` bits of accuracy for each item, for a
constant number of passes over words. -/
theorem approximation : ∃ (A : Type) (_ : Strings A) (_ : Fintype A) (R : BatchKernel (Fin n) A (Word S.W)),
    len A = S.B ∧ Runs O 1 R (2 ^ 17 * (S.items n * (S.L * S.pass))) ∧
      NormLE (fun z Y => R z Y - permuteBatch (Fin n) A (Word S.W) z Y) (1 / 2 ^ (S.items n * S.E)) := by
  obtain ⟨A, Seed, _, _, _, _, _, _, _, G, addresses, bias, shifts⟩ := H.shifts
  have errors := S.errors H.items_pos H.exceptions
  -- The butterflies must be more accurate than the result, since we divide by their weights.
  have butterfly := H.butterfly addresses
    (S.items n * S.E + 2 * (4 * (S.items n * (S.L * S.μ))) + 2 * S.items n + 3) (by omega)
  obtain ⟨R, runs, close⟩ := flatten (S.card_positions n addresses) butterfly shifts bias (by omega)
  refine ⟨A, inferInstance, inferInstance, R, addresses, runs.le ?_, close⟩
  rw [addresses]
  linarith only [Nat.mul_le_mul_left (S.items n) S.division_affordable, H.items_pos,
    Nat.zero_le (S.items n * (S.L * S.pass))]

end Setting

end Superlinear.Recursion
