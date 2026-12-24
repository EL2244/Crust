import LubyRackoffSix.Outer.EveryTranscript
import Shared.Cryptography.Ideal.Permutations

/-!
# A transcript in the real world and in the ideal world

The expectation method (Lemma 5.1) needs the ratio between the two probabilities of a transcript. Here Theorem 5.2 is restated for
that ratio.
-/

noncomputable section
namespace LubyRackoffSix
open Finset Function Cryptography

variable {G H A ι : Type} [Fintype A] [Fintype ι]

/-- The probability that the cipher maps every `x i` to `y i`, relative to that for a uniform permutation. -/
def relativeProb (μ : Law (A ≃ A)) (x y : ι → A) : ℝ := (Fintype.card A).descFactorial (Fintype.card ι) * transcriptProb μ x y

theorem relativeProb_nonneg (μ : Law (A ≃ A)) (x y : ι → A) : 0 ≤ relativeProb μ x y :=
  mul_nonneg (Nat.cast_nonneg _) (transcriptProb_nonneg μ x y)

/-! ## From a list of queries and answers to inputs and outputs -/

section
variable [DecidableEq A] {τ : List ((Bool × A) × A)}

/-- The plaintexts of a transcript. Directions are forgotten, and redundant queries are dropped. -/
def inputsOf (τ : List ((Bool × A) × A)) (e : knownPairs τ) : A := e.1.1

/-- The corresponding ciphertexts. -/
def outputsOf (τ : List ((Bool × A) × A)) (e : knownPairs τ) : A := e.1.2

/-- In an attainable transcript the inputs are distinct, and so are the outputs. -/
theorem injective_of_attainable (h : Possible (idealPermutation A) τ) : Injective (inputsOf τ) ∧ Injective (outputsOf τ) := by
  obtain ⟨O, hO, h⟩ := h
  obtain ⟨σ, rfl⟩ := mem_support_law.1 hO
  have graph (e : knownPairs τ) : σ (inputsOf τ e) = outputsOf τ e := agrees_bothWays.1 h e.1 e.2
  have same (e e' : knownPairs τ) : inputsOf τ e = inputsOf τ e' ↔ outputsOf τ e = outputsOf τ e' := by
    rw [← graph, ← graph, σ.apply_eq_iff_eq]
  exact ⟨fun e e' h => Subtype.ext (Prod.ext h ((same e e').1 h)), fun e e' h => Subtype.ext (Prod.ext ((same e e').2 h) h)⟩

theorem pr_agrees_twoWayOracle (μ : Law (A ≃ A)) (h : Possible (idealPermutation A) τ) :
    (twoWayOracle μ).pr (Agrees · τ) = relativeProb μ (inputsOf τ) (outputsOf τ) * (idealPermutation A).pr (Agrees · τ) := by
  have pos := h.pos
  rw [pr_agrees_idealPermutation h] at pos ⊢
  rw [relativeProb, Fintype.card_coe, mul_one_div, mul_div_cancel_left₀ _ (one_div_pos.1 pos).ne']
  exact μ.pr_congr fun π => agrees_bothWays.trans ⟨fun h e => h e.1 e.2, fun h e he => h ⟨e, he⟩⟩

omit [Fintype A] in
theorem card_known_le_length (τ : List ((Bool × A) × A)) : Fintype.card (knownPairs τ) ≤ τ.length :=
  (Fintype.card_coe _).trans_le (card_knownPairs_le τ)

end

/-! ## Six rounds -/

variable [Group G] [Group H] [Fintype G] [Fintype H] {x y : ι → G × H}

/-- The birthday bound for whole blocks. -/
private theorem pr_repeated_block_le :
    ((unif (ι → G × H)).pr fun x => ¬Injective x) ≤ (Fintype.card ι / halfSize G H) ^ 2 / 2 := by
  have pos : (0 : ℝ) < halfSize G H := Nat.cast_pos.2 halfSize_pos
  have blocks : (halfSize G H : ℝ) ^ 2 ≤ Fintype.card (G × H) := by
    rw [Fintype.card_prod, sq]
    exact_mod_cast Nat.mul_le_mul (halfSize_le_left (G := G) (H := H)) (halfSize_le_right (G := G) (H := H))
  have pairs : ((Fintype.card ι).choose 2 : ℝ) ≤ Fintype.card ι ^ 2 / 2 := Nat.choose_le_pow_div 2 _
  exact pr_not_injective_le_choose.trans <|
    (div_le_div₀ (div_nonneg (sq_nonneg _) zero_le_two) pairs (pow_pos pos 2) blocks).trans_eq (by ring)

/-- Theorem 5.2, relative to a uniform permutation. -/
theorem relativeProb_six_ge (few : 24 * Fintype.card ι ≤ halfSize G H) (hx : Injective x) (hy : Injective y) :
    1 - 96.5 * (Fintype.card ι / halfSize G H : ℝ) ^ 2 -
      2 * (Fintype.card ι / halfSize G H : ℝ) ^ 2 / halfSize G H * alikePairs x y ≤ relativeProb (Ψ₆ G H) x y := by
  have every := mul_le_mul_of_nonneg_left (transcriptProb_six_ge few hx hy)
    (Nat.cast_nonneg ((Fintype.card (G × H)).descFactorial (Fintype.card ι)))
  have birthday := pr_repeated_block_le (G := G) (H := H) (ι := ι)
  rw [← mul_div_assoc, mul_div_right_comm, ← pr_unif_injective] at every
  rw [Law.pr_not] at birthday
  refine le_trans ?_ every
  generalize (Fintype.card ι / halfSize G H : ℝ) = ρ at *
  have loss : 0 ≤ 96 * ρ ^ 2 + 2 * ρ ^ 2 * alikePairs x y / halfSize G H := by positivity
  rw [div_mul_eq_mul_div]
  linarith [mul_le_mul_of_nonneg_right ((unif (ι → G × H)).pr_le_one Injective) loss]

end LubyRackoffSix
