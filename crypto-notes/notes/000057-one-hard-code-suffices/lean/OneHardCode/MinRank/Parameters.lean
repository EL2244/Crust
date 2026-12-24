import OneHardCode.Hinting.Supply
import OneHardCode.MinRank.Primitives

/-!
# The parameters of Step 1

The matrices have up to `N` index bits, and the number `ξ` exceeds all constants and logarithms. The primitives are needed from
`dmin` index bits on, where `dmin` is `N` divided by a power of `ξ`. Our hinting circuits have the exponent `c = 65`, where the
paper's have `c = 7`.
-/

noncomputable section
namespace OneHardCode.Hinting
open Complexity Cryptography Fintype
open PlainMinRank (Circuits)

variable {N ξ B m dmin w b R c S : ℕ} {γ ε δ : ℝ}

/-- The conditions on `dmin`, for hinting circuits with `2 ^ m` inputs. -/
structure Smallest (N ξ B m dmin : ℕ) : Prop where
  pos : 0 < dmin
  divisible : 4 * (48 * 65 * ξ ^ 2) ∣ dmin
  large : (20 * (48 * 65 * ξ ^ 2)) ^ 2 * N ≤ dmin ^ 2
  fewInputs : m + 1 ≤ dmin / (48 * 65 * ξ ^ 2)
  /-- Our pads reach down to this size. -/
  lower : N ≤ ξ ^ 65 * dmin
  /-- The generator's tree is small. -/
  tree : ξ * dmin ≤ N
  /-- So is its program. -/
  program : B * (ξ ^ 48 * (ξ + 2) ^ 4 * (ξ * dmin * 6)) ≤ N

theorem exists_smallest (constants : B + 2 ^ 38 * 65 ^ 4 ≤ ξ) (polylog : (m + 1) * ξ ^ 66 * ξ ^ 64 ≤ N) :
    ∃ dmin, Smallest N ξ B m dmin := by
  obtain ⟨two, _, _, _, _⟩ : 2 ≤ ξ ∧ 6 ≤ ξ ∧ 25 ≤ ξ ∧ 12480 ≤ ξ ∧ B ≤ ξ := by omega
  have lower := (Nat.le_div_iff_mul_le (by positivity)).2 polylog
  have upper := Nat.mul_div_le N (ξ ^ 64)
  have almost := (Nat.lt_mul_div_succ N (show 0 < ξ ^ 64 by positivity)).le
  generalize N / ξ ^ 64 = D at *
  have big : ξ ^ 66 ≤ D := (Nat.le_mul_of_pos_left _ m.succ_pos).trans lower
  have inputs : m + 1 ≤ D := (Nat.le_mul_of_pos_right _ (by positivity)).trans lower
  have hD : 0 < D := m.succ_pos.trans_le inputs
  replace almost : N ≤ ξ ^ 65 * D :=
    almost.trans ((Nat.mul_le_mul_left _ ((show D + 1 ≤ 2 * D by omega).trans (Nat.mul_le_mul_right D two))).trans_eq (by ring))
  have small (x : ℕ) (h : x * (ξ * (12480 * ξ ^ 2)) ≤ ξ ^ 64) : x * (ξ * (12480 * ξ ^ 2)) * D ≤ N :=
    (Nat.mul_le_mul_right D h).trans upper
  refine ⟨4 * (48 * 65 * ξ ^ 2) * D, {
    pos := by positivity
    divisible := Nat.dvd_mul_right _ D
    large := ?_
    fewInputs := inputs.trans ((Nat.le_div_iff_mul_le (by positivity)).2 ((Nat.le_mul_of_pos_left _ four_pos).trans_eq (by ring)))
    lower := almost.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left D (by positivity)))
    tree := le_of_eq_of_le (by ring) (small 1 (by powers two))
    program := le_of_eq_of_le (by generalize ξ + 2 = L; ring) (small (B * ξ ^ 48 * (ξ + 2) ^ 4 * 6) (by powers two)) }⟩
  calc _ = (4 * (48 * 65 * ξ ^ 2)) ^ 2 * (25 * N) := by ring
    _ ≤ (4 * (48 * 65 * ξ ^ 2)) ^ 2 * (ξ * (ξ ^ 65 * D)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ‹25 ≤ ξ› almost)
    _ = (4 * (48 * 65 * ξ ^ 2)) ^ 2 * (ξ ^ 66 * D) := by ring
    _ ≤ (4 * (48 * 65 * ξ ^ 2)) ^ 2 * (D * D) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right D big)
    _ = _ := by ring

/-- The hypothesis (Pads-and-hints). -/
theorem Smallest.hasPadsAndHints (h : Smallest N ξ B m dmin) (constants : 2 ^ 38 * 65 ^ 4 ≤ ξ) (pos : 0 < m)
    (pads : ∀ l g, N ≤ ξ ^ 74 * g → g ≤ l → l ≤ N → ∃ K ≤ 2 ^ (ξ * g), MatrixPad l K (2 ^ (l - g)) γ) (twice : 2 * γ ≤ ε)
    (hints : ∀ k, 0 < k → k ≤ 2 ^ N → ∃ ε' ≤ ε, HintingCircuit (2 ^ m) k ((2 ^ m * k) ^ 64) ε') (error : (S + 1) * ε ≤ δ) :
    Circuits.classical.HasPadsAndHints ξ 65 N dmin (2 ^ m) S δ := by
  refine ⟨h.divisible, h.large, (pow_succ' 2 m).symm.trans_le (Nat.pow_le_pow_right two_pos h.fewInputs),
    fun l g hl hN ratio hg => ?_, Nat.le_self_pow pos.ne' 2, fun k hk short => ?_⟩
  · have gain : N ≤ ξ ^ 65 * (ξ * ξ ^ 8 * g) :=
      h.lower.trans (Nat.mul_le_mul_left _ (hl.trans (ratio.trans (Nat.mul_le_mul_right g (Nat.mul_le_mul_right _ constants)))))
    obtain ⟨K, few, pad⟩ := pads l g (gain.trans_eq (by ring)) hg hN
    exact hasPad pad few (le_trans (by gcongr) error)
  · obtain ⟨ε', le, circuit⟩ := hints k (by omega) short
    refine circuit.hasHintingCircuit ((Nat.le_div_iff_mul_le two_pos).2 ?_) (le_trans (by gcongr) error)
    rw [pow_succ _ 64]
    exact Nat.mul_le_mul_left _ (hk.trans (Nat.le_mul_of_pos_left k (by positivity)))

/-- **The tree of syndromes is a branching-program generator** (the paper's Lemma 12.2). -/
theorem Stretches.hasProgramGenerator (h : Stretches w b R c ε) (cost : c ≤ 2 ^ ξ) (hξ : 0 < ξ) (pos : 0 < dmin)
    (small : ξ * dmin ≤ N) (error : (S + 1) * (2 * (2 ^ N * ε)) ≤ δ) :
    Circuits.classical.HasProgramGenerator dmin (ξ + 2) (ξ * dmin * 6) S δ := by
  have : Nonempty (Fin w × Fin b) := card_pos_iff.1 (by simpa using h.pos)
  have keys : card (Fin w × Fin b) ≤ 2 ^ ξ := by simpa using h.le.2.trans cost
  have leaves : c ^ dmin ≤ 2 ^ (ξ * dmin) := pow_mul 2 ξ dmin ▸ Nat.pow_le_pow_left cost dmin
  have outputs : 2 ^ dmin ≤ 2 ^ (ξ * dmin) := Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ hξ)
  have := keys.trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right ξ pos))
  have base := (Nat.le_self_pow pos.ne' 2).trans outputs
  have hybrids : (R : ℝ) ^ dmin ≤ 2 ^ N := by
    exact_mod_cast ((Nat.pow_le_pow_left h.le.1 dmin).trans leaves).trans (Nat.pow_le_pow_right two_pos small)
  have hε := h.hides.nonneg
  exact (h.tree dmin (by simpa using Nat.pow_le_pow_left h.two dmin)).hasProgramGenerator
    (keys.trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega))) (by rw [pow_mul 2 _ 6]; powers base)
    (by rw [pow_mul 2 _ 6]; powers base) (le_trans (by gcongr _ * (_ * (?_ * _))) error)

/-- The conclusion of the paper on plain MinRank (note 000068), in the form that the later steps use. -/
theorem supportLearning_of_allShapes {A E : ℕ} (hard : Circuits.classical.AllShapesAreHard A 1 (2 ^ N) (2 ^ (2 * E + 2)) δ)
    (error : δ ≤ 1 / 2 ^ E) (short : 3 * (A * N) < E) (m b K r v : Type) [Fintype m] [Fintype b] [Fintype K] [Fintype r] [Fintype v]
    (hm : card m ≤ 2 ^ (A * N)) (hb : card b ≤ 2 ^ (A * N)) (hK : card K ≤ 2 ^ (A * N)) (hv : card v ≤ 2 ^ (A * N))
    (rank : 2 ^ N ≤ card r) (half : 2 * card r ≤ card m) (words : 2 ^ N * card m * card v ≤ card K * card r)
    (matrices : 2 ^ N * card m * card b ≤ card K * card r ^ 2) : SupportLearning m b K r v (1 / 2 ^ E) := by
  have size {x : ℕ} (le : x ≤ 2 ^ (A * N)) : x ≤ (2 ^ N) ^ A := by rwa [← pow_mul, mul_comm]
  have hr : (0 : ℝ) < card r := by exact_mod_cast N.two_pow_pos.trans_le rank
  have looks := hard.support _ _ _ (card r) _ (size hm) (size hb) (size hK) (size hv) (by rw [Real.rpow_one]; exact_mod_cast rank)
    half (by
      rcases max_choice (card v : ℝ) (card b / card r) with e | e <;> rw [Real.rpow_one, e]
      · exact_mod_cast words
      · rw [← mul_div_assoc, div_le_iff₀ hr, mul_assoc (card K : ℝ), ← sq]
        exact_mod_cast matrices)
  refine supportLearning_of_near ((Near.of_indist (M := 2 ^ E) looks (by positivity) ?_ (by simpa using error)).mono (by simp))
  -- An instance has at most `2 ^ E` bits.
  refine (Nat.mul_le_mul_left _ (Nat.add_le_add_right (?_ : _ ≤ 2 ^ E) _)).trans_eq (by ring)
  simp only [len_prod, len_fun, len_matrix, card_fin, len_F2, mul_one]
  calc _ ≤ 2 ^ (A * N) * (2 ^ (A * N) * 2 ^ (A * N)) + 2 ^ (A * N) * (2 ^ (A * N) * 2 ^ (A * N)) := by gcongr
    _ = 2 ^ (3 * (A * N) + 1) := by ring
    _ ≤ _ := Nat.pow_le_pow_right two_pos short

end OneHardCode.Hinting
