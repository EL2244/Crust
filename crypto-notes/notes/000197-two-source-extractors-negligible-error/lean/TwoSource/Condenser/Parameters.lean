import TwoSource.Seeded
import TwoSource.GoodSeeds
import TwoSource.NorCircuits.FanIn
import TwoSource.FoldedCodes.Field
import TwoSource.Condenser.Threshold

/-!
# The parameters of the condenser (Section 11.1)

The paper's `λ` is called `s`, and `n'` is the length of the second source. There are `m = s ^ 3` elections, and
`t = s ^ 5` good voters are almost independent. We round up more freely than the paper, since any polynomial will do.
-/

noncomputable section

namespace TwoSource

/-- The condenser needs min-entropy `L = s ^ c₂`. -/
@[irreducible] def c₂ : ℕ := 7 * c₁ * (2 * c₀ + 3)

/-- The constant in the threshold from which on the condenser works. -/
@[irreducible] def C₂ : ℕ := 24 * (32 * (7 * c₁ * c₀)) + 6

theorem five_le_c₂ : 5 ≤ c₂ := by
  unfold c₂
  nlinarith [c₁_pos, Nat.zero_le (c₁ * c₀)]

namespace Condenser

/-- `h`, the number of levels of labels. -/
def levels (s n' : ℕ) : ℕ := Nat.clog s n'

/-- `d`, the length of a voter's seed. -/
def seedLength (s : ℕ) : ℕ := (s ^ 7) ^ c₁

/-- A label of level `j` consists of `ℓⱼ = ratio ^ j` field elements. -/
def ratio (s : ℕ) : ℕ := seedLength s ^ 2 * s ^ 2

/-- The length of the strings that a voter compares. It votes 1 with probability `p = 2⁻¹ ^ voteLength`. -/
def voteLength (s : ℕ) : ℕ := Nat.clog 2 (seedLength s ^ c₀)

/-- `W`, the fan-in at which a gate is 1 as rarely as a voter. -/
def width (s : ℕ) : ℕ := fanIn (2 ^ voteLength s)

/-- `g`, the factor by which products and names grow at each layer. It is `O(log n')`, and this many bits hold a
position and a field element. -/
def growth (s n' : ℕ) : ℕ := 32 * (voteLength s * levels s n')

/-- The number of points at which a longest label is evaluated. The size `q` of the field is the next prime. -/
def points (s n' : ℕ) : ℕ := width s * width s * ratio s ^ levels s n'

/-- The trees are so shallow that the growth over all their layers is at most `s`. -/
structure Shallow (s n' : ℕ) : Prop where
  large : Large s
  below : s ≤ n'
  total_growth : growth s n' ^ (2 * levels s n' + 1) ≤ s

variable {s n' j : ℕ}

/-- This is the only use that the condenser makes of the threshold. -/
theorem shallow_of_threshold (large : Large s) (above : threshold C₂ n' ≤ s) (below : s ≤ n') : Shallow s n' := by
  unfold C₂ at above
  refine ⟨large, below, growth_le_of_threshold (le_trans (by norm_num) large.le) below ?_ above⟩
  have bits : voteLength s ≤ 7 * c₁ * c₀ * Nat.clog 2 s := by
    rw [voteLength, seedLength, ← pow_mul s, ← pow_mul s]
    exact Nat.clog_pow_le one_lt_two _ _
  exact (Nat.mul_le_mul_left 32 (Nat.mul_le_mul_right (Nat.clog s n') bits)).trans_eq (by ring)

/-! ## Lemma 11.1 -/

namespace Shallow

variable (S : Shallow s n')
include S

theorem levels_pos : 0 < levels s n' :=
  have one : 1 < s := lt_of_lt_of_le (by norm_num) S.large.le
  Nat.clog_pos one (one.trans_le S.below)

theorem le_seedLength : s ^ 7 ≤ seedLength s := (S.large.pow 7).le_pow _ c₁_pos

theorem large_seedLength : Large (seedLength s) := (S.large.pow 7).mono S.le_seedLength

/-- The seed length absorbs every lower power of `s`, with any constant factor. -/
theorem absorb (a : ℕ) (ha : a < 7 := by norm_num) : 1000000 * s ^ a ≤ seedLength s :=
  (S.large.absorb a 7 ha).trans S.le_seedLength

theorem seedLength_pow_le (a : ℕ) (ha : a ≤ 10 := by norm_num) : seedLength s ^ a ≤ 2 ^ voteLength s :=
  (Nat.pow_le_pow_right S.large_seedLength.pos (ha.trans ten_le_c₀)).trans (Nat.le_pow_clog one_lt_two _)

theorem seedLength_le : seedLength s ≤ 2 ^ voteLength s := by simpa using S.seedLength_pow_le 1

theorem large_votes : Large (2 ^ voteLength s) := S.large_seedLength.mono S.seedLength_le

theorem le_width : 2 ^ voteLength s ≤ width s := le_fanIn S.large_votes

theorem voteLength_pos : 0 < voteLength s :=
  Nat.pos_of_ne_zero fun zero => by simpa [zero] using S.large_votes.le

theorem voteLength_le : voteLength s ≤ growth s n' := by
  have := Nat.le_mul_of_pos_right (voteLength s) S.levels_pos
  unfold growth
  omega

theorem levels_le : levels s n' ≤ growth s n' := by
  have := Nat.le_mul_of_pos_left (levels s n') S.voteLength_pos
  unfold growth
  omega

theorem growth_pos : 0 < growth s n' := S.levels_pos.trans_le S.levels_le

theorem growth_pow_le (hj : j ≤ levels s n') : growth s n' ^ j ≤ s :=
  (Nat.pow_le_pow_right S.growth_pos (by omega)).trans S.total_growth

theorem growth_le : growth s n' ≤ s := by simpa using S.growth_pow_le (j := 1) S.levels_pos

theorem le_ratio : 4 * (seedLength s ^ 2 * s) ≤ ratio s := by
  have := Nat.mul_le_mul_left (seedLength s ^ 2) (S.large.absorb 1 2)
  unfold ratio
  linarith [Nat.zero_le (seedLength s ^ 2 * s)]

theorem le_names : s ≤ seedLength s ^ 2 * s := Nat.le_mul_of_pos_left s (S.large_seedLength.pow 2).pos

theorem ratio_pos : 0 < ratio s := by
  have := S.large.pos.trans_le S.le_names
  have := S.le_ratio
  omega

/-- The second input fits into a label of the highest level. -/
theorem input_le : n' ≤ ratio s ^ levels s n' := by
  have := S.le_names
  have := S.le_ratio
  exact (Nat.le_pow_clog (lt_of_lt_of_le (by norm_num) S.large.le) n').trans (Nat.pow_le_pow_left (by omega) _)

/-- A label of level 1 is short enough for the sampler. -/
theorem label_bits_le : ratio s * growth s n' ≤ seedLength s ^ 3 :=
  calc ratio s * growth s n' ≤ seedLength s ^ 2 * s ^ 2 * s := Nat.mul_le_mul_left _ S.growth_le
    _ = seedLength s ^ 2 * s ^ 3 := by ring
    _ ≤ seedLength s ^ 2 * seedLength s := Nat.mul_le_mul_left _ (by have := S.absorb 3; omega)

/-- A good label may have `4 W / d` bad symbols, far more than the `ratio` symbols that determine a codeword. -/
theorem ratio_sq_le : ratio s * ratio s ≤ 4 * width s / seedLength s := by
  have le := (Nat.le_mul_of_pos_right _ S.growth_pos).trans S.label_bits_le
  rw [Nat.le_div_iff_mul_le S.large_seedLength.pos]
  calc ratio s * ratio s * seedLength s ≤ seedLength s ^ 3 * seedLength s ^ 3 * seedLength s :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul le le)
    _ = seedLength s ^ 7 := by ring
    _ ≤ 4 * width s := ((S.seedLength_pow_le 7).trans S.le_width).trans (by omega)

theorem ratio_le : ratio s ≤ 2 ^ voteLength s :=
  ((Nat.le_mul_of_pos_right _ S.growth_pos).trans S.label_bits_le).trans (S.seedLength_pow_le 3)

theorem points_lt (hj : j ≤ levels s n') : width s * width s * ratio s ^ j < fieldSize (points s n') :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right S.ratio_pos hj)).trans_lt (lt_fieldSize _)

theorem width_pow_le : width s ^ 16 ≤ 2 ^ growth s n' := by
  have := Nat.le_mul_of_pos_right (voteLength s) S.levels_pos
  refine (Nat.pow_le_pow_left (fanIn_le _) 16).trans ?_
  rw [← pow_mul, ← pow_mul, growth]
  exact Nat.pow_le_pow_right Nat.two_pos (by omega)

/-- A position and two field elements can be written in `g` bits. -/
theorem position_and_elements_le :
    2 * (s ^ 3 * width s ^ (2 * levels s n' + 1)) * fieldSize (points s n') ^ 2 ≤ 2 ^ growth s n' := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = (2 ^ voteLength s) ^ levels s n' := ⟨_, rfl⟩
  have le : 2 ^ voteLength s ≤ Z := hZ ▸ S.large_votes.le_pow _ S.levels_pos
  have large := S.large_votes.mono le
  have W_le : width s ≤ Z ^ 2 := (fanIn_le _).trans (Nat.pow_le_pow_left le 2)
  have trees : 2 * s ^ 3 ≤ Z := by have := (S.absorb 3).trans S.seedLength_le; omega
  have leaves : width s ^ (2 * levels s n' + 1) ≤ Z ^ 4 * Z ^ 2 :=
    Nat.mul_le_mul ((Nat.pow_le_pow_left (fanIn_le _) _).trans_eq (by rw [hZ]; ring)) W_le
  have field : fieldSize (points s n') ≤ Z ^ 6 := by
    have : points s n' ≤ Z ^ 2 * Z ^ 2 * Z :=
      Nat.mul_le_mul (Nat.mul_le_mul W_le W_le) (hZ ▸ Nat.pow_le_pow_left S.ratio_le _)
    linarith [fieldSize_le (points s n'), large.absorb 5 6, (large.pow 5).le]
  rw [← mul_assoc, growth, pow_mul', pow_mul, ← hZ]
  calc _ ≤ Z * (Z ^ 4 * Z ^ 2) * (Z ^ 6) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul trees leaves) (Nat.pow_le_pow_left field 2)
    _ = Z ^ 19 := by ring
    _ ≤ Z ^ 32 := Nat.pow_le_pow_right large.pos (by norm_num)

/-- The members of the family have names of `L` bits. -/
theorem family_names_le : 8 * (seedLength s ^ 2 * s) * (width s * s ^ 5) ≤ s ^ c₂ := by
  have W_le : width s ≤ (2 * seedLength s ^ c₀) ^ 2 := (fanIn_le _).trans
    (Nat.pow_le_pow_left (Nat.pow_clog_lt_mul one_lt_two (Nat.pow_pos S.large_seedLength.pos)).le 2)
  calc _ ≤ 8 * (seedLength s ^ 2 * s) * ((2 * seedLength s ^ c₀) ^ 2 * s ^ 5) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ W_le)
    _ = seedLength s ^ (2 * c₀ + 2) * (32 * s ^ 6) := by ring
    _ ≤ seedLength s ^ (2 * c₀ + 2) * seedLength s := Nat.mul_le_mul_left _ (by have := S.absorb 6; omega)
    _ = s ^ c₂ := by unfold c₂ seedLength; ring

end Shallow

end Condenser

end TwoSource
