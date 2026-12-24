import TwoSource.Condenser.Guarantees
import TwoSource.Condenser.Parameters
import TwoSource.Condenser.Strings
import TwoSource.FoldedCodes

/-!
# The components of the elections, and their guarantees (Section 11.1)

The voters use the function `hCB` of Lemma 9.5, the seeds come from a sampler, and the labels are encoded with the
folded Reed–Solomon codes of Lemma 10.1. A label is bad if more than `4 W / d` of its seeds or symbols are.
-/

noncomputable section

namespace TwoSource.Condenser

/-- A label is a list of field elements. -/
abbrev Label (s n' : ℕ) : Type := List (ZMod (fieldSize (points s n')))

/-- The elections for sources of `n` and `n'` bits. -/
@[reducible] def elections (s n n' : ℕ) : Elections (BitString n) (Label s n') (BitString (seedLength s))
    (BitString (growth s n')) (BitString (voteLength s)) where
  h := levels s n'
  W := width s
  W₀ := rootFanIn (2 ^ voteLength s)
  symbol j := foldedSymbol (generator (points s n')) (ratio s ^ j)
  sample z := sample (seedLength s) (labelBits (ratio s) (growth s n') z)
  advice := adviceBits (growth s n')
  extract := hCB (s ^ 7) (voteLength s)

namespace Shallow

variable {s n n' j : ℕ} (S : Shallow s n')
include S

theorem fieldSize_sq_le : fieldSize (points s n') ^ 2 ≤ 2 ^ growth s n' := by
  have := S.large.pos
  have := S.large_votes.pos.trans_le S.le_width
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans S.position_and_elements_le

theorem fieldSize_le : fieldSize (points s n') ≤ 2 ^ growth s n' :=
  (Nat.le_self_pow (by norm_num) _).trans S.fieldSize_sq_le

theorem voters (hn : n ≤ 2 ^ s) : MostSeedsGood (elections s n n').extract (s ^ c₂) (2 * s ^ 5) (2⁻¹ ^ s ^ 7) := by
  have entropy : seedLength s + (2 * s ^ 5 + 2) * voteLength s ≤ s ^ c₂ := by
    have outputs := Nat.mul_le_mul_left (2 * s ^ 5 + 2) (S.voteLength_le.trans S.growth_le)
    have room : 1000000 * seedLength s ^ 1 ≤ s ^ c₂ :=
      (S.large_seedLength.absorb 1 (2 * c₀ + 3) (by omega)).trans_eq (by unfold c₂ seedLength; ring)
    linarith [S.absorb 6, S.absorb 1, Nat.zero_le (seedLength s)]
  exact fun Ω ι _ μ X i few source => mostSeedsGood_hCB _ (S.large.pow 7)
    (hn.trans (Nat.pow_le_pow_right Nat.two_pos (S.large.le_pow 7))) (S.growth_le.trans (S.large.le_pow 7))
    (by have := S.large.absorb 5 7; omega) le_rfl Ω ι μ X i few (source.mono entropy)

theorem sampler (B : BitString (seedLength s) → Prop) (rare : (unif _).pr B ≤ s * 2⁻¹ ^ s ^ 7) :
    AtMost (2 ^ seedLength s ^ 2) fun z : Label s n' => z.length = ratio s ^ 1 ∧
      ¬AtMost (4 * width s / seedLength s) fun a => a < width s ∧ B ((elections s n n').sample z a) := by
  classical
  have d_pos := S.large_seedLength.pos
  have tiny : (s : ℝ) * 2⁻¹ ^ s ^ 7 ≤ 1 / seedLength s := by
    have count : seedLength s * s ≤ 2 ^ voteLength s :=
      (Nat.mul_le_mul_left _ ((S.large.le_pow 7).trans S.le_seedLength)).trans
        (sq (seedLength s) ▸ S.seedLength_pow_le 2)
    have := mul_half_pow_le (c := 0) count
      ((Nat.add_zero _).trans_le ((S.voteLength_le.trans S.growth_le).trans (S.large.le_pow 7)))
    rw [le_div_iff₀ (by exact_mod_cast d_pos)]
    push_cast at this
    linarith
  obtain ⟨C, card, few⟩ := exists_few_bad_samples S.large_seedLength S.label_bits_le
    ((Nat.le_pow_clog one_lt_two _).trans S.le_width) B (rare.trans tiny)
  refine (atMost_mem card).of_injOn (labelBits (ratio s) (growth s n'))
    (fun z hz => by_contra fun outside => hz.2 (atMost_iff_card_filter.2 ?_))
    fun z hz z' hz' => labelBits_injective S.fieldSize_le (hz.1.trans (pow_one _)) (hz'.1.trans (pow_one _))
  rw [Nat.le_div_iff_mul_le d_pos, mul_comm]
  exact few _ outside

theorem distance (hj : j < levels s n') {f f' : Label s n'} (hf : f.length = ratio s ^ (j + 1))
    (hf' : f'.length = ratio s ^ (j + 1)) (ne : f ≠ f') :
    AtMost (4 * width s / seedLength s) fun c =>
      c < width s * width s ∧ (elections s n n').symbol j f c = (elections s n n').symbol j f' c := by
  rw [pow_succ'] at hf hf'
  have few := folded_distance (isPrimitiveRoot_generator _) ((S.points_lt hj.le).trans_eq (ZMod.card _).symm) hf hf' ne
  exact atMost_iff_card_filter.2 (few.le.trans ((Nat.le_mul_self _).trans S.ratio_sq_le))

/-- One level up, the names of the bad labels are longer only by the factor `g`. -/
theorem list_recovery (low : 0 < j) (hj : j < levels s n') {κ : ℕ} (κ_ge : growth s n' ≤ κ)
    (κ_le : κ ≤ seedLength s ^ 2 * s) {B : Label s n' → Prop} (small : AtMost (2 ^ κ) B) :
    AtMost (2 ^ (κ * growth s n')) fun f : Label s n' => f.length = ratio s ^ (j + 1) ∧
      ¬AtMost (4 * width s / seedLength s) fun c => c < width s * width s ∧ B ((elections s n n').symbol j f c) := by
  obtain ⟨C, card, mem⟩ := small.exists_finset
  have W_pos := S.large_votes.pos.trans_le S.le_width
  have folding : 2 * (2 * κ) ≤ ratio s := by have := S.le_ratio; omega
  have length_lt : ratio s ^ j < 2 ^ κ :=
    ((Nat.le_mul_of_pos_left _ (Nat.mul_pos W_pos W_pos)).trans_lt (S.points_lt hj.le)).trans_le
      (S.fieldSize_le.trans (Nat.pow_le_pow_right Nat.two_pos κ_ge))
  obtain ⟨C', card', mem'⟩ := folded_list_recovery (s := 2 * κ) (isPrimitiveRoot_generator _)
    ((S.points_lt hj.le).trans_eq (ZMod.card _).symm)
    S.ratio_pos ((S.ratio_le.trans S.le_width).trans (Nat.le_mul_self _))
    (by have := S.growth_pos; omega) (folding.trans (Nat.le_self_pow low.ne' _)) C
    ((Nat.mul_lt_mul_of_lt_of_le length_lt card (Nat.two_pow_pos κ)).trans_eq (by ring))
  refine (atMost_mem (card'.le.trans ?_)).subset fun f ⟨length, many⟩ =>
    mem' f (length.trans (pow_succ' _ _)) (le_of_not_gt fun few => many ?_)
  · rw [ZMod.card, pow_mul, pow_mul' 2]
    exact Nat.pow_le_pow_left S.fieldSize_sq_le κ
  · exact (atMost_iff_card_filter.2 (few.le.trans ((Nat.mul_le_mul_right _ folding).trans S.ratio_sq_le))).subset
      fun c hc => ⟨hc.1, (mem _).1 hc.2⟩

/-- The components have all that the analysis asks for. -/
def guarantees (hn : n ≤ 2 ^ s) : (elections s n n').Guarantees (s ^ 3) s (s ^ c₂) where
  labels j := {f | f.length = ratio s ^ j}
  g := growth s n'
  t := s ^ 5
  e := 4 * width s / seedLength s
  nameLength j := seedLength s ^ 2 * growth s n' ^ j
  κ := seedLength s ^ 2 * s
  ε := 2⁻¹ ^ s ^ 7
  voters := S.voters hn
  sampler B rare := (S.sampler (n := n) B rare).mono
    (Nat.pow_le_pow_right Nat.two_pos (Nat.le_mul_of_pos_right _ (Nat.pow_pos S.growth_pos)))
  symbol_mem _ _ _ := length_foldedSymbol ..
  list_recovery j low hj B small := (S.list_recovery (n := n) low hj
    ((Nat.le_self_pow low.ne' _).trans (Nat.le_mul_of_pos_left _ (S.large_seedLength.pow 2).pos))
    (Nat.mul_le_mul_left _ (S.growth_pow_le hj.le)) small).mono (by rw [mul_assoc, ← pow_succ])
  distance _ hj _ hf _ hf' := S.distance (n := n) hj hf hf'
  advice_injective _ hk _ hk' _ hz _ hz' := adviceBits_injective
    ((Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) _)).trans S.position_and_elements_le) hk hk' hz hz'
  balanced := by
    rw [card_bitString]
    exact balanced_fanIn S.large_votes (S.large.pow 5).pos (by have := (S.absorb 5).trans S.seedLength_le; omega)
  h_pos := S.levels_pos
  u_pos := S.large.pos
  m_pos := (S.large.pow 3).pos
  κ_pos := S.large.pos.trans_le S.le_names
  ε_nonneg := by positivity
  g_ge := S.width_pow_le
  t_ge := (Nat.mul_le_mul_left _ S.total_growth).trans_eq (by ring)
  e_le := by
    have small : 4 * (s ^ 5 * (2 * s + 3)) ≤ seedLength s := by
      linarith [S.absorb 5, S.absorb 6, Nat.zero_le (seedLength s)]
    have := (Nat.mul_le_mul_right _ small).trans (Nat.mul_div_le (4 * width s) (seedLength s))
    show _ ≤ width s
    generalize 4 * width s / seedLength s = e at this ⊢
    linarith
  ε_le := mul_half_pow_le Nat.lt_two_pow_self.le <| by
    linarith [Nat.mul_le_mul_right (s ^ 5) S.growth_le, S.large.absorb 5 7, S.large.absorb 6 7, Nat.zero_le (s ^ 7)]
  nameLength_le _ hj := Nat.mul_le_mul_left _ (S.growth_pow_le hj)
  short_names := by
    have bits {a : ℕ} (h : a ≤ s) : 2 ^ a ≤ 2 ^ (seedLength s ^ 2 * s) :=
      Nat.pow_le_pow_right Nat.two_pos (h.trans S.le_names)
    have positions := (Nat.le_mul_of_pos_right _ (Nat.pow_pos (NeZero.pos _))).trans S.position_and_elements_le
    rw [card_bitString, card_bitString]
    exact ⟨Nat.lt_two_pow_self.le.trans (bits le_rfl),
      Nat.pow_le_pow_right Nat.two_pos ((S.large_seedLength.le_pow 2).trans (Nat.le_mul_of_pos_right _ S.large.pos)),
      bits S.growth_le, Nat.lt_two_pow_self.le.trans (bits (S.levels_le.trans S.growth_le)),
      ((Nat.le_mul_of_pos_left _ Nat.two_pos).trans positions).trans (bits S.growth_le)⟩
  L_ge := S.family_names_le

end Shallow

end TwoSource.Condenser
