import TriangleKeys.Protocol.Inverters
import TriangleKeys.Protocol.ManyBits
import TriangleKeys.Triangles.Detection
import TriangleKeys.Triangles.SquareBlocks
import TriangleKeys.Triangles.Values

/-!
# The security of Construction 2.1 (Section 9.2)

The reduction has been applied in `withstands_of_blocks`, and what is left is to choose the size of the blocks.
-/

namespace TriangleKeys
open Filter
set_option synthInstance.maxSize 2048

variable {m : Model} {sizes : Sizes} {β τ E : ℝ}

/-- Eve's runs are cheap enough if the blocks are large, and the masks if they are small. Below `β_τ` there is room for both. -/
theorem withstands_of_needs (two : 2 < τ) (hard : Needs m sizes τ (HasClique 3)) (parties : ω' m < β) (lt : β < eveExponent m τ) :
    Withstands m sizes triangleProtocol β := by
  have le := hard.le_ω
  have three := ω_lt m
  have slack : 0 < (3 - τ) * (ω m - 2) / (τ - 2) := div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  rw [eveExponent, lt_sub_comm] at lt
  have room : (3 - τ) / (3 - β) < (τ - 2) / (ω m - 2) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith [(div_lt_iff₀ (sub_pos.2 two)).1 lt]
  obtain ⟨σ, large, small⟩ := exists_rat_btwn room
  have pos : (0 : ℝ) < σ := (div_pos (by linarith) (by linarith)).trans large
  have le_one : σ ≤ (1 : ℝ) := small.le.trans ((div_le_one (by linarith)).2 (by linarith))
  rw [div_lt_iff₀ (by linarith)] at large
  rw [lt_div_iff₀ (by linarith)] at small
  exact withstands_of_blocks (σ := σ) (by exact_mod_cast pos) (by exact_mod_cast le_one) hard parties (by linarith) (by linarith)

/-! ## What follows once the protocol withstands more than its parties cost -/

theorem Withstands.with_parties (h : Withstands m sizes triangleProtocol β) (m' : Model) (lt : ω' m' * E < β) :
    ∃ ν > 0, Works m' triangleProtocol ν ∧ Withstands m sizes triangleProtocol (ν * E) := by
  have := two_le_ω' m'
  obtain ⟨ν, above, le⟩ : ∃ ν > ω' m', ν * E ≤ β := by
    rcases le_or_gt E 0 with nonpos | positive
    · exact ⟨ω' m' + 1, by linarith, by linarith⟩
    · exact ⟨β / E, (lt_div_iff₀ positive).2 lt, (div_mul_cancel₀ _ positive.ne').le⟩
  exact ⟨ν, by linarith, cost_of_the_parties m' ν above, h.mono le⟩

theorem Withstands.hasSecurityExponent (h : Withstands m sizes triangleProtocol β) (lt : ω' m * E < β) :
    HasSecurityExponent m sizes triangleProtocol E :=
  h.with_parties m lt

theorem Withstands.consequences {β' : ℝ} (h : Withstands m sizes triangleProtocol β') (parties : ω' m < β') (lt : β < β') :
    Withstands m sizes triangleProtocol β ∧ OneWay m sizes triangleSum β ∧ EncryptsManyBits m sizes triangleProtocol β := by
  have := two_le_ω' m
  obtain ⟨ν, above, below⟩ := exists_between parties
  exact ⟨h.mono lt.le, Withstands.oneWay h large_side (max_lt lt (below.trans_le' (by exponents))),
    h.encryptsManyBits (cost_of_the_parties m ν above) below lt⟩

/-! ## The theorems -/

/-- **Theorem 9.3.** -/
theorem fixed_hardness : FixedHardness := fun _ _ _ _ two hard parties lt =>
  let ⟨_, above, below⟩ := exists_between lt
  (withstands_of_needs two hard (parties.trans above) below).consequences (parties.trans above) above

/-- If triangles are as hard as products, then blocks of nearly `n` vertices serve for every `β < ω`. -/
theorem secure_below_ω (two : 2 < ω m) (hard : ∀ τ < ω m, Needs m sizes τ (HasClique 3)) (lt : β < ω m) :
    Withstands m sizes triangleProtocol β ∧ OneWay m sizes triangleSum β ∧ EncryptsManyBits m sizes triangleProtocol β := by
  have three := ω_lt m
  obtain ⟨β', above, below⟩ := exists_between (max_lt lt (show ω' m < ω m by linarith [ω'_le m]))
  obtain ⟨lt, parties⟩ := max_lt_iff.1 above
  obtain ⟨σ, large, small⟩ := exists_rat_btwn ((div_lt_one (by linarith)).2 (by linarith) : (3 - ω m) / (3 - β') < 1)
  have pos : (0 : ℝ) < σ := (div_pos (by linarith) (by linarith)).trans large
  -- Each term of (3.2) is less than `n ^ ω`, the first because `β < ω` and the second because `2 < ω`.
  have runs : 3 * (1 - σ) + σ * β' < ω m := by linarith [(div_lt_iff₀ (by linarith)).1 large]
  have products : 2 * (1 - σ) + σ * ω m < ω m := by linarith [mul_pos (sub_pos.2 small) (sub_pos.2 two)]
  obtain ⟨τ, above, below⟩ := exists_between (max_lt runs products)
  exact (withstands_of_blocks (σ := σ) (by exact_mod_cast pos) (by exact_mod_cast small.le) (hard τ below) parties
    (max_lt_iff.1 above).1 (max_lt_iff.1 above).2).consequences parties lt

/-- **Theorem 2.2.** -/
theorem main_theorem : MainTheorem := fun m sizes two hard => by
  have pos : 0 < ω' m := by linarith [two_le_ω' m]
  refine ⟨fun β lt => (secure_below_ω two hard lt).1, fun E lt => ?_, (one_lt_div pos).2 (by linarith [ω'_le m])⟩
  obtain ⟨β, above, below⟩ := exists_between ((lt_div_iff₀' pos).1 lt)
  exact (secure_below_ω two hard below).1.hasSecurityExponent above

/-- Bilinear algorithms are available in every model, so `ω' ≤ 1 + ω / 2` holds across models for the usual exponent. -/
theorem explicit_parties : ExplicitParties := fun m m' sizes two hard => by
  have pos : 0 < ω' m' := by linarith [two_le_ω' m']
  refine ⟨fun E lt => ?_, fun usual => (one_lt_div pos).2 (by linarith [ω'_le m', (exponents_of_products m').2.2.2.1])⟩
  obtain ⟨β, above, below⟩ := exists_between ((lt_div_iff₀' pos).1 lt)
  exact (secure_below_ω two hard below).1.with_parties m' above

theorem public_key : PublicKey := fun _ _ two hard _ lt => (secure_below_ω two hard lt).2.2

theorem one_way_function : OneWayFunction := ⟨fun _ => one_value, fun _ _ two hard _ lt => (secure_below_ω two hard lt).2.1⟩

/-- If the first two alternatives fail, then the hypotheses of Theorem 2.2 hold. -/
theorem trichotomy : Trichotomy := fun m w mem => by
  have le : ω m ≤ w := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    exacts [le_rfl, (exponents_of_products m).2.2.2.1]
  refine or_iff_not_imp_left.2 fun two => or_iff_not_imp_left.2 fun slow => ?_
  -- Triangles are no harder than the model's products, so `w` is the model's exponent.
  obtain rfl : ω m = w := le.eq_of_not_lt fun lt =>
    let ⟨τ, above, below⟩ := exists_between lt
    slow ⟨τ, below, triangles_from_products m τ above⟩
  have hard (τ) (lt : τ < ω m) : Needs m .infinitelyMany τ (HasClique 3) := fun A cost =>
    not_eventually.1 fun solves => slow ⟨τ, lt, A, cost, solves⟩
  obtain ⟨-, exponents, gap⟩ := main_theorem m _ ((two_le_ω m).lt_of_ne' two) hard
  obtain ⟨E, above, below⟩ := exists_between gap
  exact ⟨E, above, exponents E below⟩

/-- If the second alternative fails, then the usual exponent is the model's. -/
theorem explicit_trichotomy : ExplicitTrichotomy := fun m m' => by
  refine or_iff_not_imp_left.2 fun two => or_iff_not_imp_left.2 fun slow => ?_
  have usual : ω m = Shared.matMulExponent F2 := (exponents_of_products m).2.2.2.1.eq_of_not_lt fun lt =>
    let ⟨τ, above, below⟩ := exists_between lt
    slow ⟨τ, below, triangles_from_products m τ above⟩
  rw [← usual] at two slow
  have hard (τ) (lt : τ < ω m) : Needs m .infinitelyMany τ (HasClique 3) := fun A cost =>
    not_eventually.1 fun solves => slow ⟨τ, lt, A, cost, solves⟩
  obtain ⟨exponents, gap⟩ := explicit_parties m m' _ ((two_le_ω m).lt_of_ne' two) hard
  obtain ⟨E, above, below⟩ := exists_between (gap usual)
  exact ⟨E, above, exponents E below⟩

/-- Above the threshold, `β_τ` exceeds the bound `1 + ω / 2` on the parties' exponent. -/
theorem threshold : Threshold := fun m => by
  have two := two_le_ω m
  have pos : 0 < ω m := by linarith
  refine ⟨?_, fun sizes τ above hard => ?_⟩
  · have : 1.683 < 4 / ω m := (lt_div_iff₀ pos).2 (by linarith [ω_lt m])
    linarith
  have : 4 / ω m ≤ 2 := (div_le_iff₀ pos).2 (by linarith)
  have hardEnough : (4 - τ) * ω m < 4 := (lt_div_iff₀ pos).1 (by linarith)
  have gap : 1 + ω m / 2 < eveExponent m τ := by
    rw [eveExponent, lt_sub_comm, div_lt_iff₀ (by linarith)]
    linarith
  obtain ⟨β, parties, below⟩ := exists_between ((ω'_le m).trans_lt gap)
  have flat : 0 < ω' m := by linarith [two_le_ω' m]
  obtain ⟨E, one, lt⟩ := exists_between ((one_lt_div flat).2 parties)
  exact ⟨E, one, (withstands_of_needs (by linarith) hard parties below).hasSecurityExponent ((lt_div_iff₀' flat).1 lt)⟩

/-- The threshold is the value of `τ` at which `β_τ = ω'`. -/
theorem exponent_from_hardness : ExponentFromHardness := fun m => by
  have two := two_le_ω m
  have flat := two_le_ω' m
  have split := ω'_le m
  have pos : 0 < 1 + ω m - ω' m := by linarith
  refine ⟨?_, fun sizes τ above hard => ?_⟩
  · rw [show 4 - 4 / ω m = (4 * ω m - 4) / ω m by field_simp, div_le_div_iff₀ pos (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 two) (sub_nonneg.2 split)]
  replace above := (div_lt_iff₀ pos).1 above
  have large : 2 < τ := lt_of_mul_lt_mul_right (by linarith) pos.le
  have gap : ω' m < eveExponent m τ := by
    rw [eveExponent, lt_sub_comm, div_lt_iff₀ (by linarith)]
    linarith
  refine ⟨(one_lt_div (by linarith)).2 gap, fun E lt => ?_⟩
  obtain ⟨β, more, below⟩ := exists_between (max_lt gap ((lt_div_iff₀' (by linarith)).1 lt))
  exact (withstands_of_needs large hard (max_lt_iff.1 more).1 below).hasSecurityExponent (max_lt_iff.1 more).2

end TriangleKeys
