import CircuitMinimization.Scheme.Parameters
import CircuitMinimization.Translation
import LearningDnf.Encryption.FewLookups

/-! # A scheme that never meets the hard circuits

The scheme is the general construction of Three XORs. It is secure under three conditions, (Pads), (Shallow) and (Hint), at two scales.
Appendix A of the paper derives them from a lookup generator and a hard hint problem. That argument is shared with our paper on learning
DNF formulas and is proved in its project: LearningDnf/ManyKeys.lean makes masks for many keys out of the one key of the generator, and
LearningDnf/Encryption/FewLookups.lean concludes the three conditions. Here the two are joined and the parameters are chosen. -/

noncomputable section
namespace CircuitMinimization
open Pke Pke.GeneralProof Filter
open Pke.IndependentFactors (Sig.ka)
open LearningDnf.Encryption (hintIsHard_of_le)

/-- The conditions (Generator) and (Hint) at the scale z and the level L. Some 2^L sums of 2^z products of K lookups, at pointers of z
bits, look random given the tables, and the hint problem with 2^z hidden bits is hard. -/
def TwoConditions (K z L : ℕ) : Prop := LearningDnf.HasLookupGenerator L K z L ∧ Generic.HintIsHard z L

/-- **Theorem 12.1,** with the parameters chosen as functions of t = 2^ℓ. The overhead w can be any fixed root of log ℓ. The scheme has β
bits of security if the two conditions hold at the level L ≥ (β + ℓ) w, at the scales from ℓ/w on, for log⁴ ℓ lookups. -/
theorem the_scheme {r : ℕ} (r_pos : 0 < r) : ∃ E : PolyTimeScheme, ∀ᶠ t : ℕ in atTop, ∀ w β L : ℕ,
    t.log2.log2 ≤ w ^ r → β ≤ t.log2 ^ 2 → (β + t.log2) * w ≤ L →
    (∀ z, t.log2 ≤ z * w → z ≤ L → TwoConditions (t.log2.log2 ^ 4) z L) → E.CcaSecure t (2 ^ β) := by
  -- Theorem A.5, from Three XORs. Each valid triple (W, j, m) has a scheme, which is secure if the three conditions (HypI) hold at both
  -- of the scales m and U m (Both).
  obtain ⟨c₀, a, large, construction, -⟩ := eng
  obtain ⟨R, hR⟩ : ∃ R, R = (E₀ * 2 + 1) * r := ⟨_, rfl⟩
  have pos : 0 < R := hR ▸ Nat.mul_pos (Nat.succ_pos _) r_pos
  -- The rest of Appendix A: our two conditions give the three.
  obtain ⟨c, appendix⟩ := LearningDnf.hypothesis_of_few_lookups large (x := 4 * R) (by omega)
  replace appendix := (ratio_tendsto pos).eventually appendix
  -- Our triples are valid and can be computed from t, so their schemes form one polynomial-time scheme (alongSt).
  obtain ⟨ℓ₀, valid⟩ := eventually_atTop.1 (show ∀ᶠ ℓ in atTop, Ok c₀ (parameters R ℓ) from
    (appendix.and (parameters_large pos c₀)).mono fun _ h => ⟨h.1.1, le_trans (by omega) h.2.2.2⟩)
  obtain ⟨E, b, t₀, key, enc, dec, secure⟩ := alongSt {i // Ok c₀ i} _ _ _
    (fun t => ⟨parameters R (max t.log2 ℓ₀), valid _ (le_max_right ..)⟩) construction (parameters_time R ℓ₀)
  obtain ⟨E', translate⟩ := exists_polyTimeScheme key enc dec
  refine ⟨E', ?_⟩
  filter_upwards [eventually_ge_atTop t₀, tendsto_log2.eventually_ge_atTop ℓ₀, tendsto_log2.eventually appendix,
    tendsto_log2.eventually (parameters_large pos c), tendsto_log2.eventually ((ratio_tendsto pos).eventually
      (by growth : ∀ᶠ j : ℕ in atTop, a * (b + 3) + (4 * R * (E₀ * j + 4) + 2) ≤ 2 ^ j))]
    with t late long ⟨_, appendix⟩ ⟨root, next, wide⟩ ω_large w β L w_large β_le level conditions
  replace secure : β + 2 ≤ 2 ^ (parameters R t.log2).2.2 →
      Both (parameters R t.log2) (a * (β + 2 + b * t.log2 + top (parameters R t.log2))) → (E t).CCA (2 ^ (β + 2)) := by
    simpa only [max_eq_left long] using secure t late (β + 2)
  simp only [Both, top, parameters] at secure
  generalize t.log2 = ℓ at *
  generalize ratio R ℓ = j at *
  have U_pos : 0 < U j := Nat.pow_pos (Nat.two_pow_pos j)
  have time := Nat.mul_div_le ℓ (U j ^ 2)
  have most := lt_two_mul_mul_div (n := ℓ) (σ := U j ^ 2) (by omega)
  generalize ℓ / U j ^ 2 = m at *
  have overhead : U j ^ 2 * 2 ^ j ≤ w := (Nat.pow_le_pow_iff_left r_pos.ne').1
    (le_trans (le_of_eq (by rw [hR, pow_mul, pow_succ _ (E₀ * 2), pow_mul]; rfl)) (root.trans w_large))
  have two : 2 ≤ U j ^ 2 := le_trans (le_trans (by omega)
    (Nat.le_self_pow (by have := six_le Sig.ka (Generic.segments Sig.ka); unfold Generic.E; omega) (2 ^ j)))
    (Nat.le_self_pow two_ne_zero (U j))
  have : 0 < (2 ^ j) ^ c := by positivity
  have ℓ_pos : 0 < ℓ := (Nat.mul_pos (by omega) (by omega)).trans_le time
  have few_bits : β + 2 ≤ 2 ^ m :=
    have : β < 2 ^ ((ℓ.log2 + 1) * 2) := β_le.trans_lt (pow_mul 2 _ 2 ▸ Nat.pow_lt_pow_left Nat.lt_log2_self two_ne_zero)
    lt_of_le_of_lt this (Nat.pow_lt_pow_right one_lt_two (by omega))
  suffices ∀ z, m ≤ z → z ≤ U j * m → HypI Sig.ka (4 * R * (E₀ * j + 4)) j z (a * (β + 2 + b * ℓ + U j ^ 2 * m)) from
    translate <| secure few_bits ⟨this m le_rfl (Nat.le_mul_of_pos_left _ U_pos), this _ (Nat.le_mul_of_pos_left _ U_pos) le_rfl⟩
  intro z lower upper
  -- The level that the construction needs, together with the loss in Appendix A, is at most L.
  have total : a * (β + 2 + b * ℓ + U j ^ 2 * m) + 2 ^ j * (U j * z) ≤ L :=
    calc _ ≤ a * ((b + 3) * (β + ℓ)) + 2 ^ j * (β + ℓ) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (by nlinarith only [time, ℓ_pos, Nat.zero_le (b * β), Nat.zero_le β]))
            (Nat.mul_le_mul_left _ (by nlinarith only [time, Nat.mul_le_mul_left (U j) upper, Nat.zero_le β]))
      _ = (β + ℓ) * (a * (b + 3) + 2 ^ j) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_right (2 ^ j) two; omega)).trans level
  have multiples {k : ℕ} (k_pos : 0 < k) (k_le : k ≤ 2 ^ j) : TwoConditions (ℓ.log2 ^ 4) (k * z) L := conditions _
    (most.le.trans (by
      rw [mul_comm, mul_comm 2]
      exact Nat.mul_le_mul (lower.trans (Nat.le_mul_of_pos_left _ k_pos)) ((Nat.mul_le_mul_left _ (by omega)).trans overhead)))
    ((Nat.mul_le_mul k_le (Nat.le_mul_of_pos_left _ U_pos)).trans (le_of_add_le_right total))
  have lookups : 0 < ℓ.log2 ^ 4 := Nat.pow_pos ((Nat.pow_pos (Nat.two_pow_pos j)).trans_le root)
  refine hypIn padsIff shallowIn (by omega) (appendix z _ _ (by rw [pow_mul']; omega) ?_
    ((multiples one_pos (by omega)).1.mono lookups (le_of_add_le_right total) le_rfl (one_mul z).le total)
    (hintIsHard_of_le (multiples two_pos (by omega)).2 total)
    (hintIsHard_of_le (multiples (Nat.succ_pos (4 * R * (E₀ * j + 4))) (by omega)).2 (le_of_add_le_left total)))
  have : j ≤ E₀ * j := Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by decide) (six_le ..))
  exact (pow_le_pow_mul next 4).trans (Nat.pow_le_pow_right two_pos
    (by rw [mul_comm, mul_assoc]; exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left R (Nat.add_le_add this (by decide)))))

end CircuitMinimization
