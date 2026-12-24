import ThreeXors.AnyPredicate.NoisyParities.OneHardHiddenBit
import ThreeXors.Background.Translation.SolvingHintProblem
import ThreeXors.ThreeObjects.HintProblem.HardnessWithStretchedLabels

/-! # Noisy parities make the hint problem hard

The proof (`hintFinSt`) starts from a problem with short labels and one hard hidden bit, and stretches the labels with a
length-doubling generator, as Lemma 16.5 does. This generator is also built from noisy parities.

This belongs to step 7 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke Pke.Keys
open Pke.LookupMatrices (long_generator_of_doubling hint_hard_of_short_labels)

/-- One hard hidden bit with labels of m bits, and a length-doubling generator with seeds of m bits, make the hint
problem with 2^y hidden bits hard for size 2^κ. The generator is iterated to stretch each label to 2^y bits. -/
theorem hn_end {m g t y κ : ℕ} (m0 : 0 < m) (room : t + g + 2 ≤ y)
    (base : LongLabels.Gen m (2 * m) (2 ^ g) (2 ^ (κ + 5 * y + 4)) (1 / 2 ^ (κ + 2 * y + 2)))
    (hard : AnyPredicate.Hard m (2 ^ t) (κ + 3 * y + 2)) :
    ¬ThreeXors.HintSolved (2 ^ y) ((2 ^ y) ^ 3) (2 ^ κ) := fun solved => by
  have pw {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  -- Iterate the generator until it has 2^y outputs.
  have T1 : 2 ^ y * 2 ^ g ≤ 2 ^ (2 * y) := by rw [← pow_add]; exact pw (by omega)
  have long := long_generator_of_doubling (N := 2 ^ y) (s' := 2 ^ (κ + 5 * y + 3)) m0 base (by
    have := T1.trans (pw (show 2 * y ≤ κ + 5 * y + 3 by omega))
    rw [pow_succ 2 (κ + 5 * y + 3)]; omega)
  -- Stretch the labels with it, so that a solver for the hint problem would find the hard bit.
  obtain ⟨r, v, f, i₀, hr, hv, hf, ns⟩ := hard
  have vy : v ≤ 2 ^ y := hv.trans (pw (by omega))
  have vT : v * (2 ^ y * 2 ^ g) ≤ 2 ^ (2 * y) :=
    (Nat.mul_le_mul_right _ hv).trans (by rw [← pow_add, ← pow_add]; exact pw (by omega))
  have cu : 2 ^ t ≤ 2 ^ (2 * y) := pw (by omega)
  have k1 : 2 ^ κ ≤ 2 ^ (κ + 3 * y) := pw (by omega)
  have k2 : 2 ^ (2 * y) ≤ 2 ^ (κ + 3 * y) := pw (by omega)
  have k3 : 2 ^ (κ + 3 * y + 2) = 4 * 2 ^ (κ + 3 * y) := by ring
  have k4 : 2 ^ (κ + 3 * y + 1) = 2 * 2 ^ (κ + 3 * y) := by ring
  refine hint_hard_of_short_labels (s' := 2 ^ (κ + 3 * y + 1)) (Z := 2 ^ κ) hf long vy ?_ ?_ (by omega)
    (by rw [mul_left_comm]; omega) ?_ ns (LongLabels.hintSolved_back' solved)
  -- The circuit for the long labels fits in the size that the hint problem allows.
  · have : 2 ^ (2 * y + 2) ≤ (2 ^ y) ^ 3 := by rw [← pow_mul]; exact pw (by omega)
    rw [pow_add _ _ 2] at this; omega
  -- The generator is secure against the whole reduction.
  · have p := Nat.two_pow_pos (κ + 3 * y + 1)
    have a : (2 * 2 ^ (κ + 3 * y + 1) + 1) * (2 ^ y * 2 ^ g) ≤ (3 * 2 ^ (κ + 3 * y + 1)) * 2 ^ (2 * y) :=
      Nat.mul_le_mul (by omega) T1
    have b : 2 ^ (κ + 3 * y + 1) ≤ 2 ^ (κ + 3 * y + 1) * 2 ^ (2 * y) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have e : 2 ^ (κ + 5 * y + 3) = 4 * (2 ^ (κ + 3 * y + 1) * 2 ^ (2 * y)) := by ring
    rw [mul_assoc 3] at a; omega
  -- The advantage for the hard bit, plus that for all the stretched labels, is at most 2^-κ.
  · have a : (1 : ℝ) / 2 ^ (κ + 3 * y + 2) ≤ 1 / 2 ^ (κ + 1) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have b : ((v * 2 : ℕ) : ℝ) * (((2 ^ y : ℕ) : ℝ) * (1 / 2 ^ (κ + 2 * y + 2))) ≤ 1 / 2 ^ (κ + 1) := by
      rw [← mul_assoc, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have : v * 2 * 2 ^ y * 2 ^ (κ + 1) ≤ 2 ^ (κ + 2 * y + 2) :=
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ vy))).trans (le_of_eq (by ring))
      exact_mod_cast this
    have e : (1 : ℝ) / ((2 ^ κ : ℕ) : ℝ) = 1 / 2 ^ (κ + 1) + 1 / 2 ^ (κ + 1) := by
      push_cast; rw [pow_succ, ← div_div]; exact (add_halves _).symm
    rw [e]; exact add_le_add a b

/-- The h hybrids of the sampler, with advantage 1/w² each, cost at most 1/8. -/
theorem sampler_hybrids_le_eighth {h w : ℕ} (w0 : 0 < w) (le : h * 8 ≤ w ^ 2) :
    (h : ℝ) * (1 / (w : ℝ) ^ 2) ≤ 1 / 8 := by
  have p : (0 : ℝ) < w := Nat.cast_pos.2 w0
  rw [mul_one_div, div_le_div_iff₀ (pow_pos p 2) (by norm_num), one_mul]
  exact_mod_cast le

/-- Use the assumption at two key lengths. A short key gives the generator, and a longer one has enough samples for
labels that are as long as the generator's seed. -/
theorem hintFinSt (wa : WalkExists) (le : WalkGivesWordSampler) (cu : FewerSamplesStayPseudorandom)
    (te : PseudorandomSamplesHideKey) (so : SortedSamplesHideKey) (lo : NoisySamplesGiveLabels)
    (ge : NoisySamplesGiveGenerator) : ParitiesMakeHintHard := fun k d b hd => by
  obtain ⟨c, l₀, c0, hard⟩ := parities_give_hard_hidden_bit te so lo k d b hd
  obtain ⟨cW, cW0, wa⟩ := wa
  obtain ⟨cG, ge⟩ := ge
  obtain ⟨C, hC⟩ : ∃ C, C = cW * (b + 1) ^ 2 := ⟨_, rfl⟩
  have C0 : 0 < C := hC ▸ Nat.mul_pos cW0 (Nat.pow_pos (Nat.succ_pos b))
  obtain ⟨F, hF⟩ : ∃ F, F = c * (4 * d * (2 * d + 3)) + (cG + 1) * (C * (2 * d + 3)) + cG := ⟨_, rfl⟩
  refine ⟨F + 32, l₀ + k + 24 * C + 46, by omega, fun a z y κ ab hz hy few' dec' => ?_⟩
  have lvl : 32 * (κ + y) ≤ (F + 32) * (κ + y) := Nat.mul_le_mul_right _ (by omega)
  have few := lvl.trans few'
  -- The assumption holds for any smaller number of samples.
  have dec (u M : ℕ) (zu : z ≤ u) (hM : M ≤ 2 ^ (u + u / d)) :
      Uni (xr k) a b u (Fin M) (2 ^ (32 * (κ + y))) (1 / (u : ℝ) ^ 2) :=
    (cu.1 k _ a b u _ (Fin M) _ _ (by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]; exact hM)
      (dec' u zu)).mono (Nat.pow_le_pow_right two_pos lvl) le_rfl
  clear lvl few' dec'
  -- The generator uses keys of 2^w bits, and the labels keys of 2^u bits. The sampler reads words of h bits.
  obtain ⟨w, hw⟩ : ∃ w, w = d * (2 * z) := ⟨_, rfl⟩
  have zw : 2 * z ≤ w := hw ▸ Nat.le_mul_of_pos_left _ hd
  have wd : w / d = 2 * z := by rw [hw]; exact Nat.mul_div_cancel_left _ hd
  have wz : (2 * d + 3) * z = w + 3 * z := by rw [hw]; ring
  obtain ⟨u, hu⟩ : ∃ u, u = 4 * d * (w + 2 * z + 1) := ⟨_, rfl⟩
  have zu : z ≤ u := by rw [hu, mul_assoc]; have := Nat.le_mul_of_pos_left (w + 2 * z + 1) hd; omega
  have uc : u ≤ c * u := Nat.le_mul_of_pos_left _ c0
  obtain ⟨h, hh⟩ : ∃ h, h = C * (1 + (w + 2 * z + 3)) := ⟨_, rfl⟩
  have h1 : 1 + (w + 2 * z + 3) ≤ h := hh ▸ Nat.le_mul_of_pos_left _ C0
  -- The circuits for the generator and for the short labels are much smaller than 2^y.
  have room : c * u + (cG * h + cG) + h + 32 * z ≤ y := by
    have a₁ : u ≤ 4 * d * (w + 3 * z) := hu ▸ Nat.mul_le_mul_left _ (by omega)
    have a₂ : h ≤ C * (w + 3 * z) := hh ▸ Nat.mul_le_mul_left _ (by omega)
    have b₁ := Nat.mul_le_mul_left c a₁
    have b₂ := Nat.mul_le_mul_left cG a₂
    have b₃ : cG ≤ cG * z := Nat.le_mul_of_pos_right _ (by omega)
    have e : (F + 32) * z = c * (4 * d * ((2 * d + 3) * z)) + cG * (C * ((2 * d + 3) * z)) + C * ((2 * d + 3) * z) +
        cG * z + 32 * z := by
      rw [hF]; ring
    rw [e, wz] at hy; omega
  -- The generator adds up ν copies. Its seed has m bits, and the short key has 2m samples to spare.
  obtain ⟨ν, hν⟩ : ∃ ν, ν = κ + 2 * y + 2 + (w + 2 * z) + 3 := ⟨_, rfl⟩
  have n0 := Nat.two_pow_pos w
  obtain ⟨m, hm⟩ : ∃ m, m = ν * (h * (2 ^ w + 1)) := ⟨_, rfl⟩
  have hM : 2 * m ≤ 2 ^ (w + 2 * z) := by
    calc _ ≤ 2 * (ν * (h * (2 * 2 ^ w))) :=
           hm ▸ Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
      _ = 2 ^ w * (4 * ν * h) := by ring
      _ ≤ 2 ^ w * (2 ^ z * 2 ^ z) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
      _ = _ := by ring
  have m0 : 0 < m := hm ▸ Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  -- Build the generator from the short key.
  have sm : h * 8 ≤ w ^ 2 := by
    calc _ ≤ C * (3 * w) * 8 := Nat.mul_le_mul_right _ (hh ▸ Nat.mul_le_mul_left _ (by omega))
      _ = 24 * C * w := by ring
      _ ≤ w * w := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have lev := le a b h 1 _ (wa a b h 1 (w + 2 * z + 3) ab (by rw [← hC]; exact hh.ge))
  have base := ge k _ a b w h _ ν m (w + 2 * z) h (κ + 2 * y + 2) (32 * (κ + y))
    (κ + 5 * y + 4) _ hm hM le_rfl (by omega) (by omega) (by omega) (by omega) le_rfl hν.ge (by omega)
    (sampler_hybrids_le_eighth (by omega) sm) lev (dec w _ (by omega) (by rw [wd]; exact hM))
  -- Build the hard hidden bit from the long key, and combine the two.
  have u8 : (1 : ℝ) / (u : ℝ) ^ 2 ≤ 1 / 8 := by
    have := sampler_hybrids_le_eighth (h := 1) (w := u) (by omega)
      (le_trans (by decide) (Nat.pow_le_pow_left (show 3 ≤ u by omega) 2))
    rwa [Nat.cast_one, one_mul] at this
  exact hn_end m0 (by omega) base (hard a (w + 2 * z) m _ _ u ab hu (by omega)
    (le_trans (by omega) (hM.trans (Nat.pow_le_pow_right two_pos (by omega))))
    (le_trans (by omega) (few.trans (Nat.pow_le_pow_right two_pos (by omega)))) (by omega)
    ((dec u _ zu le_rfl).mono le_rfl u8))

end NoisyParity
