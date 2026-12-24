import MinRankToLPN.Factors.Split
import PlainMinRank.Decomposition.Regime
import PlainMinRank.OnePoint
import PlainMinRank.Cipher
import PlainMinRank.Rules.Monotone

/-!
# Proposition 7.5 from support learning

This file only joins results of *Encryption from plain MinRank*. Support learning at the point `(0.9, 0.9, 0.5)` gives common-support pads
and hinting circuits, and these give the decomposition of a pseudorandom tensor.
-/

noncomputable section
namespace MinRankToLPN.Factors
open PlainMinRank Filter

variable {l : Filter Scale} [Regime l]

/-- The point `(0.9, 0.9, 0.5)` is among the hard shapes, once the unit of size is large beside the margin. -/
theorem supportHardAt (hard : SupportLearningIsHard l) {h : ℕ} (large : 10 ≤ h) :
    SupportHardAt (PlainMinRank.coarser h l) (9 / 10) (9 / 10) (1 / 2) := by
  intro n k r v pos hk hr hv
  have scale {a b c d : ℕ} (le : (a * b : ℝ) ≤ c * d) : a * (h * b) ≤ c * (h * d) := by
    rw [mul_left_comm a, mul_left_comm c]
    exact Nat.mul_le_mul_left h (by exact_mod_cast le)
  have hk := @scale 9 n 10 k (by push_cast; linarith)
  have hr := @scale 9 n 10 r (by push_cast; linarith)
  have hv := @scale 2 v 1 n (by push_cast; linarith)
  have side : 10 ≤ h * n := large.trans (Nat.le_mul_of_pos_right h pos)
  obtain ⟨e, he⟩ : ∃ e, e = 9 * (h * n) / 10 := ⟨_, rfl⟩
  refine PlainMinRank.eventually_coarser.2 ?_
  filter_upwards [hard (h * n), Regime.large (l := l) 2] with s hard two
  have le {a b : ℕ} (h : a ≤ b) : s.q ^ a ≤ s.q ^ b := Nat.pow_le_pow_right (by omega) h
  have unit := pow_mul s.q h
  refine (hard _ _ (s.q ^ e) (s.q ^ e) (s.q ^ (h * v)) le_rfl le_rfl (le (by omega)) (le (by omega)) (Nat.le_self_pow (by omega) _)
    ((Nat.mul_le_mul_right _ two).trans ?_) ?_ ?_).supportLearning_mono (unit n).ge (unit n).ge
    (le_of_le_of_eq (le (by omega)) (unit k)) (le_of_le_of_eq (le (by omega)) (unit r)) (unit v).ge
  all_goals simp only [← pow_mul, ← pow_succ', ← pow_add]; exact le (by omega)

omit [Regime l] in
/-- MinRank is support learning with one noisy codeword. -/
theorem hardAt_of_supportHardAt {x y z : ℝ} (hard : SupportHardAt l x y z) (hz : 0 ≤ z) : HardAt l x y := fun n k r pos hk hr =>
  (hard n k r 0 pos hk hr (by rw [Nat.cast_zero]; positivity)).mono fun _ h => near_minRank_iff.2 h

/-- Common-support pads and hinting circuits give the decomposition. -/
theorem splits_of_pads {ρ lam g₀ : ℕ} (pads : HasPadsOfAllShapes l ρ lam g₀) (hints : ∀ k, ∃ g, HasHints l g k) (z F : ℕ) :
    ∀ᶠ ν : ℕ in atTop, ∀ᶠ s in l, ∀ d, 0 < d → d ≤ s.q ^ z → Splits d (s.q ^ (ν + ν)) (s.q ^ (F * ν)) s.tests s.ε := by
  filter_upwards [pads.decomposition hints (6 * F) (z + 2), eventually_ge_atTop (z + 2)] with ν decomposition wide
  filter_upwards [decomposition ν, Regime.power_of_two (l := l), Regime.large (l := l) (18 * (F * ν) + 4)]
    with s decomposition ⟨N, unit⟩ large d d_pos small
  have q_pos : 0 < s.q := by omega
  have log : N < s.q := unit ▸ Nat.lt_two_pow_self
  rw [show s.q ^ (F * ν) = 2 ^ (N * (F * ν)) by rw [pow_mul 2, unit]]
  refine splits_of_decomposition (decomposition N _ unit (le_of_eq (by ring))) (Nat.pow_pos q_pos) d_pos ?_ ?_
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show z + 2 ≤ ν + ν by omega)
    rw [he, Nat.add_sub_cancel_left]
    calc _ = d * (18 * (F * ν) * N + 3) * s.q ^ e := by ring
      _ ≤ s.q ^ z * (s.q * s.q) * s.q ^ e := Nat.mul_le_mul_right _ (Nat.mul_le_mul small
        (by linarith [Nat.mul_le_mul large (Nat.add_one_le_of_lt log), Nat.zero_le (F * ν), Nat.zero_le N]))
      _ = _ := by ring
  · calc 4 * d * s.q ^ (3 * ν) ≤ s.q ^ ν * s.q ^ (3 * ν) := Nat.mul_le_mul_right _
          ((Nat.mul_le_mul (by omega) small).trans (pow_succ' s.q z ▸ Nat.pow_le_pow_right q_pos (by omega : z + 1 ≤ ν)))
      _ = _ := by ring

/-- **Proposition 7.5,** in the form `HasSplit`. The number of products can be any small power of the size of the tensor. -/
theorem eventually_splits (hard : SupportLearningIsHard l) : ∃ h > 0, ∀ z F : ℕ, ∀ᶠ ν : ℕ in atTop, ∀ᶠ s in l,
    Splits (s.q ^ z) (s.q ^ (h * ν)) (s.q ^ (h * ν * F)) s.tests s.ε := by
  obtain ⟨h, pos, hints⟩ := hasHints_of_hardAt (x := 9 / 10) (y := 9 / 10) (by norm_num) (by norm_num)
  obtain ⟨ρ, lam, g₀, pads⟩ := pads_of_supportLearning (x := 9 / 10) (y := 9 / 10) (z := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hints := hints (PlainMinRank.coarser 10 l) (Regime.coarser ‹_› (by norm_num))
    (hardAt_of_supportHardAt (supportHardAt hard le_rfl) (by norm_num))
  rw [show PlainMinRank.coarser h (PlainMinRank.coarser 10 l) = PlainMinRank.coarser (10 * h) l by
    simp only [PlainMinRank.coarser, pow_mul]; rfl] at hints
  have regime : Regime (PlainMinRank.coarser (10 * h) l) := Regime.coarser ‹_› (by omega)
  refine ⟨20 * h, by omega, fun z F => ?_⟩
  filter_upwards [splits_of_pads (pads _ regime (supportHardAt hard (by omega))) (fun k => ⟨_, hints k⟩) z (2 * F)] with ν splits
  filter_upwards [PlainMinRank.eventually_coarser.1 splits, Regime.large (l := l) 1] with s splits one
  rw [show s.q ^ (20 * h * ν) = (s.q ^ (10 * h)) ^ (ν + ν) by ring,
    show s.q ^ (20 * h * ν * F) = (s.q ^ (10 * h)) ^ (2 * F * ν) by ring]
  exact splits _ (Nat.pow_pos one) (Nat.pow_le_pow_left (Nat.le_self_pow (by omega) _) z)

end MinRankToLPN.Factors
