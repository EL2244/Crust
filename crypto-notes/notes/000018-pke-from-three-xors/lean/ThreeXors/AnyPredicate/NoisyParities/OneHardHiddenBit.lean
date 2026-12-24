import ThreeXors.AnyPredicate.NoisyParities.NoisySamplesAndSteps
import ThreeXors.ThreeObjects.HintProblem.SumOfHiddenBits

/-! # One hard hidden bit

Pseudorandom noisy parities give a hint problem, with short labels, in which one hidden bit is very hard to guess.

This belongs to step 7 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke Pke.Keys

/-- Noisy parities on 2^u key bits give a hint problem of size 2^(cu), with labels of m bits, in which one hidden bit
cannot be guessed with advantage 2^-E in size 2^E. The key is hard to list, it stays so after sorting, the sorted
samples give labels, and an XOR of copies amplifies the hardness as in Lemma 16.4. -/
theorem parities_give_hard_hidden_bit (te : PseudorandomSamplesHideKey) (so : SortedSamplesHideKey)
    (lo : NoisySamplesGiveLabels) (k d b : ℕ) (hd : 0 < d) :
    ∃ c l₀, 0 < c ∧ ∀ (a l m E j u : ℕ), 2 * a ≤ b →
      u = 4 * d * (l + 1) → l₀ ≤ l → m ≤ 2 ^ (l + 1) → E + 2 * u + 5 ≤ 2 ^ l → 7 * E + c * u ≤ j →
      Uni (xr k) a b u (Fin (2 ^ (u + u / d))) (2 ^ j) (1 / 8) → AnyPredicate.Hard m (2 ^ (c * u)) E := by
  obtain ⟨cT, Te⟩ := te
  obtain ⟨cS, So⟩ := so
  obtain ⟨cL, Lo⟩ := lo
  obtain ⟨cX, Xo⟩ := AnyPredicate.labels_give_hard_bit
  refine ⟨cX * (3 * cL + 2) + cX + 3 * cL + 3 * cS + 3 * cT + 3, k + 4 * (cL * (b + 1) ^ 2) + cT * (b + 1) ^ 2 + 20,
    Nat.succ_pos _, fun a l m E j u ab hu a3 mlt a2 a1 uni => ?_⟩
  have ud : u / d = 4 * (l + 1) := by rw [hu, mul_right_comm]; exact Nat.mul_div_cancel _ hd
  have u4 : 4 * (l + 1) ≤ u := ud ▸ Nat.div_le_self u d
  clear hu
  -- Each of the four reductions has size 2^O(u). The labels must resist size 2^K.
  have b₀ : cT ≤ cT * u := Nat.le_mul_of_pos_right _ (by omega)
  have b₁ : cL ≤ cL * u := Nat.le_mul_of_pos_right _ (by omega)
  have b₂ : cS ≤ cS * u := Nat.le_mul_of_pos_right _ (by omega)
  have b₃ : cX ≤ cX * u := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = 3 * (cL * u) + 2 * u := ⟨_, rfl⟩
  have ec : (cX * (3 * cL + 2) + cX + 3 * cL + 3 * cS + 3 * cT + 3) * u =
      cX * τ + cX * u + 3 * (cL * u) + 3 * (cS * u) + 3 * (cT * u) + 3 * u := by rw [hτ]; ring
  have e0 : cT * (2 * u) = 2 * (cT * u) := by ring
  have e1 : cL * (2 * u) = 2 * (cL * u) := by ring
  have e2 : cS * (2 * u) = 2 * (cS * u) := by ring
  rw [ec] at a1 ⊢
  clear ec
  obtain ⟨K, hK⟩ : ∃ K, K = 7 * E + cX * τ + cX := ⟨_, rfl⟩
  -- The labels need G samples at each position, and sorting takes 3u times as many. The 2^(4(l + 1)) are enough.
  have P2 : 2 ^ (l + 1) = 2 * 2 ^ l := by ring
  have u3 : 3 * u ≤ 2 ^ (l + 1) := by omega
  have u2 : 2 * u + 1 ≤ 2 ^ (l + 1) := by omega
  have k8 : 4 * (cL * (b + 1) ^ 2) ≤ 2 ^ (l + 1) := by omega
  have cJ : Fintype.card (Fin m ⊕ Fin m) = m + m := by simp
  obtain ⟨G, hG⟩ : ∃ G, G = 2 * (m + m) * (cL * (b + 1) ^ 2 * (2 * u + 1)) := ⟨_, rfl⟩
  have fit : G * (2 ^ u * (3 * u)) ≤ 2 ^ (u + u / d) := by
    calc _ = 2 ^ u * (4 * (cL * (b + 1) ^ 2) * m * ((2 * u + 1) * (3 * u))) := by
           rw [hG]; generalize cL * (b + 1) ^ 2 = Z; ring
      _ ≤ 2 ^ u * (2 ^ (l + 1) * 2 ^ (l + 1) * (2 ^ (l + 1) * 2 ^ (l + 1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul k8 mlt) (Nat.mul_le_mul u2 u3))
      _ = _ := by rw [ud]; ring
  have many : cT * (b + 1) ^ 2 * 2 ^ u ≤ 2 ^ (u + u / d) := by
    rw [pow_add 2 u, mul_comm (2 ^ u)]
    exact Nat.mul_le_mul_right _ (le_trans (show _ ≤ 2 ^ (l + 1) by omega) (Nat.pow_le_pow_right two_pos (by omega)))
  have Mτ : 2 ^ (u + u / d) ≤ 2 ^ (2 * u) := Nat.pow_le_pow_right two_pos (by omega)
  have nG : 2 ^ u * G ≤ 2 ^ (2 * u) :=
    le_trans (le_trans (le_of_eq (mul_comm _ _)) (Nat.mul_le_mul_left G (Nat.le_mul_of_pos_right _ (by omega))))
      (fit.trans Mτ)
  have f4 : 32 * 2 ^ (2 * u) ≤ 2 ^ (3 * u) :=
    le_trans (le_of_eq (by ring)) (Nat.pow_le_pow_right two_pos (show 2 * u + 5 ≤ 3 * u by omega))
  have m2 : m + m ≤ 2 ^ u := le_trans (Nat.add_le_add mlt mlt)
    (le_trans (le_of_eq (by ring)) (Nat.pow_le_pow_right two_pos (show l + 2 ≤ u by omega)))
  -- The assumed security covers the sizes of the reductions.
  have sz : 2 * 2 ^ K + 2 ^ (cL * (2 * u) + cL) + 2 ^ (cS * (2 * u) + cS) + 2 ^ (cT * (2 * u) + cT) ≤ 2 ^ j := by
    obtain ⟨X, hX⟩ : ∃ X, X = K + 3 * (cL * u) + 3 * (cS * u) + 3 * (cT * u) := ⟨_, rfl⟩
    have b1 : 2 ^ K ≤ 2 ^ X := Nat.pow_le_pow_right two_pos (by omega)
    have b2 : 2 ^ (cL * (2 * u) + cL) ≤ 2 ^ X := Nat.pow_le_pow_right two_pos (by omega)
    have b3 : 2 ^ (cS * (2 * u) + cS) ≤ 2 ^ X := Nat.pow_le_pow_right two_pos (by omega)
    have b4 : 2 ^ (cT * (2 * u) + cT) ≤ 4 * 2 ^ X :=
      le_trans (Nat.pow_le_pow_right two_pos (show _ ≤ X + 2 by omega)) (le_of_eq (by ring))
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 b1) b2) b3) b4).trans
      (le_trans (le_of_eq (by ring)) (Nat.pow_le_pow_right two_pos (show X + 3 ≤ j by omega)))
  -- The key is hard to list.
  have ku : k ≤ 2 * u := by omega
  obtain ⟨k0, hidU⟩ := Te k _ a b u _ _ (2 * u) ab (by omega) ku Mτ many (uni.mono sz le_rfl)
  -- It stays so when the samples are sorted by their first position.
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [xr_succ] at hidU
  have hid := So k _ a b u G (3 * u) _ _ (2 * u) (by omega) (by omega) Mτ fit
    (le_trans (Nat.mul_le_mul (by decide) nG) f4) hidU
  -- The sorted samples give labels of 2m bits.
  have lock := Lo (Fin m ⊕ Fin m) k _ a b u _ G (2 ^ K) (2 * u) ab (by omega) (by omega) (by omega) nG
    (by rw [cJ]; exact hG.ge) le_rfl hid
  -- An XOR of copies makes one hidden bit very hard.
  have uτ : 2 ^ u ≤ 2 ^ τ := Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨r, v, f, i₀, hr, hv, hf, hard⟩ := Xo (2 ^ u) m _ τ E K uτ (le_trans (Nat.le_add_right m m) (m2.trans uτ))
    (le_trans (show E ≤ 2 ^ l by omega) (Nat.pow_le_pow_right two_pos (by omega)))
    (Nat.pow_le_pow_right two_pos (by omega)) hK.ge lock
  have top : 2 ^ (cX * τ + cX) ≤ 2 ^ (cX * τ + cX * u + 3 * (cL * u) + 3 * (cS * u) + 3 * (cT * u) + 3 * u) :=
    Nat.pow_le_pow_right two_pos (by omega)
  exact ⟨r, v, f, i₀, hr.trans top, hv.trans top, hf.mono top, hard⟩

end NoisyParity
