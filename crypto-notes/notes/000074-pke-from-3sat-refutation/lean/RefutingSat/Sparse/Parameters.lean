import RefutingSat.Sparse.Parities
import RefutingSat.Sparse.Pads
import RefutingSat.Sparse.Programs
import RefutingSat.Sparse.HintingCircuits
import RefutingSat.Forger.Generators

/-!
# The three objects, with their parameters (Section 11.7)

All parameters are powers of one number `w`, which is a small power of `N = log t`. Keys have `2 ^ w` bits, the pads
have `ξ = 31w`, and the hint problem has `2 ^ u` secret bits, where `u` is `N` divided by a fixed power of `w`.
-/

noncomputable section
namespace RefutingSat.Sparse
open Filter PlainMinRank

theorem QuasiHard.stretches (hard : QuasiHard) : Stretches 3 := fun c => by
  have few : ∀ᶠ v : ℕ in atTop, v ^ c ≤ 2 ^ (9 * gain v) := by growth
  filter_upwards [hard c, few] with v hard few
  exact hard.partite.mono (by rw [pow_add, mul_comm]; exact Nat.mul_le_mul_left _ few) le_rfl

/-- The hypotheses (a), (b) and (c) of Theorem 11.5. -/
theorem QuasiHard.exists_objects (hard : QuasiHard) : ∃ c ≥ 2, ∀ C, ∀ᶠ w in atTop, ∀ u N L S,
    w ^ 100 ≤ u → N ≤ w ^ 59 * u → u ≤ w ^ C → L ≤ w ^ C → S ≤ 2 ^ L → HintIsHard u (L + 4) → ∃ dmin,
      Circuits.classical.HasPadsAndHints (31 * w) c N dmin (2 ^ u) S (1 / 2 ^ L) ∧
      Circuits.classical.HasProgramGenerator dmin (w + 2) (w ^ 5 * u) S (1 / 2 ^ L) := by
  obtain ⟨c, two, hinting⟩ := exists_hintingCircuits
  refine ⟨c, two, fun C => ?_⟩
  have numbers : ∀ᶠ w : ℕ in atTop, 25 ≤ w ∧ 4 * (48 * c * (31 * w) ^ 2) ≤ w ^ 3 ∧
      2 ^ 38 * c ^ 4 * (31 * w) ^ 8 ≤ w ^ 9 ∧ 2 * w ^ C + 3 ≤ w ^ (59 + C) ∧ w ^ (59 + C) + 1 ≤ 2 ^ w ∧
      3 * w ≤ w ^ 100 := by growth
  filter_upwards [numbers, exists_pads (exists_systems hard.parities) (59 + C), hard.stretches.generators (59 + C)]
    with w ⟨large, blocks, ratio, level, keys, long⟩ pads generator u N L S u_ge N_le u_le L_le size hints
  have power {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right two_pos h
  have more {a b : ℕ} (h : a ≤ b := by omega) : w ^ a ≤ w ^ b := Nat.pow_le_pow_right (by omega) h
  have top : w ^ 59 * u ≤ w ^ (59 + C) := by rw [pow_add w 59]; exact Nat.mul_le_mul_left _ u_le
  have square : w ^ 18 * N ≤ u * u :=
    calc _ ≤ w ^ 18 * (w ^ 59 * u) := Nat.mul_le_mul_left _ N_le
      _ ≤ _ := by rw [← mul_assoc, ← pow_add]; exact Nat.mul_le_mul_right u (le_trans more u_ge)
  obtain ⟨ϱ, hϱ⟩ : ∃ ϱ, 48 * c * (31 * w) ^ 2 = ϱ := ⟨_, rfl⟩
  have pos : 0 < ϱ := hϱ ▸ Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have dmin_le : 4 * ϱ * u ≤ w ^ 3 * u := Nat.mul_le_mul_right u (hϱ ▸ blocks)
  refine ⟨4 * ϱ * u, ⟨hϱ ▸ Dvd.intro u rfl, ?_, ?_, fun l d above below close _ => ?_, ?_⟩, ?_⟩
  · have : 25 * N ≤ u * u := (Nat.mul_le_mul_right N (large.trans (Nat.le_self_pow (by omega) w))).trans square
    rw [hϱ]
    linarith [Nat.mul_le_mul_left (ϱ ^ 2) this]
  · rw [hϱ, mul_right_comm, Nat.mul_div_cancel _ pos, ← pow_succ']
    exact power (by omega)
  · have wide : u ≤ w ^ 9 * d :=
      (Nat.le_mul_of_pos_left u (by omega)).trans (above.trans (close.trans (Nat.mul_le_mul_right d ratio)))
    have w_pos (a) : 0 < w ^ a := Nat.pow_pos (by omega)
    obtain ⟨P, allowed, looks⟩ := pads l d
      (Nat.le_of_mul_le_mul_left (((more (a := 10)).trans u_ge).trans wide) (w_pos 9))
      (below.trans (Nat.le_of_mul_le_mul_left (square.trans ((Nat.mul_le_mul wide wide).trans_eq (by ring)))
        (w_pos 18)))
      (by omega)
    exact ⟨P, allowed, Cryptography.Indist.mono looks (size.trans (power (by omega))) (inv_two_pow_le (by omega))⟩
  · refine hinting u w N L S size (by omega) ?_ hints
      ((generator _ (power (by omega))).mono (power (by omega)) (by omega))
    calc _ ≤ 2 ^ w * (2 ^ 2) ^ w := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [← pow_mul, ← pow_add]; exact power (by omega)
  · refine ((generator _ le_rfl).mono le_rfl (by omega)).hasProgramGenerator size
      (power ((dmin_le.trans (Nat.mul_le_mul_right u more)).trans top)) ?_
    have : 0 < 4 * ϱ * u := Nat.mul_pos (by omega) (by omega)
    generalize 4 * ϱ * u = h at this dmin_le
    calc _ ≤ h * w * 25 := by linarith [Nat.le_mul_of_pos_left w this, Nat.mul_le_mul_left h large]
      _ ≤ w ^ 3 * u * w * w := by gcongr
      _ = _ := by ring

end RefutingSat.Sparse
