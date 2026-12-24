import ThreeXors.Paper.General.Hypothesis
import ThreeXors.Definitions.GeneralTheorem
import Shared.Cryptography.Indist

/-! # The numbers of a setting, and smaller attackers

The numbers of a setting are those of the working definitions, and each part of the hypothesis passes to smaller
attackers. -/

namespace ThreeXors.Paper
open Complexity Cryptography
variable {κ c₀ S S' : ℕ} {ε ε' : ℝ}

theorem exponent_eq (κ : ℕ) : exponent κ = Generic.E κ := by
  rw [exponent, Generic.E, show Generic.segments κ = segments κ from rfl]
  induction segments κ with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, Generic.exponent]

theorem Setting.U_eq (s : Setting κ c₀) : s.U = Generic.U κ s.j := by rw [Setting.U, exponent_eq, Generic.U]

theorem cast_inv (L : ℕ) : (Generic.inv L : ℝ) = 1 / 2 ^ L := by simp [Generic.inv]

theorem PadTree.HasPads.mono {t : PadTree} (h : t.HasPads S ε) (smaller : S' ≤ S) (le : ε ≤ ε') : t.HasPads S' ε' := by
  intro col e he D cut
  obtain ⟨Key, _, _, P, Q, blind, secure⟩ := h col e he D cut
  exact ⟨Key, ‹_›, ‹_›, P, Q, blind, Indist.mono secure smaller le⟩

theorem ShallowWeakPRFExists.mono {n w D : ℕ} (h : ShallowWeakPRFExists n w D S ε) (smaller : S' ≤ S) (le : ε ≤ ε') :
    ShallowWeakPRFExists n w D S' ε' := by
  obtain ⟨a, ha, b, hb, f, depth, program, Coins, _, _, H, isLocal, secure⟩ := h
  exact ⟨a, ha, b, hb, f, depth, program, Coins, ‹_›, ‹_›, H, isLocal, Indist.mono secure smaller le⟩

theorem HintIsHardAt.mono {n : ℕ} [NeZero n] (h : HintIsHardAt n S) (pos : 0 < S') (smaller : S' ≤ S) :
    HintIsHardAt n S' := by
  rintro A ⟨r, C, size, same⟩
  obtain ⟨g, x, fails⟩ := h A ⟨r, C, fun i => (size i).mono smaller, same⟩
  exact ⟨g, x, fails.trans_le (by gcongr)⟩

theorem Setting.Hypothesis.mono {s : Setting κ c₀} {z : ℕ} (h : s.Hypothesis z S) (pos : 0 < S') (smaller : S' ≤ S) :
    s.Hypothesis z S' :=
  ⟨h.pads.mono smaller (by gcongr), h.shallow.mono smaller (by gcongr), h.hint.mono pos smaller⟩

/-- There are settings, whatever the constants are. Take W = 1 and j = 2k, so that ω > k². -/
theorem settings_exist (κ c₀ : ℕ) : Nonempty (Setting κ c₀) := by
  obtain ⟨k, large⟩ := exists_gt (676 * c₀ ^ 2)
  have square : (k + 1) * (k + 1) ≤ 2 ^ (k + k) := pow_add 2 k k ▸ Nat.mul_self_le_mul_self k.lt_two_pow_self
  exact ⟨1, k + k, one_pos, by omega, by nlinarith, by nlinarith⟩

end ThreeXors.Paper
