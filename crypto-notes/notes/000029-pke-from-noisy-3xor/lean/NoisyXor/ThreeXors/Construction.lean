import NoisyXor.Levels
import LpnObfuscation.General.Attackers
import LpnObfuscation.Conclusions.FixedSetting

/-! # What we take from Three XORs (Section 5.4)

The general construction gives public keys from three objects: (Pads), (Shallow) and (Hint). Its form for circuits with
extra gates is shared with the paper on obfuscation from LPN (note 000022), in whose project it lives. -/

noncomputable section
namespace NoisyXor
open Complexity Cryptography

/-- **Proposition 5.9** holds for `G` and `V`: in every setting `(W, j)`, the three objects against the gates `G` give
public keys against the attackers `V`. -/
def ConstructionWorks (G : GateSet) (V : Attackers) : Prop :=
  ∃ κ c₀, 0 < κ ∧ ∀ W j, Generic.Setting c₀ W j →
    ∀ hardness : Hardness, hardness.Allows (LpnObfuscation.Quoted.Hypothesis G κ W j) → V.PublicKeysExist hardness

/-- If the depth `W` of the cipher is linear in `j`, then `(W, j)` is a setting once `ω = 2 ^ j` is large. -/
theorem eventually_setting (c₀ c E : ℕ) : ∀ᶠ j : ℕ in Filter.atTop, Generic.Setting c₀ (c * (j * E + 1) + 1) j := by
  have quadratic (a : ℕ) : ∀ᶠ j : ℕ in Filter.atTop, a * j ^ 2 ≤ 2 ^ j := by growth
  filter_upwards [Filter.eventually_gt_atTop 0, linear_le_two_pow (c₀ ^ 2 * 2) one_pos,
    quadratic (4 * c₀ ^ 2 * (c * E + c + 13) ^ 2)] with j pos room deep
  rw [Nat.div_one, mul_assoc] at room
  rw [mul_assoc, ← mul_pow] at deep
  refine ⟨Nat.succ_pos _, pos, (Nat.mul_le_mul_left _ (by omega)).trans room,
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 2)).trans deep⟩
  linarith [Nat.le_mul_of_pos_right c pos]

/-- The same attackers, under the name that they have in that project. -/
def Attackers.quoted : Attackers → LpnObfuscation.Attackers
  | classical => .classical
  | quantum gates finite advice => .quantum gates finite advice

/-- It holds whenever the gates are as strong as the attackers. -/
theorem constructionWorks_of_covers {G : GateSet} {V : Attackers} {c : ℕ} (covers : LpnObfuscation.Covers G V.quoted c) :
    ConstructionWorks G V := by
  obtain ⟨κ, general⟩ := LpnObfuscation.Quoted.construction
  obtain ⟨c₀, large, general⟩ := general G
  obtain ⟨loss, construction⟩ := covers.construction large general
  refine ⟨κ, c₀, large.1, fun W j setting hardness objects => ?_⟩
  cases hardness
  · have encryption := (construction.polynomial setting objects).encryption
    cases V <;> exact encryption
  · obtain ⟨r, hr, objects⟩ := objects
    have both := construction.subexponential setting hr objects
    obtain ⟨p, O, fast, secure⟩ := both.obfuscation.plain
    cases V <;> exact ⟨both.encryption, p, O, LpnObfuscation.obfuscatorRunsIn_one_iff.1 fast, secure⟩

theorem constructionWorks_classical : ConstructionWorks noGates .classical :=
  constructionWorks_of_covers (V := .classical) LpnObfuscation.covers_classical

end NoisyXor
