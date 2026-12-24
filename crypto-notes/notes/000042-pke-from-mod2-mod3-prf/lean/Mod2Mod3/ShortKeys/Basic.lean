import Foundations.Math.Growth
import Mod2Mod3.Prediction.HardKey
import Mod2Mod3.Scheme.Layered

/-! # Hard functions with short keys

The hypothesis of Section 12 at one length, and two ways of choosing numbers. `UpExp n θ` and `LowExp n θ` together say
that n(y) = y^(θ + o(1)). -/

namespace Mod2Mod3
open Complexity Cryptography Function
open Pke (UpExp LowExp upExp_floor_rpow lowExp_floor_rpow)

/-- Some layered function with n key bits and at most n^c input bits is mildly unpredictable, for a random key and inputs
whose distribution may depend on it. -/
def HardShortKey (r c q : ℕ) (s : ℝ) (n : ℕ) : Prop :=
  ∃ (p : ℕ) (F : Str n → Str p → F2) (Ω Coins : Type) (_ : Finite Ω) (_ : Nonempty Ω) (_ : Finite Coins) (_ : Nonempty Coins)
    (key : Ω → Str n) (input : Ω → Coins → Str p), p ≤ n ^ c ∧ InClass (uncurry F) r c n ∧
      MildlyUnpredictable (fun ω => F (key ω)) input (sizeBound s n) (1 / n ^ q)

/-- By the minimax theorem, this follows from hardness for the worst key and distribution. -/
theorem hardShortKey_of_not_predictable {r c q n p : ℕ} {s : ℝ} {F : Str n → Str p → F2} (two : 2 ≤ n) (narrow : p ≤ n ^ c)
    (layered : InClass (uncurry F) r c n) (hard : ¬Predictable F Set.univ (sizeBound s n) (1 / n ^ q)) :
    HardShortKey r c (q + 1) s n := by
  obtain ⟨Ω, Coins, _, _, _, _, key, input, hard⟩ := exists_hard_pair (by positivity) hard
  refine ⟨p, F, Ω, Coins, ‹_›, ‹_›, ‹_›, ‹_›, key, input, narrow, layered, hard.mono le_rfl ?_⟩
  rw [div_div, pow_succ]
  gcongr
  exact_mod_cast two

theorem exists_lengths {θ : ℝ} (pos : 0 < θ) : ∃ n : ℕ → ℕ, UpExp n θ ∧ LowExp n θ :=
  ⟨_, upExp_floor_rpow pos.le, lowExp_floor_rpow pos.le⟩

/-- There is room between the security β that we claim and the security s/s₀ that we can afford. -/
theorem exists_margin {s₀ s β : ℝ} (pos : 0 < s₀) (above : s₀ < s) (β_lt : β < s / s₀) : ∃ γ, 1 < γ ∧ β < γ ∧ γ * s₀ < s := by
  obtain ⟨γ, lower, upper⟩ := exists_between (max_lt ((one_lt_div pos).2 above) β_lt)
  exact ⟨γ, (max_lt_iff.1 lower).1, (max_lt_iff.1 lower).2, (lt_div_iff₀ pos).1 upper⟩

end Mod2Mod3
