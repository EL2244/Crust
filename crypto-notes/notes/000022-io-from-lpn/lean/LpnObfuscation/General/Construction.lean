import LpnObfuscation.ExactStatements
import LpnObfuscation.ThreeXors.Quoted
import Shared.Cryptography.ExtraGates.Definitions

/-! # The general construction of Three XORs (Theorem 8.6), in the words of the shared library -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography
open Generic (Large Setting U)

/-- A setting `(W, j)` and a scale `m`. The construction uses the two scales `m` and `U m`. -/
structure Parameters where
  (W j m : ℕ)

namespace Parameters
variable (P : Parameters)

/-- The paper's `n₁`. The longest tables have `2 ^ n₁` entries. -/
def coordinates (κ : ℕ) : ℕ := U κ P.j ^ 2 * P.m

def Valid (c₀ : ℕ) : Prop := Setting c₀ P.W P.j ∧ c₀ ≤ P.m

/-- The three demands are met at both scales, at a level `L ≤ 2 ^ m`. The bound is there because a bad common random string, which
has probability `2 ^ -2 ^ m`, must be no more likely than the advantage allows. -/
structure Meets (G : GateSet) (κ L : ℕ) : Prop where
  level : L ≤ 2 ^ P.m
  small : Quoted.Hypothesis G κ P.W P.j P.m L
  large : Quoted.Hypothesis G κ P.W P.j (U κ P.j * P.m) L

end Parameters

/-- The parameters `P a` are easy to compute, and their tables can be written down in time polynomial in `T a`. -/
structure Affordable (κ : ℕ) {α : Type} [Coded α] (T : α → ℕ) (P : α → Parameters) : Prop where
  computable : PolyTime fun a => ((P a).W, (P a).j, (P a).m)
  constructible : PolyTimeIn T T
  tables : ∃ c, ∀ a, 2 ^ (P a).coordinates κ ≤ (codeLength a + T a + 1) ^ c

/-- **Theorem 8.6.** All affordable parameters give a scheme and obfuscators that are almost always correct. They are secure
against `V` at the level `β` if the three demands are met against `G` at the level `loss * (β + n₁)`. For an obfuscator,
the number `l` of inputs is added to `β`, since the proof goes through the `2 ^ l` inputs one by one. -/
structure Construction (V : Attackers) (G : GateSet) (κ c₀ loss : ℕ) : Prop where
  large : Large κ c₀
  loss_pos : 0 < loss
  encryption {T : ℕ → ℕ} {P : ℕ → Parameters} : Affordable κ T P →
    ∃ (p s c : ℕ → ℕ) (E : ∀ a, Encryption (Str (p a)) (Str (s a)) F2 (Str (c a))), EncryptionRunsIn T E ∧
      ∀ a, (P a).Valid c₀ → (E a).CorrectForMostKeys (1 / 2 ^ 2 ^ (P a).m) ∧
        ∀ β, (P a).Meets G κ (loss * (β + (P a).coordinates κ)) → V.CCA (E a) (2 ^ β) (1 / 2 ^ β)
  withSetup {α : Type} [Coded α] {T l t : α → ℕ} {P : α → Parameters} : Affordable κ T P → PolyTime l → PolyTime t →
    ∃ O : ∀ a, SetupObfuscator (l a) (t a), SetupRunsIn T O ∧
      ∀ a, (P a).Valid c₀ → 0 < l a → l a ≤ 2 ^ (P a).m → t a ≤ 2 ^ (P a).m →
        ((unif _).pr fun w => ¬(((O a).given w).Correct 0 ∧
          ∀ β, (P a).Meets G κ (loss * (β + l a + (P a).coordinates κ)) → V.Hides ((O a).given w) (2 ^ β) (1 / 2 ^ β)))
          ≤ 1 / 2 ^ 2 ^ (P a).m
  plain {T : ℕ → ℕ} {P : ℕ → Parameters} : Affordable κ T P →
    ∃ O : ∀ n, SetupObfuscator n n, SetupRunsIn T O ∧ ObfuscatorRunsIn T (fun n => (O n).plain) ∧
      ∀ n > 0, (P n).Valid c₀ → ∀ β, (P n).Meets G κ (loss * (β + n + (P n).coordinates κ)) →
        ((unif _).pr fun w => ¬((O n).given w).Correct 0) ≤ 1 / 2 ^ β ∧ V.Hides (O n).plain (2 ^ β) (1 / 2 ^ β)

end LpnObfuscation
