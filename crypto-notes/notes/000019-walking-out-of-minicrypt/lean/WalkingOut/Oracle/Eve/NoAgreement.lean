import WalkingOut.Runs.Strings
import Shared.LinearAlgebra.Growth
import Shared.LinearAlgebra.GrowthTactic
import Shared.Probability.Part

/-!
# No key agreement in a constant number of messages (Section 10.2)

For constant `k`, an eavesdropper of size `n^(c k²)` has polynomial size. So part (b) of Theorem 10.3 rules out key
agreement in `k` messages. A protocol that is too small for the theorem is first padded.
-/

noncomputable section
namespace WalkingOut.Oracle
open Complexity Cryptography Filter

/-- Part (b) of Theorem 10.3 at the size `n`: against every protocol with `k` messages, a circuit of size `n^(c k²)`
finds either party's key almost as often as the other party does. -/
def BrokenAt (O : GateSet) (c n : ℕ) : Prop :=
  ∀ P : BitProtocol n, HasSize O P n → ∀ key ∈ [Outcome.alice, Outcome.bob],
    ∃ E, HasCircWith O E (n ^ (c * P.messages ^ 2)) ∧ 1 - P.error - 1 / n ≤ (execution P).pr fun o => E o.view = key o

variable {O : GateSet} {c m n : ℕ} {P : BitProtocol n}

/-- A protocol can be padded to any larger size. The parties ignore their extra coins. -/
theorem exists_padded (size : HasSize O P n) (le : n ≤ m) :
    ∃ P' : BitProtocol m, P'.messages = P.messages ∧ HasSize O P' m ∧ Implements (execution P') (execution P) 0 := by
  have wires : HasCircWith O (fun (coins : Str m) i => coins (Fin.castLE le i)) 0 := IsProj.with (by fun_prop)
  have uniform := Close.of_eq (law_restrict (Ω := F2) (Fin.castLE_injective le)) le_rfl
  simpa only [add_zero] using size.on_strings wires wires uniform uniform le (by simp)

/-- **If all large protocols are broken, there is no key agreement in `k` messages.** At the length `ℓ`, pad the
protocol to a size above `ℓ`. Eve then has Bob's key with probability at least `1 - 2/ℓ`. -/
theorem no_agreement_of_broken (broken : ∀ᶠ n in atTop, BrokenAt O c n) (k : ℕ) : ¬AgreementIn O fun _ => k := by
  rintro ⟨n, P, polynomial, sizes, secure⟩
  obtain ⟨C, efficient⟩ : PolyBounded fun ℓ => (n ℓ + ℓ) ^ (c * k ^ 2) := by fun_prop
  have room : ∀ᶠ ℓ : ℕ in atTop, 1 ≤ ℓ ∧ ℓ ^ C + C ≤ ℓ ^ (C + 1) ∧ 2 * (1 / (ℓ : ℝ) ^ (C + 1)) + 1 / ℓ < 1 / 2 := by
    growth
  obtain ⟨ℓ, ⟨⟨size, few⟩, correct, secure⟩, broken, pos, allowed, negligible⟩ :=
    ((sizes.and (secure (C + 1))).and ((eventually_forall_ge_atTop.2 broken).and room)).exists
  obtain ⟨P', same_messages, size', padded⟩ := exists_padded (m := n ℓ + ℓ) size le_self_add
  obtain ⟨E, small, succeeds⟩ := broken (n ℓ + ℓ) le_add_self P' size' Outcome.bob (by simp)
  have same_error : P'.error ≤ (P ℓ).error := by simpa using padded.error_le
  have fails := padded.secureWith secure E <| small.mono <|
    calc _ ≤ (n ℓ + ℓ) ^ (c * k ^ 2) := by rw [same_messages]; gcongr
      _ ≤ ℓ ^ (C + 1) := (efficient ℓ).trans allowed
  have slack : 1 / ((n ℓ + ℓ : ℕ) : ℝ) ≤ 1 / ℓ := by gcongr; omega
  rw [Nat.cast_pow] at correct fails
  linarith

end WalkingOut.Oracle
