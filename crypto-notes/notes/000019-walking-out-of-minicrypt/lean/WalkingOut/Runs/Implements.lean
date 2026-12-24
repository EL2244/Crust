import WalkingOut.Definitions.Oracle
import Shared.Complexity.Circuit.Boolean
import Shared.Cryptography.ExtraGates.Rules
import Shared.Probability.Basic

/-!
# An implementation inherits error and security

Laying out a transcript differently costs Eve no gates.
-/

namespace WalkingOut
open Complexity Cryptography
variable {V W A B M : Type} [Bits V] [Bits W] {Q : Law (Outcome W)} {P : Law (Outcome V)} {O : GateSet} {S S' : ℕ}
  {δ δ' ε ε' : ℝ}

@[simp] theorem secureWith_noGates : SecureWith noGates P S ε ↔ Secure P S ε :=
  forall_congr' fun _ => imp_congr_left hasCircWith_noGates

theorem SecureWith.mono (h : SecureWith O P S ε) (smaller : S' ≤ S) (weaker : ε ≤ ε') : SecureWith O P S' ε' :=
  fun E size => (h E (size.mono smaller)).trans (by linarith)

theorem Secure.mono (h : Secure P S ε) (smaller : S' ≤ S) (weaker : ε ≤ ε') : Secure P S' ε' :=
  secureWith_noGates.1 ((secureWith_noGates.2 h).mono smaller weaker)

/-- The error of a protocol's execution is its error in the library's sense. -/
@[simp] theorem error_execution (P : Protocol A B M F2) : error (execution P) = P.error :=
  P.secretA.ex_congr fun _ => P.secretB.pr_congr fun _ =>
    (by decide : ∀ x y : F2, decide (y = 1) ≠ decide (x = 1) ↔ x ≠ y) _ _

namespace Implements

theorem mono (h : Implements Q P δ) (le : δ ≤ δ') : Implements Q P δ' :=
  h.imp fun _ ⟨wires, places, close⟩ => ⟨wires, places, close.mono le⟩

/-- The errors differ by at most `δ`. -/
theorem abs_error_sub_le (h : Implements Q P δ) : |error Q - error P| ≤ δ :=
  let ⟨_, _, _, close⟩ := h
  close fun o => o.alice ≠ o.bob

theorem error_le (h : Implements Q P δ) : error Q ≤ error P + δ :=
  sub_le_iff_le_add'.1 (abs_le.1 h.abs_error_sub_le).2

/-- Eve gains at most `δ`, since she could have laid out the transcript herself. -/
theorem secureWith (h : Implements Q P δ) (secure : SecureWith O P S ε) : SecureWith O Q S (ε + δ) := by
  obtain ⟨layout, wires, -, close⟩ := h
  intro E size
  calc (Q.pr fun o => E o.view = o.bob)
    _ ≤ (P.pr fun o => E (layout o.view) = o.bob) + δ := close.pr_le _
    _ ≤ 1 / 2 + (ε + δ) := by linarith [secure (fun v => E (layout v)) (size.comp wires.with)]

theorem secure (h : Implements Q P δ) (secure : Secure P S ε) : Secure Q S (ε + δ) :=
  secureWith_noGates.1 (h.secureWith (secureWith_noGates.2 secure))

end Implements
end WalkingOut
