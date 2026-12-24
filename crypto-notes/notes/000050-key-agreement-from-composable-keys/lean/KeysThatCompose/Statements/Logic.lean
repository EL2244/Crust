import KeysThatCompose.Definitions.Logic

/-! # Running a proof as a protocol -/

namespace KeysThatCompose.Logic
open Complexity Cryptography

/-- **The rules are sound,** for every action and every public block. -/
def RulesAreSound : Prop :=
  ∀ (G X : Type) [Group G] [Finite G] [MulAction G X] (H : ℕ → Subgroup G) (x : X) (A B : Formula G) lines,
    Derives H A lines B → A.Holds (IsTrue H x) → B.Holds (IsTrue H x)

/-- **A proof can be run as a protocol, one line per round** (Theorem 7.3). Let a derivation, written down in polynomial
time, lead from a formula to a literal. There is a key agreement with two messages for each round of the derivation and
three more, as long as the formula looks true and an efficient test shows the literal to be false. The public block is
drawn from `ν`. -/
def RunningAProof : Prop :=
  ∀ (G : ℕ → Type) [∀ n, Group (G n)] [∀ n, Finite (G n)] [∀ n, Coded (G n)] (H : ∀ n, ℕ → Subgroup (G n))
    (C : ∀ n, Cipher (G n)) (ν : ∀ n, Law (C n).Block),
    EfficientGroups G → DrawableMasks H → Cipher.IsEfficient C → Drawable ν →
  ∀ (start : ∀ n, Formula (G n)) (lines : ∀ n, List (ℕ × Formula (G n))) (goal : ∀ n, Literal (G n)),
    PolyTime start → PolyTime lines → (∀ n, Derives (H n) (start n) (lines n) (.lit (goal n))) →
  ∀ test : ∀ n, (C n).Block × (C n).Block → Bool, Efficient test →
    KeyAgreementIn (fun n => 2 * rounds (lines n) + 3) (AsLongAs fun n S =>
      (start n).Holds (LooksTrue (H n) (ν n) S (1 / S)) ∧
        NearlyAll (ν n) (1 / S) fun x => Refutes (H n) (fun y => test n (x, y)) x (goal n))

end KeysThatCompose.Logic
