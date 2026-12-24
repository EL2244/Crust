import Shared.Complexity.Definitions.Oracle
import Shared.Cryptography.Definitions.Encryption
import Shared.Cryptography.Definitions.KeyAgreement
import Shared.Cryptography.ExtraGates.Definitions

/-!
# The primitives relative to an oracle (Section 5)

These are the usual definitions, except that the honest machines and the attacking circuits may all ask the oracle `O`.
Plaintexts and keys are single bits. A scheme for longer ones gives such a scheme, so it is ruled out as well.
-/

noncomputable section
namespace PerfectCorrectness
open Complexity Cryptography Filter

/-- An oracle answers a bit string with a bit. -/
abbrev Oracle : Type := List Bool → Bool

namespace Oracle
variable (O : Oracle)

/-! ## Circuits and machines -/

/-- A circuit may have gates that ask the oracle. Such a gate with `k` inputs counts as `k` gates. -/
def gates : Cryptography.GateSet := fun surcharge _ g =>
  surcharge = 0 ∧ ∀ x, g x = if O (List.ofFn fun i => x i = 1) then 1 else 0

section
variable {α : Type} [Coded α] {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)]

/-- One oracle machine writes down `f a x` in polynomial time. -/
protected def Efficient (f : ∀ a, X a → Y a) : Prop := PolyTimeWith O fun p : Σ a, X a => encode (f p.1 p.2)

/-- Given `a`, one oracle machine with fair coins draws from `μ a` in polynomial time. -/
protected def Samplable (μ : ∀ a, Law (Y a)) : Prop :=
  ∃ (coins : α → ℕ) (g : ∀ a, Str (coins a) → Y a), PolyTimeWith O coins ∧ O.Efficient g ∧ ∀ a, μ a = law (g a)

end

/-- `f n x` is the distribution of the output of one oracle machine that runs in probabilistic polynomial time. -/
protected def PPT {X Y : ℕ → Type} [∀ n, Coded (X n)] [∀ n, Coded (Y n)] (f : ∀ n, X n → Law (Y n)) : Prop :=
  O.Samplable fun p : Σ n, X n => f p.1 p.2

/-! ## Primitives -/

/-- Some public-key encryption scheme has error at most `δ n` and is secure at the level `L`. -/
def HasEncryption (δ : ℕ → ℝ) (L : Level) : Prop :=
  ∃ (p s c : ℕ → ℕ) (E : ∀ n, Encryption (Str (p n)) (Str (s n)) F2 (Str (c n))),
    O.Samplable (fun n => (E n).gen) ∧ O.PPT (fun n => Function.uncurry (E n).enc) ∧
    O.Efficient (fun n => Function.uncurry (E n).dec) ∧
    (∀ᶠ n in atTop, (E n).Correct (δ n)) ∧
    L fun n S ε => IndistWith O.gates S ε ((E n).view fun _ => 0) ((E n).view fun _ => 1)

/-- Some non-interactive commitment is perfectly binding and computationally hiding. -/
def HasCommitment : Prop :=
  ∃ (r m : ℕ → ℕ) (commit : ∀ n, F2 → Str (r n) → Str (m n)),
    PolyTimeWith O r ∧ O.Efficient (fun n => Function.uncurry (commit n)) ∧
    (∀ᶠ n in atTop, ∀ k k', commit n 0 k ≠ commit n 1 k') ∧
    Polynomially fun n S ε => IndistWith O.gates S ε (law (commit n 0)) (law (commit n 1))

/-- Some key-agreement protocol, with any polynomial number of messages, never fails and is secure. -/
def HasPerfectKeyAgreement : Prop :=
  ∃ (a b m : ℕ → ℕ) (P : ∀ n, Protocol (Str (a n)) (Str (b n)) (Str (m n)) F2),
    O.Samplable (fun n => (P n).secretA) ∧ O.Samplable (fun n => (P n).secretB) ∧
    PolyTimeWith O (fun n => (P n).messages) ∧
    O.Efficient (fun n => Function.uncurry (P n).sayA) ∧ O.Efficient (fun n => Function.uncurry (P n).sayB) ∧
    O.Efficient (fun n => Function.uncurry (P n).keyA) ∧ O.Efficient (fun n => Function.uncurry (P n).keyB) ∧
    (∀ᶠ n in atTop, (P n).error = 0) ∧
    Polynomially fun n S ε => IndistWith O.gates S ε (P n).session (((P n).session.map Prod.fst).prod (unif F2))

/-- Some one-way function is injective at every large length. -/
def HasInjectiveOneWayFunction : Prop :=
  ∃ (m : ℕ → ℕ) (f : ∀ n, Str n → Str (m n)),
    O.Efficient f ∧ (∀ᶠ n in atTop, Function.Injective (f n)) ∧
    Polynomially fun n S ε =>
      ∀ A : Str (m n) → Str n, HasCircWith O.gates A S → ((unif (Str n)).pr fun x => f n (A (f n x)) = f n x) ≤ ε

end Oracle
end PerfectCorrectness
