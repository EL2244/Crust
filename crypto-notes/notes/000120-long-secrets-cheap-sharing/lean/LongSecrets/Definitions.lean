import Mathlib
import Shared.Probability.Definitions
/-!
# Definitions

These are the definitions of Section 5, with the margins of Section 2.2 and the inputs of Theorem 7.1.

The parties are the elements of `Fin n`. From the shared library, `unif Ω` is the uniform distribution on a finite set,
`μ.pr E` is the probability of an event, and `law X` is the distribution of `X r` for a uniform `r`.
-/
noncomputable section
namespace LongSecrets
open Finset Filter Topology

/-! ## Access structures -/

/-- **Definition 5.1.** A family of nonempty sets of parties that is closed under taking supersets. -/
@[ext] structure AccessStructure (n : ℕ) where
  authorized : Finset (Finset (Fin n))
  empty_notMem : ∅ ∉ authorized
  isUpperSet : IsUpperSet (authorized : Set (Finset (Fin n)))

variable {n : ℕ}

instance : Membership (Finset (Fin n)) (AccessStructure n) := ⟨fun Γ A => A ∈ Γ.authorized⟩
instance : Finite (AccessStructure n) := .of_injective _ fun _ _ => AccessStructure.ext
instance : Nonempty (AccessStructure n) := ⟨⟨∅, by simp, by simp [isUpperSet_empty]⟩⟩

/-- The fraction of the access structures on `n` parties that have the property tends to `1`. -/
def AlmostAll (P : ∀ n, AccessStructure n → Prop) : Prop :=
  Tendsto (fun n => (unif (AccessStructure n)).pr (P n)) atTop (𝓝 1)

/-- The function `f_Γ`, which is true on the characteristic vectors of the authorized sets. -/
def AccessStructure.predicate (Γ : AccessStructure n) (y : Fin n → Bool) : Bool :=
  univ.filter (y ·) ∈ Γ.authorized

/-- In an `(a:b)`-multislice, only the sets of size `a` to `b` are in doubt. -/
structure AccessStructure.IsMultislice (Γ : AccessStructure n) (a b : ℕ) : Prop where
  range : 1 ≤ a ∧ a ≤ b ∧ b ≤ n
  small : ∀ A : Finset (Fin n), #A < a → A ∉ Γ
  large : ∀ A : Finset (Fin n), b < #A → A ∈ Γ

/-! ## Secret-sharing schemes -/

/-- The length in bits of an element of a finite set. -/
def bits (H : Type) : ℝ := Real.logb 2 (Nat.card H)

/-- **Definition 5.2.** A scheme for a finite set `S` of at least two secrets. To share `s`, the dealer chooses `r : Coins`
uniformly and gives `share s r i` to party `i`. -/
structure Scheme (n : ℕ) (S : Type) where
  two_secrets : 2 ≤ Nat.card S
  Coins : Type
  Share : Fin n → Type
  [finiteCoins : Finite Coins]
  [nonemptyCoins : Nonempty Coins]
  [finiteShare : ∀ i, Finite (Share i)]
  share : S → Coins → ∀ i, Share i

namespace Scheme
attribute [instance] finiteCoins nonemptyCoins finiteShare
variable {S : Type} (σ : Scheme n S)

/-- The shares of the parties in `A`. -/
def view (A : Finset (Fin n)) (s : S) (r : σ.Coins) : ∀ i : A, σ.Share i := fun i => σ.share s r i

/-- The set `A` always recovers the secret from its shares. -/
def Reconstructs (A : Finset (Fin n)) : Prop := ∃ recover : _ → S, ∀ s r, recover (σ.view A s r) = s

/-- The distribution of the shares of `B` does not depend on the secret. -/
def PrivateFor (B : Finset (Fin n)) : Prop := ∀ s s', law (σ.view B s) = law (σ.view B s')

/-- The authorized sets recover the secret, and the other sets learn nothing. -/
def Realizes (Γ : AccessStructure n) : Prop := (∀ A ∈ Γ, σ.Reconstructs A) ∧ ∀ B ∉ Γ, σ.PrivateFor B

/-- The information ratio is the length of the longest share divided by the length of the secret. -/
def ratio : ℝ := ⨆ i, bits (σ.Share i) / bits S

/-- The coins and the shares form vector spaces over `F`, and the shares are linear in the secret and the coins. -/
def IsMultilinear {F : Type} [Field F] {L : ℕ} (σ : Scheme n (Fin L → F)) : Prop :=
  ∃ (_ : AddCommGroup σ.Coins) (_ : Module F σ.Coins) (_ : ∀ i, AddCommGroup (σ.Share i)) (_ : ∀ i, Module F (σ.Share i)),
    ∀ i, IsLinearMap F fun (sr : (Fin L → F) × σ.Coins) => σ.share sr.1 sr.2 i

end Scheme

/-- `Γ` is realized by a multilinear scheme over `F` with secret length `L` and information ratio at most `c`. -/
def HasScheme (F : Type) [Field F] (Γ : AccessStructure n) (L : ℕ) (c : ℝ) : Prop :=
  ∃ σ : Scheme n (Fin L → F), σ.IsMultilinear ∧ σ.Realizes Γ ∧ σ.ratio ≤ c

/-- **Section 2.2.** `σ` is a scheme among the parties in `P` for the sets of size `j`, with *margin* `v`. -/
structure Scheme.HasMargin {S : Type} (σ : Scheme n S) (Γ : AccessStructure n) (P : Finset (Fin n)) (j v : ℕ) : Prop where
  others_get_nothing : ∀ i ∉ P, Subsingleton (σ.Share i)
  reconstructs : ∀ A ⊆ P, A ∈ Γ → #A = j → σ.Reconstructs A
  privateFor : ∀ B ⊆ P, B ∉ Γ → #B ≤ j + v → σ.PrivateFor B

/-- Some multilinear scheme over `F`, with secret length `L` and information ratio at most `c`, has that margin. -/
def HasMarginScheme (F : Type) [Field F] (Γ : AccessStructure n) (P : Finset (Fin n)) (j v L : ℕ) (c : ℝ) : Prop :=
  ∃ σ : Scheme n (Fin L → F), σ.IsMultilinear ∧ σ.HasMargin Γ P j v ∧ σ.ratio ≤ c

/-! ## Conditional disclosure of secrets -/

variable {ι : Type} {X : ι → Type}

/-- **Definition 5.3.** A CDS protocol for a finite set `S` of at least two secrets. All servers hold the secret `s` and the same
uniform `r : Coins`. Server `i` also holds an input `a : X i`, and sends `encode i a s r` to the referee. -/
structure Protocol (X : ι → Type) (S : Type) where
  two_secrets : 2 ≤ Nat.card S
  Coins : Type
  Message : ι → Type
  [finiteCoins : Finite Coins]
  [nonemptyCoins : Nonempty Coins]
  [finiteMessage : ∀ i, Finite (Message i)]
  encode : ∀ i, X i → S → Coins → Message i

namespace Protocol
attribute [instance] finiteCoins nonemptyCoins finiteMessage
variable {S : Type} (π : Protocol X S)

/-- The messages that the referee receives on the inputs `x`. -/
def view (x : ∀ i, X i) (s : S) (r : π.Coins) : ∀ i, π.Message i := fun i => π.encode i (x i) s r

/-- The referee, who knows `x`, recovers the secret if `f x` is true and learns nothing if it is false. -/
def IsFor (f : (∀ i, X i) → Bool) : Prop :=
  (∀ x, f x = true → ∃ recover : _ → S, ∀ s r, recover (π.view x s r) = s) ∧
    ∀ x, f x = false → ∀ s s', law (π.view x s) = law (π.view x s')

/-- The information ratio is the length of the longest message divided by the length of the secret. -/
def ratio [Finite ι] : ℝ := ⨆ i, bits (π.Message i) / bits S

/-- The coins and the messages form vector spaces over `F`, and every message is linear in the secret and the coins. -/
def IsMultilinear {F : Type} [Field F] {L : ℕ} (π : Protocol X (Fin L → F)) : Prop :=
  ∃ (_ : AddCommGroup π.Coins) (_ : Module F π.Coins) (_ : ∀ i, AddCommGroup (π.Message i)) (_ : ∀ i, Module F (π.Message i)),
    ∀ i a, IsLinearMap F fun (sr : (Fin L → F) × π.Coins) => π.encode i a sr.1 sr.2

end Protocol

/-- `f` has a multilinear CDS protocol over `F` with secret length `L` and information ratio at most `c`. -/
def HasProtocol [Finite ι] (F : Type) [Field F] (f : (∀ i, X i) → Bool) (L : ℕ) (c : ℝ) : Prop :=
  ∃ π : Protocol X (Fin L → F), π.IsMultilinear ∧ π.IsFor f ∧ π.ratio ≤ c

/-- The inputs in Theorem 7.1. The first server, called `none`, holds an element of `X₁`. Server `some i` holds `len i` bits. -/
def Input (X₁ : Type) {k : ℕ} (len : Fin k → ℕ) : Option (Fin k) → Type
  | none => X₁
  | some i => Fin (len i) → Bool

/-- Over every finite field, there is a protocol with secret length `L` and ratio at most `c` for every function in which the
servers other than the first hold `n` bits in all. -/
def AllHaveProtocols (n L : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (X₁ : Type) [Finite X₁] (k : ℕ) (len : Fin k → ℕ), ∑ i, len i = n →
    ∀ f : (∀ i, Input X₁ len i) → Bool, HasProtocol F f L c

end LongSecrets
