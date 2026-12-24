import Mathlib
import Shared.Probability.Definitions
import Shared.Algebra.MvPolynomial.Defs

/-!
# Definitions

Access structures, secret sharing, conditional disclosure, and the degree of a dealer.

From the shared library: `unif Ω` is the uniform distribution on `Ω`, `law X` is the distribution of `X r` for a
uniform `r`, and `statDist` is statistical distance. `HasDegreeLE f d` says that the function `f` is given by a
polynomial of total degree at most `d`.
-/

noncomputable section

namespace LowDegreeSharing

open Filter Topology

/-! ## Access structures -/

/-- An access structure on `n` parties: a family of nonempty coalitions that is closed under taking supersets. -/
@[ext] structure AccessStructure (n : ℕ) where
  Authorizes : Finset (Fin n) → Prop
  not_empty : ¬Authorizes ∅
  mono : Monotone Authorizes

instance (n : ℕ) : Finite (AccessStructure n) := .of_injective AccessStructure.Authorizes fun _ _ => AccessStructure.ext

instance (n : ℕ) : Nonempty (AccessStructure n) := ⟨fun _ => False, id, monotone_const⟩

/-- The fraction of the access structures on `n` parties that have a property. -/
def fraction (n : ℕ) (property : AccessStructure n → Prop) : ℝ := (unif (AccessStructure n)).pr property

/-- Almost all access structures have the property: the fraction that have it tends to 1. -/
def AlmostAll (property : ∀ n, AccessStructure n → Prop) : Prop :=
  Tendsto (fun n => fraction n (property n)) atTop (𝓝 1)

/-! ## Correctness and privacy

An observer sees `view s r`, where `s` is the secret and `r` is uniform. -/

section
variable {S G V : Type} [Finite G] [Nonempty G]

/-- Some function, of any complexity, recovers the secret from the view except with probability `δ`. -/
def Reveals (view : S → G → V) (δ : ℝ) : Prop :=
  ∃ recover : V → S, ∀ s, 1 - δ ≤ (unif G).pr fun r => recover (view s r) = s

/-- The views for any two secrets are within statistical distance `ε`. -/
def Hides (view : S → G → V) (ε : ℝ) : Prop := ∀ s s', statDist (law (view s)) (law (view s')) ≤ ε

end

/-- The standing assumption on the correctness error `δ` and the privacy error `ε`. -/
def SmallErrors (δ ε : ℝ) : Prop := 0 ≤ δ ∧ 0 ≤ ε ∧ 2 * δ + ε < 1

/-- `γ`: the gap between the advantages of authorized and unauthorized coalitions. -/
def gap (δ ε : ℝ) : ℝ := 1 - 2 * δ - ε

/-- `κ`: the number of bits by which the seed is longer than the shares. It is 6 for a perfect scheme. -/
def extraBits (δ ε : ℝ) : ℕ := ⌈6 + 2 * Real.logb 2 (1 / gap δ ε)⌉₊

/-! ## The degree of a map between abelian groups -/

section
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

/-- **Definition 4.2.** `g` has functional degree at most `d`: any `d + 1` derivatives make it vanish. The derivative in
the direction `a` is Mathlib's forward difference, `fwdDiff a g r = g (r + a) - g r`. -/
def DegreeLE (g : G → H) (d : ℕ) : Prop :=
  ∀ directions : List G, directions.length = d + 1 → directions.foldr fwdDiff g = 0

/-- **Section 6.** A map of a group element `r` and `ℓ` coins `z` has total degree at most `d`: it is a polynomial in
the coins, read as the integers 0 and 1, in which the monomial `I` has a coefficient of degree `d - |I|` in `r`. -/
def TotalDegreeLE {ℓ : ℕ} (g : G × (Fin ℓ → Bool) → H) (d : ℕ) : Prop :=
  ∃ c : Finset (Fin ℓ) → G → H, (∀ I, I.card ≤ d → DegreeLE (c I) (d - I.card)) ∧
    ∀ r z, g (r, z) = ∑ I : Finset (Fin ℓ) with I.card ≤ d, (∏ j ∈ I, (z j).toNat) • c I r

end

/-! ## Secret sharing -/

/-- **Definition 4.1.** A secret-sharing scheme for `n` parties. To share `s`, the dealer draws a uniform `r` and gives
`deal s r i` to party `i`. There are at least two secrets, and there is no limit on the amount of randomness. -/
structure Scheme (n : ℕ) where
  Secret : Type
  Randomness : Type
  Share : Fin n → Type
  deal : Secret → Randomness → ∀ i, Share i
  [twoSecrets : Nontrivial Secret]
  [finiteSecret : Finite Secret]
  [finiteRandomness : Finite Randomness]
  [nonemptyRandomness : Nonempty Randomness]
  [finiteShare : ∀ i, Finite (Share i)]

namespace Scheme

attribute [instance] twoSecrets finiteSecret finiteRandomness nonemptyRandomness finiteShare

variable {n : ℕ} (P : Scheme n)

/-- The total share size, in bits. -/
def size : ℝ := ∑ i, Real.logb 2 (Nat.card (P.Share i))

/-- The shares of the coalition `A`. -/
def view (A : Finset (Fin n)) (s : P.Secret) (r : P.Randomness) : ∀ i : A, P.Share i := A.restrict (P.deal s r)

/-- The scheme realizes `Γ` with correctness error `δ` and privacy error `ε`. It is perfect if both are 0. -/
structure Realizes (Γ : AccessStructure n) (δ ε : ℝ) : Prop where
  reveals : ∀ A, Γ.Authorizes A → Reveals (P.view A) δ
  hides : ∀ A, ¬Γ.Authorizes A → Hides (P.view A) ε

/-- **Definition 4.3.** The dealer has degree `d`: the randomness and the shares lie in abelian groups, and for each
secret, the map from the one to the other has degree at most `d`. -/
def HasDegree (d : ℕ) : Prop :=
  ∃ (_ : AddCommGroup P.Randomness) (_ : ∀ i, AddCommGroup (P.Share i)), ∀ s, DegreeLE (P.deal s) d

/-- **Section 6.** The dealer's randomness is an element of an abelian group together with some coins, and for each
secret, the shares have total degree at most `d` in these. -/
def HasDegreeWithCoins (d : ℕ) : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G) (ℓ : ℕ) (randomness : G × (Fin ℓ → Bool) ≃ P.Randomness)
    (_ : ∀ i, AddCommGroup (P.Share i)), ∀ s, TotalDegreeLE (fun x => P.deal s (randomness x)) d

/-- A way to write the randomness and each share as a list of elements of `F`. -/
structure Coordinates (F : Type) where
  numVars : ℕ
  length : Fin n → ℕ
  randomness : (Fin numVars → F) ≃ P.Randomness
  share : ∀ i, P.Share i ≃ (Fin (length i) → F)

/-- The shares are polynomials of degree at most `d` in uniformly random elements of `F`. Each secret may have its own
polynomials. -/
def IsPolynomial (F : Type) [CommRing F] (d : ℕ) : Prop :=
  ∃ c : P.Coordinates F, ∀ s i j, HasDegreeLE (fun r => c.share i (P.deal s (c.randomness r) i) j) d

/-- The narrower notion that is usual for constructions: the secret is one element of `F`, and the shares are polynomials
of degree at most `d` in the secret `x none` and the random elements `x (some k)` together. -/
def IsJointlyPolynomial (F : Type) [CommRing F] (d : ℕ) : Prop :=
  ∃ (secret : F ≃ P.Secret) (c : P.Coordinates F), ∀ i j,
    HasDegreeLE (fun x => c.share i (P.deal (secret (x none)) (c.randomness fun k => x (some k)) i) j) d

end Scheme

/-! ## Conditional disclosure of secrets -/

/-- **Definition 5.1.** A protocol for conditional disclosure by `k` servers, where server `i` has an input in `X i`. The
servers know the secret `s` and the same uniform `r`, and server `i` with input `x` sends `send i x s r` to a referee. -/
structure Disclosure {k : ℕ} (X : Fin k → Type) where
  Secret : Type
  Randomness : Type
  Message : Fin k → Type
  send : ∀ i, X i → Secret → Randomness → Message i
  [twoSecrets : Nontrivial Secret]
  [finiteSecret : Finite Secret]
  [finiteRandomness : Finite Randomness]
  [nonemptyRandomness : Nonempty Randomness]
  [finiteMessage : ∀ i, Finite (Message i)]

namespace Disclosure

attribute [instance] twoSecrets finiteSecret finiteRandomness nonemptyRandomness finiteMessage

variable {k : ℕ} {X : Fin k → Type} (P : Disclosure X)

/-- The total message size, in bits. -/
def size : ℝ := ∑ i, Real.logb 2 (Nat.card (P.Message i))

/-- The messages that the referee receives when the inputs are `x`. -/
def view (x : ∀ i, X i) (s : P.Secret) (r : P.Randomness) : ∀ i, P.Message i := fun i => P.send i (x i) s r

/-- The referee, who knows the inputs, learns the secret exactly when they satisfy `f`, with correctness error `δ` and
privacy error `ε`. -/
structure Realizes (f : (∀ i, X i) → Bool) (δ ε : ℝ) : Prop where
  reveals : ∀ x, f x = true → Reveals (P.view x) δ
  hides : ∀ x, f x = false → Hides (P.view x) ε

/-- The given servers have degree `d`. Nothing is asked of the others. -/
def ServersHaveDegree (servers : Set (Fin k)) (d : ℕ) : Prop :=
  ∃ _ : AddCommGroup P.Randomness, ∀ i ∈ servers, ∃ _ : AddCommGroup (P.Message i), ∀ x s, DegreeLE (P.send i x s) d

end Disclosure

/-- `f` is the function `INDEX_N`: server 0 holds a database of `N` bits, the inputs of the other `k` servers together
make up an index, and the value is the indexed bit. -/
def IsIndexFunction {k : ℕ} {X : Fin (k + 1) → Type} (f : (∀ i, X i) → Bool) (N : ℕ) : Prop :=
  ∃ (database : X 0 ≃ (Fin N → Bool)) (index : (∀ i : Fin k, X i.succ) ≃ Fin N),
    ∀ x, f x = database (x 0) (index fun i => x i.succ)

end LowDegreeSharing
