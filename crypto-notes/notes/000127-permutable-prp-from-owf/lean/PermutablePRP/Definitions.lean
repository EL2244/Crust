import Shared.Complexity.Bits.Binary
import Shared.Cryptography.Definitions.ProgramObfuscation
import Shared.Cryptography.Definitions.Pseudorandomness

/-!
# Permutable PRPs and full-domain trapdoor permutations

Definitions 6.1 and 9.1 of the paper, and Construction 9.2. One-way functions, strong PRPs and obfuscation are those of the
shared library, and so are the conventions. The algorithms of a scheme are Turing machines, and attackers are circuits. A notion
of security says, at one length, that circuits of size `S` have advantage at most `ε`, and a level such as `Polynomially` makes
this asymptotic. The security parameter λ is written `lam`, and `Γ.support` is the set of points that `Γ` moves.
-/

noncomputable section
namespace PermutablePRP
open Complexity Cryptography Equiv Finset

/-! ## Permutable PRPs -/

/-- Which end of a cipher is rearranged. -/
inductive Side
  | inputs
  | outputs

/-- The permutation `π ∘ Γ^c` or `Γ^c ∘ π`. -/
def permuted {X : Type} (side : Side) (Γ : Perm X) (c : Bool) (π : Perm X) : Perm X :=
  match c, side with
  | false, _ => π
  | true, .inputs => π * Γ
  | true, .outputs => Γ * π

/-- The algorithms of a permutable PRP with keys of `lam` bits, on the numbers below `N`. -/
structure Cipher (lam N : ℕ) where
  /-- The permutation Π(k, ·), with its inverse. -/
  perm : Str lam → Perm (Fin N)
  /-- The length of a permuted key, given the number of points that Γ moves. -/
  keyLength : ℕ → ℕ
  /-- Permute(k, Γ, c). -/
  permute : Side → Str lam → (Γ : Perm (Fin N)) → Bool → Str (keyLength #Γ.support)
  /-- Eval, which is given nothing but a permuted key and a point. -/
  eval : List F2 → Fin N → Fin N
  /-- Eval⁻¹. -/
  evalInv : List F2 → Fin N → Fin N

namespace Cipher
variable {lam N : ℕ} (P : Cipher lam N)

/-- Every permuted key computes the rearranged permutation, in both directions. -/
def Correct : Prop := ∀ side k Γ c,
  let key := List.ofFn (P.permute side k Γ c)
  let π' := permuted side Γ c (P.perm k)
  P.eval key = π' ∧ P.evalInv key = π'.symm

/-- The distribution of the permuted key, for a uniform key `k`. -/
def permutedKey (side : Side) (Γ : Perm (Fin N)) (c : Bool) : Law (Str (P.keyLength #Γ.support)) :=
  law fun k => P.permute side k Γ c

/-- The holder of a permuted key cannot tell whether `Γ` was applied. -/
def Hides (side : Side) (Γ : Perm (Fin N)) (S : ℕ) (ε : ℝ) : Prop :=
  P.permutedKey side Γ false ≈[S, ε] P.permutedKey side Γ true

/-- The cipher can hide any swap of two outputs. -/
def HidesSwaps (S : ℕ) (ε : ℝ) : Prop := ∀ y y', P.Hides .outputs (swap y y') S ε

end Cipher

/-- A permutation that is written as the list of the points that it moves, each with its image, in binary. -/
structure Listing (N : ℕ) where
  perm : Perm (Fin N)

/-- That list, as a set of pairs. -/
def Listing.pairs {N : ℕ} (Γ : Listing N) : Finset (Binary (Fin N) × Binary (Fin N)) :=
  Γ.perm.support.image fun x => (⟨x⟩, ⟨Γ.perm x⟩)

/-- The code of a listing is that set. The proof shows that the set determines the permutation. -/
instance {N : ℕ} : Coded (Listing N) := .comap Listing.pairs fun ⟨Γ⟩ ⟨Δ⟩ h => by
  refine congrArg _ (Equiv.ext fun x => ?_)
  have mem (Γ : Perm (Fin N)) (y) : (⟨x⟩, ⟨y⟩) ∈ Listing.pairs ⟨Γ⟩ ↔ Γ x ≠ x ∧ Γ x = y := by
    simp [Listing.pairs]
  have := mem Γ (Γ x); have := mem Δ (Γ x); have := mem Γ (Δ x); have := mem Δ (Δ x)
  grind

/-- One machine computes `f lam N k x` in polynomial time. It receives `lam` in unary, but `N` and `x` in binary. -/
def EfficientOnPoints {K : ℕ → Type} [∀ lam, Coded (K lam)] (f : ∀ lam N, K lam → Fin N → Fin N) : Prop :=
  PolyTime fun (⟨lam, N, k, x⟩ : Σ (lam : ℕ) (N : Binary ℕ), K lam × Binary (Fin N.val)) =>
    (⟨f lam N.val k x.val⟩ : Binary ℕ)

/-- Each of the five algorithms is one machine, for all `lam` and `N`, that runs in polynomial time. -/
structure Cipher.IsEfficient (P : ∀ lam N, Cipher lam N) : Prop where
  perm : EfficientOnPoints fun lam N k => (P lam N).perm k
  permInv : EfficientOnPoints fun lam N k => ((P lam N).perm k).symm
  permute (side : Side) : PolyTime fun (⟨lam, N, k, Γ, c⟩ : Σ (lam : ℕ) (N : Binary ℕ), Str lam × Listing N.val × Bool) =>
    List.ofFn ((P lam N.val).permute side k Γ.perm c)
  eval : EfficientOnPoints fun lam N => (P lam N).eval
  evalInv : EfficientOnPoints fun lam N => (P lam N).evalInv

/-- **A strong PRP exists, for every domain size, that is input-permutable and output-permutable.** An attacker of size `S`
may choose any `N` of up to `S` digits and any `Γ` that moves up to `S` points. -/
def PermutablePRPExists (L : Level) : Prop :=
  ∃ P : ∀ lam N, Cipher lam N, Cipher.IsEfficient P ∧ (∀ lam N, (P lam N).Correct) ∧
    L fun lam S ε => ∀ N ≤ 2 ^ S,
      StrongPRP (P lam N).perm S ε ∧ ∀ side Γ, #Γ.support ≤ S → (P lam N).Hides side Γ S ε

/-! ## Trapdoor permutations -/

/-- The algorithms of a trapdoor permutation of all strings of `n` bits. -/
structure TrapdoorPermutation (n : ℕ) (PK SK : Type) where
  gen : Law (PK × SK)
  apply : PK → Str n → Str n
  invert : SK → Str n → Str n

namespace TrapdoorPermutation
variable {n : ℕ} {PK SK : Type} (T : TrapdoorPermutation n PK SK)

/-- Every public key that can be generated gives a permutation, and its secret key gives the inverse. -/
def Correct : Prop := ∀ k ∈ T.gen.support, ∀ x y, T.apply k.1 x = y ↔ T.invert k.2 y = x

/-- The oracle that inverts every point other than the challenge. -/
def oracle (sk : SK) (challenge y : Str n) : Option (Str n) := if y = challenge then none else some (T.invert sk y)

/-- Given the public key and that oracle, no circuit of size `S` inverts a uniform challenge with probability above `ε`. -/
def AdaptivelyOneWay [Bits PK] (S : ℕ) (ε : ℝ) : Prop :=
  ∀ A : (Str n → Option (Str n)) → PK × Str n → Str n, HasOracleCirc A S →
    (T.gen.ex fun k => (unif (Str n)).pr fun y => A (T.oracle k.2 y) (k.1, y) = T.invert k.2 y) ≤ ε

end TrapdoorPermutation

/-- Keys are generated in probabilistic polynomial time, and both directions are computed in polynomial time. -/
structure TrapdoorPermutation.IsEfficient {p s : ℕ → ℕ} (T : ∀ n, TrapdoorPermutation n (Str (p n)) (Str (s n))) :
    Prop where
  gen : Samplable fun n => (T n).gen
  apply : Efficient fun n => Function.uncurry (T n).apply
  invert : Efficient fun n => Function.uncurry (T n).invert

/-- **An adaptively one-way full-domain trapdoor permutation exists.** -/
def TrapdoorPermutationExists (L : Level) : Prop :=
  ∃ (p s : ℕ → ℕ) (T : ∀ n, TrapdoorPermutation n (Str (p n)) (Str (s n))),
    TrapdoorPermutation.IsEfficient T ∧ (∀ n, (T n).Correct) ∧ L fun n => (T n).AdaptivelyOneWay

/-! ## The obfuscated cipher -/

/-- A cipher on the numbers below `2 ^ n`, as a permutation of their binary digits. -/
def Cipher.onStrings {n : ℕ} (P : Cipher n (2 ^ n)) (k : Str n) : Perm (Str n) := (binEquiv n).permCongr (P.perm k)

/-- **Construction 9.2.** The public key is an obfuscation of `circuit k`, which computes the permutation `π k`. -/
def obfuscatedCipher {n : ℕ} {PK : Type} (O : ProgramObfuscator (Str n) (Str n) PK) (π : Str n → Perm (Str n))
    (circuit : Str n → Netlist (Idx (Str n)) (Idx (Str n))) : TrapdoorPermutation n PK (Str n) where
  gen := (unif (Str n)).bind fun k => (O.obf (circuit k)).map fun program => (program, k)
  apply := O.eval
  invert k y := (π k).symm y

end PermutablePRP
