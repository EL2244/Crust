import AnyHardCode.Definitions

/-! # Protocol strings, actions of the masks, and three published theorems

Only the results with advice, which are those of Section 11, need this file. -/

noncomputable section
namespace AnyHardCode
open Complexity Cryptography Equiv Filter
open scoped RightActions

/-- The quasi-polynomial bound `2 ^ (log n) ^ C`. -/
def quasiPoly (C n : ℕ) : ℕ := 2 ^ Nat.log 2 n ^ C

/-! ## Auxiliary-input key agreement

In the paper a *protocol string* `z` describes two circuits. Here it is the common input of two machines `P` that take polynomial
time, which is the same up to a polynomial in the length of `z`. -/

/-- The pair `(z, E)` is `S`-secure. The eavesdropper is shown `z` in front of the messages. -/
def SecureAgainst (P : Word → BitAgreement) (S : ℕ) (z : Word) (E : Eve) : Prop :=
  (P z).error ≤ 1 / S ∧ Eve.advantage (fun t => E (z :: t)) (P z) ≤ 1 / S

/-- The eavesdropper who applies the function `D` to the first `m` bits that she is shown and to `r` coins. -/
abbrev Eve.ofFun {m r : ℕ} (D : Str m × Str r → F2) : Eve := fun t => law fun coins => D (firstBits m (encode t), coins)

/-- **Definition 11.1.** For every `c` there are infinitely many `ℓ` at which each eavesdropper of size `ℓ ^ c` has an
`ℓ ^ c`-secure string of `ℓ` bits. -/
def AuxiliaryInputKeyAgreement : Prop := ∃ P : Word → BitAgreement, IsUniform P ∧
  ∀ c : ℕ, ∃ᶠ ℓ : ℕ in atTop, ∀ E : Eve, E.HasSize (ℓ ^ c) → ∃ z : Word, z.length = ℓ ∧ SecureAgainst P (ℓ ^ c) z E

/-! ## Actions

Masks act on objects from the right, and `x <• g` is Mathlib's notation for the paper's `xg`. -/

/-- Circuits read an invertible matrix entry by entry. -/
instance {F : Type} [Field F] [Bits F] {n : ℕ} : Bits (GL (Fin n) F) := .comap Units.val

/-- The group of the masks. -/
def Mon (F : Type) [Field F] (n : ℕ) : Subgroup (GL (Fin n) F) := .closure {h | IsMask h.val}

section
variable {G X : Type} [Group G] [MulAction Gᵐᵒᵖ X]

/-- The subgroup with the generators `γ`. -/
abbrev generated {g : ℕ} (γ : Fin g → G) : Subgroup G := .closure (Set.range γ)

/-- A correct answer to the search problem in `H`: an `h ∈ H` with `xh = y`, or `none` if there is no such `h`. -/
def Answers (H : Subgroup G) (x y : X) : Option G → Prop
  | some h => h ∈ H ∧ x <• h = y
  | none => ∀ h ∈ H, x <• h ≠ y

variable (G X) in
/-- The objects have at most `w` bits. The action has a circuit of size `T`, and so has a *transporter*, which answers the
search problem in any solvable subgroup, given `log |G|` generators. -/
structure EfficientAction [Bits G] [Bits X] (w T : ℕ) : Prop where
  short : len X ≤ w
  act : HasCirc (fun p : X × G => p.1 <• p.2) T
  transporter : ∃ f : (Fin (Nat.log 2 (Nat.card G)) → G) × X × X → Option G, HasCirc f T ∧
    ∀ γ x y, Group.IsSolvable (generated γ) → Answers (generated γ) x y (f (γ, x, y))

end

/-! ## Published theorems

We assume them only where they are named. -/

/-- `P` lies between `A_m ^ r` and `S_m ≀ S_r`, in the product action on `r`-tuples of `k`-subsets of `m` points. -/
def ProductType {Ω : Type} (P : Subgroup (Perm Ω)) : Prop :=
  ∃ (m k r : ℕ) (e : Ω ≃ (Fin r → Set.powersetCard (Fin m) k)),
    (∀ g ∈ P, ∃ (σ : Perm (Fin r)) (τ : Fin r → Perm (Fin m)), ∀ x i, e (g x) (σ i) = τ i • e x i) ∧
    ∀ τ : Fin r → Perm (Fin m), (∀ i, τ i ∈ alternatingGroup (Fin m)) → ∃ g ∈ P, ∀ x i, e (g x) i = τ i • e x i

/-- **The orders of primitive groups** (Maróti 2002, Theorem 1.1). Of the four Mathieu groups we keep only the degrees and
orders. -/
def Maroti : Prop := ∀ (Ω : Type) [Finite Ω] (P : Subgroup (Perm Ω)), 2 ≤ Nat.card Ω → MulAction.IsPreprimitive P Ω →
  ProductType P ∨ (Nat.card Ω, Nat.card P) ∈ [(11, 7920), (12, 95040), (23, 10200960), (24, 244823040)] ∨
    Nat.card P < Nat.card Ω ^ (1 + Nat.log 2 (Nat.card Ω))

open Classical in
/-- **String isomorphism in quasi-polynomial time** (Babai 2016), for circuits. Given `g` permutations of `N` points and two
strings of `N` bits, they decide whether the group that the permutations generate takes one string to the other. -/
def BabaiForStrings : Prop := ∃ c : ℕ, ∀ N g : ℕ,
  HasCirc (fun ((γ, s, t) : (Fin g → Perm (Fin N)) × Str N × Str N) => decide (∃ h ∈ generated γ, t ∘ h = s))
    (quasiPoly c (N + g + 4))

open LinearCode in
/-- **Stabilizers of subspaces in solvable groups of masks,** for circuits over a fixed field. The input is `g` generators and a
matrix whose rows span the subspace, and the output is a list of generators of the stabilizer. This is a case of Luks (1992),
since only primes up to `d + |F|` divide the number of masks, and of Luks and Miyazaki (2011, Theorem 1.4), since the masks
permute `d (|F| - 1)` vectors. -/
def Luks : Prop := ∀ (F : Type) [Field F] [Finite F] [Bits F] [Faithful F], ∃ c : ℕ, ∀ d g : ℕ,
  ∃ f : (Fin g → GL (Fin d) F) × Mat F d → Fin ((d + g + 2) ^ c) → GL (Fin d) F,
    HasCirc f ((d + g + 2) ^ c) ∧ ∀ γ y, let H := generated γ
      H ≤ Mon F d → Group.IsSolvable H →
        ∀ h : GL (Fin d) F, h ∈ generated (f (γ, y)) ↔ h ∈ H ∧ ofGenerator (y * h.val) = ofGenerator y

end AnyHardCode
