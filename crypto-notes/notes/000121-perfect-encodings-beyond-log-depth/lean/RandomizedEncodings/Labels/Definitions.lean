import RandomizedEncodings.Definitions
import Shared.Complexity.Definitions.Bits

/-!
# Encoding labels by labels

These notions, from Sections 7 and 8 of the paper, are needed only for the three intermediate results in
`Labels.Statements`. There is a type `Y` of states, which the encoder does not know. A predicate is a function
`Y → F2`.
-/

noncomputable section

namespace RandomizedEncodings

open Complexity

/-- `HasDepth S d f`: a circuit of depth at most `d`, with gates of two arguments, computes the quantity `f` from the
quantities in `S`. -/
inductive HasDepth {X : Type} (S : Set (X → F2)) : ℕ → (X → F2) → Prop
  | input {d : ℕ} {f : X → F2} : f ∈ S → HasDepth S d f
  | const {d : ℕ} (c : F2) : HasDepth S d fun _ => c
  | gate {d : ℕ} {f g : X → F2} (op : F2 → F2 → F2) :
      HasDepth S d f → HasDepth S d g → HasDepth S (d + 1) fun x => op (f x) (g x)

/-- Each output bit of `F` has depth at most `d` in the input bits. -/
def InDepth {α β : Type} [Bits α] [Bits β] (F : α → β) (d : ℕ) : Prop :=
  ∀ j, HasDepth (Set.range bit) d fun x => bit j (F x)

variable {Y : Type} {m m' : ℕ}

/-- The label of the predicate `ψ` with the pair `(α, β)` is `α · ψ y + β`. These are the labels of a list of
predicates. A list of `B` labels of the same predicate is a key of length `B`. -/
def labels (ψ : Fin m → Y → F2) (pairs : Fin m → F2 × F2) (y : Y) : Fin m → F2 :=
  fun i => (pairs i).1 * ψ i y + (pairs i).2

/-- **Definition 7.1.** An encoding with public state of labels of the `ψ i` by labels of the `φ j`. It uses exactly one
coin for each label that it adds, and the new labels determine the coins. Privacy follows by counting
(`LabelEncoding.hides`). -/
structure LabelEncoding (ψ : Fin m → Y → F2) (φ : Fin m' → Y → F2) where
  le : m ≤ m'
  encoder : (Fin m → F2 × F2) × (Fin (m' - m) → F2) → Fin m' → F2 × F2
  decoder : Y → (Fin m' → F2) → Fin m → F2
  correct : ∀ y pairs r, decoder y (labels φ (encoder (pairs, r)) y) = labels ψ pairs y
  injective : ∀ y pairs, Function.Injective fun r => labels φ (encoder (pairs, r)) y

/-- Labels of the `ψ i` have an encoding by at most `n` labels of members of `S`, in which the decoder does not use the
state, and encoder and decoder have depth at most `D`. -/
def Replaceable (ψ : Fin m → Y → F2) (S : Set (Y → F2)) (n D : ℕ) : Prop :=
  ∃ m' ≤ n, ∃ (φ : Fin m' → Y → F2) (E : LabelEncoding ψ φ) (decoder : (Fin m' → F2) → Fin m → F2),
    (∀ j, φ j ∈ S) ∧ (∀ y, E.decoder y = decoder) ∧ InDepth E.encoder D ∧ InDepth decoder D

/-- **Definition 7.5.** There is a step from `S` to `S'` with the rate `ρ`, the padding `K` and the depth `D`. -/
def HasStep (ρ K D : ℕ) (S S' : Set (Y → F2)) : Prop :=
  ∀ (J : ℕ) (ψ : Fin J → Y → F2), (∀ i, ψ i ∈ S) → Replaceable ψ S' (ρ * (J + K)) D

section Families
variable {Ω N : Type} [Fintype Ω]

open Classical in
/-- **Definition 8.1.** The symbols `q ω` represent the predicate `v` with a loss of a factor `r`. For example, they do
if they fall into groups of `r` that each add up to `v`. -/
def Represents (q : Ω → Y → F2) (r : ℕ) (v : Y → F2) : Prop :=
  ∃ (s : ℕ) (A : Matrix Ω (Fin s) F2) (B : Matrix (Fin s) Ω F2),
    Fintype.card Ω ≤ r * s ∧ ∀ y, B * Matrix.diagonal (fun ω => q ω y) * A = v y • 1

/-- `q` is a family of at most `2 ^ n` symbols that represents each `v i` with a loss of a factor `r`. -/
structure IsFamily (q : Ω → Y → F2) (n r : ℕ) (v : N → Y → F2) : Prop where
  nonempty : Nonempty Ω
  card_le : Fintype.card Ω ≤ 2 ^ n
  represents : ∀ i, Represents q r (v i)

end Families

/-- The `i`th output bit of `f`, as a predicate on its inputs. -/
def outputBit {ℓ k : ℕ} (f : Str ℓ → Str k) (i : Fin k) : Str ℓ → F2 := fun z => if f z i then 1 else 0

/-- The linear forms in the input bits. -/
def linearForms (ℓ : ℕ) : Set (Str ℓ → F2) := Submodule.span F2 (Set.range (outputBit (id : Str ℓ → Str ℓ)))

end RandomizedEncodings
