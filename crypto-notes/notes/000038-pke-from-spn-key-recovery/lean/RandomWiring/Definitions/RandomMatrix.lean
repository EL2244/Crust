import RandomWiring.Definitions.Basic

/-! # Depth, natural properties, and the cipher with a random matrix -/

noncomputable section
namespace RandomWiring
open Complexity Cryptography Filter

/-! ## Depth -/

/-- `HasDepth e f`: a formula of depth at most `e` computes `f`. Its gates are arbitrary functions of two bits, and its
leaves are input bits or constants. This is the shared library's `InDepth`, for any type that is made of bits. -/
inductive HasDepth {X : Type} [Bits X] : ℕ → (X → F2) → Prop
  | leaf {e : ℕ} {f : X → F2} : f ∈ inputs X → HasDepth e f
  | gate {e : ℕ} {f g : X → F2} (op : F2 → F2 → F2) :
      HasDepth e f → HasDepth e g → HasDepth (e + 1) fun x => op (f x) (g x)

/-- Some test of size `Z` accepts at least half of all truth tables on `μ` variables, and rejects those of depth `e`. -/
def NaturalProperty (μ e Z : ℕ) : Prop :=
  ∃ test : (Str μ → F2) → F2, HasCirc test Z ∧ 1 / 2 ≤ (unif _).pr (test · = 1) ∧ ∀ f, HasDepth e f → test f = 0

/-- Natural properties against NC¹ exist. -/
def NaturalPropertiesExist : Prop := ∀ d, ∃ᶠ μ in atTop, NaturalProperty μ (d * Nat.log 2 μ + d) (2 ^ μ)

/-! ## The later rounds

They are a permutation `G k` of the blocks for each key `k`. A block has `n = len X` bits. -/

section
variable {X : Type} [Bits X] (G : X → Equiv.Perm X) (c : ℕ)

/-- For each key, each bit of the output has depth `c log n`. -/
def Shallow : Prop := ∀ k i, HasDepth (c * Nat.log 2 (len X)) fun x => bit i (G k x)

/-- One circuit of size `n ^ c` undoes the rounds, given the key. -/
def EasyToInvert : Prop := HasCirc (fun p : X × X => (G p.1).symm p.2) (len X ^ c)

end

/-- No circuit of size `Z` finds the key with probability above 1/2, given the public data `A` and the codebook `E A k`.
It reads the codebook at fixed places, so it chooses its plaintexts even before it sees `A`. -/
def HidesKey {P X : Type} [Bits P] [Bits X] [Finite X] (E : P → X → X → X) (publicData : Law P) (keys : Law X) (Z : ℕ) :
    Prop :=
  ∀ attack : P × (X → X) → X, HasCirc attack Z → ((publicData.prod keys).pr fun (A, k) => attack (A, E A k) = k) ≤ 1 / 2

/-! ## The first round -/

variable {F : Type} [Words F] {a h : ℕ}

/-- A binary matrix that acts on the bits of `a` words. -/
abbrev BitMatrix (F : Type) [Words F] (a : ℕ) : Type := Matrix (Fin a × Fin (width F)) (Fin a × Fin (width F)) F2

/-- The product of a binary matrix with the bits of a list of words. -/
def mulBits (A : BitMatrix F a) (x : Fin a → F) : Fin a → F :=
  fun i => toBits.symm fun b => A.mulVec (fun j => toBits (x j.1) j.2) (i, b)

/-- A uniform invertible matrix. -/
def invertibleMatrix (F : Type) [Words F] (a : ℕ) : Law (BitMatrix F a) := law fun A : GL _ F2 => A.val

/-- The cipher `G_k (A S (x + k))`. -/
def matrixCipher (S : Equiv.Perm F) (G : (Fin a → F) → Equiv.Perm (Fin a → F)) (A : BitMatrix F a) (k x : Fin a → F) :
    Fin a → F :=
  G k (mulBits A fun j => S (x j + k j))

/-- The same with `h` columns of `a` words, and one matrix for each column. -/
def columnCipher (S : Equiv.Perm F) (G : (Fin h → Fin a → F) → Equiv.Perm (Fin h → Fin a → F))
    (A : Fin h → BitMatrix F a) (k x : Fin h → Fin a → F) : Fin h → Fin a → F :=
  G k fun y => mulBits (A y) fun j => S (x y j + k y j)

/-- The word that must replace the input `x` to add `e` to the output of the S-box, if the key word is `ζ`. -/
def move (S : Equiv.Perm F) (ζ e x : F) : F := S.symm (S (x + ζ) + e) + ζ

/-- Different key words have different moves. This is the condition (17.1). -/
def MovesDiffer (S : Equiv.Perm F) : Prop := ∀ ζ ζ' e, ζ ≠ ζ' → e ≠ 0 → move S ζ e ≠ move S ζ' e

/-- The assumption of the general theorem holds at these block lengths `n`: some cipher with columns of at least `n ^ ε`
words, whose later rounds are easy to invert, hides some distribution of the key from attacks of size `2 ^ n ^ s`. The
later rounds have to be shallow only if there are natural properties. -/
def hardLengths (S : Equiv.Perm F) (c : ℕ) (s ε : ℝ) : Set ℕ :=
  {n | ∃ (h a : ℕ) (G : (Fin h → Fin a → F) → Equiv.Perm (Fin h → Fin a → F)) (keys : Law (Fin h → Fin a → F)),
    n = h * a * width F ∧ (n : ℝ) ^ ε ≤ a ∧ (NaturalPropertiesExist → Shallow G c) ∧ EasyToInvert G c ∧
    HidesKey (columnCipher S G) ((invertibleMatrix F a).iid (Fin h)) keys (subexp s n)}

end RandomWiring
