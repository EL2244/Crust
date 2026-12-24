import Shared.Cryptography.Definitions.Attackers

/-!
# Table ciphers (Sections 4.1 and 9.1)

`Str n` is the type of strings of `n` bits, on which `+` is XOR. Tables and bit positions are numbered from 0, so the lookup
in table `ℓ` comes between the round permutations `P ℓ` and `P (ℓ + 1)`.
-/

noncomputable section
namespace WhiteBox
open Complexity Cryptography

/-- The way in which a lookup combines a word `y` of the state with an entry `s`. Any two of `y`, `s` and the result
determine the third. -/
structure Operation (b : ℕ) where
  (combine undo solve : Str b → Str b → Str b)
  undo_combine : ∀ y s, undo (combine y s) s = y
  solve_combine : ∀ y s, solve y (combine y s) = s

/-- XOR is the operation that the paper uses everywhere but in Section 9. -/
def Operation.xor (b : ℕ) : Operation b where
  combine y s := y + s
  undo z s := z - s
  solve y z := z - y
  undo_combine := add_sub_cancel_right
  solve_combine := add_sub_cancel_left

/-- A table cipher has blocks of `n` bits, `L` tables with addresses of `a` bits and entries of `b` bits, and a whitening
key of `n'` bits. Each lookup has its own operation. -/
structure Params where
  (n L a b n' : ℕ)
  op : Fin L → Operation b
  positive : 0 < L ∧ 0 < a ∧ 0 < b
  fits : a + b ≤ n ∧ n' ≤ n

section
variable (p : Params)

def Params.UsesXor : Prop := ∀ ℓ, p.op ℓ = .xor p.b

abbrev Block : Type := Str p.n

/-- The maps `P₀, …, P_L`. Where it matters, a hypothesis says that they are permutations. -/
abbrev Rounds : Type := Fin (p.L + 1) → Block p → Block p

abbrev Permutations : Type := Fin (p.L + 1) → Equiv.Perm (Block p)

abbrev Tables : Type := Fin p.L → Str p.a → Str p.b

/-- A key consists of the tables and the whitening key. -/
abbrev Key : Type := Tables p × Str p.n'

/-- The length `λ` of a key. -/
def Params.keyLength : ℕ := 2 ^ p.a * p.b * p.L + p.n'

/-- One address for each table. -/
abbrev Addresses : Type := Fin p.L → Str p.a

/-- One entry for each table. -/
abbrev Entries : Type := Fin p.L → Str p.b

end

variable {p : Params}

/-- The entries `T[c]`. -/
def entries (T : Tables p) (c : Addresses p) : Entries p := fun ℓ => T ℓ (c ℓ)

/-- The address is the first `a` bits of the state. -/
def addr (x : Block p) : Str p.a := fun i => x ⟨i, by have := p.fits; omega⟩

/-- The word that a lookup changes is the next `b` bits. -/
def word (x : Block p) : Str p.b := fun j => x ⟨p.a + j, by have := p.fits; omega⟩

/-- The state `x`, with its word replaced by `y`. -/
def withWord (x : Block p) (y : Str p.b) : Block p :=
  fun i => if h : p.a ≤ i ∧ i < p.a + p.b then y ⟨i - p.a, by omega⟩ else x i

/-- The lookup in table `ℓ`. -/
def lookup (T : Tables p) (ℓ : Fin p.L) (x : Block p) : Block p :=
  withWord x ((p.op ℓ).combine (word x) (T ℓ (addr x)))

/-- The whitening key is XORed into the first `n'` bits. -/
def whiten (K : Str p.n') (x : Block p) : Block p := fun i => if h : i < p.n' then x i + K ⟨i, h⟩ else x i

/-- The state after each round permutation, on the input `v`. -/
def state (P : Rounds p) (T : Tables p) (v : Block p) : Fin (p.L + 1) → Block p :=
  Fin.induction (P 0 v) fun ℓ x => P ℓ.succ (lookup T ℓ x)

/-- **Definition 4.1.** The table cipher `E_k`. -/
def encrypt (P : Rounds p) (k : Key p) (v : Block p) : Block p := whiten k.2 (state P k.1 v (Fin.last p.L))

/-- The addresses that are read on the input `v`. -/
def accessPattern (P : Rounds p) (T : Tables p) (v : Block p) : Addresses p := fun ℓ => addr (state P T v ℓ.castSucc)

end WhiteBox
