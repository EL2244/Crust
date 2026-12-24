import UnconditionalEncryption.Definitions

/-!
# The puzzle protocol (Section 11)

One device is used twice. It hides a bit in a string, in such a way that hiding the bit takes a fraction `1/H` of the string
and finding it takes a constant fraction. Alice hides one bit in each row of a table, and Bob hides the key in the column
of these bits. Here the table is just an array of bits; `Construction` says where it comes from.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Finset Matrix

/-- The bit that says whether `p` holds. -/
def flag (p : Prop) [Decidable p] : F2 := if p then 1 else 0

/-! ## Hiding one bit in a string -/

/-- The first `L` bits of a solution. -/
def identifier {L : ℕ} (v : Str (L + 1)) : Str L := Fin.init v

/-- The last bit of a solution. -/
def hiddenBit {L : ℕ} (v : Str (L + 1)) : F2 := v (Fin.last L)

/-- **Definition 11.1.** There are `μ = 2 ^ m` puzzles, so that `m` coins choose one. A string consists of blocks of `H` bits. In
each block, a puzzle has a position and a vector. -/
structure PuzzleSystem (H L : ℕ) : Type where
  (m blocks : ℕ)
  pos : Str m → Fin blocks → Fin H
  vec : Str m → Fin blocks → Str (L + 1)

namespace PuzzleSystem
variable {H L : ℕ} (S : PuzzleSystem H L)

abbrev Puzzle : Type := Str S.m

/-- A place in a string: a block, and a position in that block. -/
abbrev Place : Type := Fin S.blocks × Fin H

/-- The solution of the puzzle `a` on the string `b`. It reads one bit of each block. -/
def solution (b : S.Place → F2) (a : S.Puzzle) : Str (L + 1) := fun i => ∑ j, b (j, S.pos a j) * S.vec a j i

/-- The sum of the hidden bits of all puzzles whose identifier on `b` is `y`. It reads the whole string. -/
def decode (b : S.Place → F2) (y : Str L) : F2 :=
  ∑ a, flag (identifier (S.solution b a) = y) * hiddenBit (S.solution b a)

/-- Two puzzles have the identifier `y` on `b`. -/
abbrev Ambiguous (b : S.Place → F2) (y : Str L) : Prop :=
  ∃ a a', a ≠ a' ∧ identifier (S.solution b a) = y ∧ identifier (S.solution b a') = y

/-- Two puzzles have the same identifier on `b`. -/
abbrev HasClash (b : S.Place → F2) : Prop := ∃ a a', a ≠ a' ∧ identifier (S.solution b a) = identifier (S.solution b a')

/-- Decoding an identifier that is not ambiguous gives the hidden bit. -/
theorem decode_identifier {b : S.Place → F2} {a : S.Puzzle} (unique : ¬S.Ambiguous b (identifier (S.solution b a))) :
    S.decode b (identifier (S.solution b a)) = hiddenBit (S.solution b a) := by
  rw [decode, sum_eq_single a (fun a' _ ne => ?_) (by simp), flag, ite_eq_left rfl, one_mul]
  rw [flag, ite_eq_right fun same => unique ⟨a', a, ne, same, rfl⟩, zero_mul]

/-- The paper's `ξ(λ)`, in (11.1): the parity of the string to which a parity `l` of the solutions amounts. -/
def stringParity (l : S.Puzzle → Str (L + 1)) : S.Place → F2 :=
  fun p => ∑ a, if S.pos a p.1 = p.2 then l a ⬝ᵥ S.vec a p.1 else 0

/-- **Definition 11.4.** The solutions are independent, and a parity that involves `H` puzzles involves 1/16 of the string. -/
structure Good : Prop where
  independence : ∀ l, l ≠ 0 → S.stringParity l ≠ 0
  weight : ∀ l, H ≤ hammingNorm l → S.blocks * H ≤ 16 * hammingNorm (S.stringParity l)

end PuzzleSystem

/-! ## The protocol (Construction 11.2) -/

/-- The table has one row for each place of the outer system, and each row is a string for the inner system. -/
structure Protocol : Type where
  (H L : ℕ)
  (outer inner : PuzzleSystem H L)

namespace Protocol
variable (P : Protocol)

abbrev Row : Type := P.outer.Place
abbrev Cell : Type := P.Row × P.inner.Place
abbrev Table : Type := P.Cell → F2

/-- The number of cells. -/
def N : ℕ := P.outer.blocks * P.H * (P.inner.blocks * P.H)

theorem card_cell : Fintype.card P.Cell = P.N := by simp [N]

/-- Alice draws an inner puzzle for each row, and Bob draws one outer puzzle. -/
abbrev AliceCoins : Type := P.Row → P.inner.Puzzle
abbrev BobCoins : Type := P.outer.Puzzle

/-- A message consists of identifiers and a flag. Alice keeps her hidden bits and her flag. -/
abbrev AliceMessage : Type := (P.Row → Str P.L) × F2
abbrev BobMessage : Type := Str P.L × F2
abbrev AliceSecret : Type := (P.Row → F2) × F2

variable {P} in
def row (b : P.Table) (u : P.Row) : P.inner.Place → F2 := fun p => b (u, p)

/-- The paper's `η`: the hidden bits of Alice's puzzles. They form a string for the outer system. -/
def hiddenBits (b : P.Table) (α : P.AliceCoins) : P.Row → F2 := fun u => hiddenBit (P.inner.solution (row b u) (α u))

/-- Step 1. Alice sends the identifier of her puzzle in each row. -/
def aliceMessage (b : P.Table) (α : P.AliceCoins) : P.AliceMessage :=
  (fun u => identifier (P.inner.solution (row b u) (α u)), flag (P.outer.HasClash (P.hiddenBits b α)))

def aliceSecret (b : P.Table) (α : P.AliceCoins) : P.AliceSecret := (P.hiddenBits b α, (P.aliceMessage b α).2)

/-- Bob decodes Alice's bits and solves his puzzle on them. Only the rows that his puzzle selects matter. -/
def bobSolution (b : P.Table) (y : P.AliceMessage) (γ : P.BobCoins) : Str (P.L + 1) :=
  P.outer.solution (fun u => P.inner.decode (row b u) (y.1 u)) γ

/-- Step 2. Bob sends the identifier of his puzzle, and says whether one of his rows was ambiguous. -/
def bobMessage (b : P.Table) (y : P.AliceMessage) (γ : P.BobCoins) : P.BobMessage :=
  (identifier (P.bobSolution b y γ),
    flag (∃ j, P.inner.Ambiguous (row b (j, P.outer.pos γ j)) (y.1 (j, P.outer.pos γ j))))

/-- His key is the hidden bit of his puzzle, or 0 if a flag is set. -/
def bobKey (b : P.Table) (y : P.AliceMessage) (γ : P.BobCoins) : F2 :=
  if y.2 = 0 ∧ (P.bobMessage b y γ).2 = 0 then hiddenBit (P.bobSolution b y γ) else 0

/-- Step 3. Alice decodes Bob's identifier on her hidden bits. -/
def aliceKey (η : P.AliceSecret) (z : P.BobMessage) : F2 := if η.2 = 0 ∧ z.2 = 0 then P.outer.decode η.1 z.1 else 0

abbrev Coins : Type := P.AliceCoins × P.BobCoins
abbrev Transcript : Type := P.AliceMessage × P.BobMessage

/-- The paper's `τ`: the two messages. -/
def transcript (b : P.Table) (ω : P.Coins) : P.Transcript := (P.aliceMessage b ω.1, P.bobMessage b (P.aliceMessage b ω.1) ω.2)

/-- The paper's `κ`: the common key. -/
def key (b : P.Table) (ω : P.Coins) : F2 := P.bobKey b (P.aliceMessage b ω.1) ω.2

theorem flag_eq_zero {p : Prop} [Decidable p] : flag p = 0 ↔ ¬p := by simp [flag]

variable (b : P.Table) (α : P.AliceCoins) (γ : P.BobCoins)

/-- If Bob's flag is not set, he has solved his puzzle on Alice's hidden bits. -/
theorem bobSolution_eq (unset : (P.bobMessage b (P.aliceMessage b α) γ).2 = 0) :
    P.bobSolution b (P.aliceMessage b α) γ = P.outer.solution (P.hiddenBits b α) γ := by
  unfold bobSolution PuzzleSystem.solution
  refine funext fun i => sum_congr rfl fun j _ => congrArg (· * P.outer.vec γ j i) ?_
  exact P.inner.decode_identifier fun ambiguous => flag_eq_zero.1 unset ⟨j, ambiguous⟩

/-- **The keys always agree.** -/
theorem keys_agree :
    P.aliceKey (P.aliceSecret b α) (P.bobMessage b (P.aliceMessage b α) γ) = P.bobKey b (P.aliceMessage b α) γ := by
  refine ite_congr rfl (fun ⟨alice, bob⟩ => ?_) fun _ => rfl
  change P.outer.decode (P.hiddenBits b α) (identifier (P.bobSolution b (P.aliceMessage b α) γ)) = _
  rw [P.bobSolution_eq b α γ bob]
  exact P.outer.decode_identifier fun ⟨a, a', ne, h, h'⟩ => flag_eq_zero.1 alice ⟨a, a', ne, h.trans h'.symm⟩

/-- The parameters (11.2) for `H = 2 ^ h`, with two good systems. The table then has `2⁶⁹ H¹⁵` cells. -/
structure IsStandard (h : ℕ) : Prop where
  H_eq : P.H = 2 ^ h
  L_eq : P.L = 13 * h + 65
  outer_m : P.outer.m = 3 * h + 11
  inner_m : P.inner.m = 8 * h + 34
  outer_blocks : P.outer.blocks = 2 ^ (12 + h + P.outer.m)
  inner_blocks : P.inner.blocks = 2 ^ (12 + h + P.inner.m)
  outer_good : P.outer.Good
  inner_good : P.inner.Good

variable {P} in
theorem IsStandard.N_eq {h : ℕ} (std : P.IsStandard h) : P.N = 2 ^ (15 * h + 69) := by
  rw [N, std.outer_blocks, std.inner_blocks, std.outer_m, std.inner_m, std.H_eq, ← pow_add, ← pow_add, ← pow_add]
  exact congrArg _ (by omega)

end Protocol
end UnconditionalEncryption
