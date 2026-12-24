import OwnKey.Background.Depth
import OwnKey.Examples.BrokenCiphers
import OwnKey.Examples.KeysCanBeTried
import OwnKey.Examples.StandardNotions
import Shared.Complexity.Math.Roots

/-! # Tests of the definitions

No theorem of the paper depends on this file or on its folder. `StandardNotions` compares our definitions with the
shared library's, `BrokenCiphers` has objects that fail the assumptions, and `KeysCanBeTried` shows that KDM security
cannot be had for free. -/

noncomputable section
namespace OwnKey
open Complexity Cryptography Filter

/-! ## Block lengths -/

/-- A family may have all block lengths. -/
def BlockLengths.all : BlockLengths := ⟨Set.univ, .of_forall fun y => ⟨y, trivial, le_rfl, by omega⟩⟩

/-- A family may have only the powers of two as its block lengths. -/
def BlockLengths.powersOfTwo : BlockLengths := ⟨Set.range (2 ^ ·), (eventually_ge_atTop 1).mono fun _ pos =>
  let ⟨u, between⟩ := exists_le_pow_le_mul one_lt_two pos
  ⟨_, ⟨u, rfl⟩, between⟩⟩

/-- "For all large block lengths" is never an empty claim. -/
theorem BlockLengths.large_neBot (N : BlockLengths) : N.large.NeBot :=
  frequently_mem_iff_neBot.1 <| frequently_atTop.2 fun bound =>
    let ⟨_, ⟨n, member, lower, _⟩, large⟩ := (N.dense.and (eventually_ge_atTop bound)).exists
    ⟨n, large.trans lower, member⟩

/-! ## Shallow functions -/

/-- The guiding example is O(log n) rounds, each of constant depth. Depths add up from round to round, and
`HasDepth.hasCirc_pow` then gives polynomial size. -/
theorem hasDepth_rounds {n d : ℕ} (rounds : List (Str n → Str n)) (each : ∀ R ∈ rounds, ∀ j, HasDepth (R · j) d) :
    ∀ j, HasDepth (fun x => rounds.foldr (fun R y => R y) x j) (d * rounds.length) := by
  induction rounds with
  | nil => exact fun j => .input j
  | cons R earlier ih =>
    rw [List.forall_mem_cons] at each
    exact fun j => (each.1 j).comp (ih each.2)

/-! ## Example 4.1 -/

/-- The permutation x(x + 1)/2 modulo 16. -/
def toyPermutation : Equiv.Perm (Str 4) where
  toFun x := bin 4 (num x * (num x + 1) / 2)
  invFun y := bin 4 ([0, 1, 11, 2, 8, 6, 3, 10, 15, 14, 4, 13, 7, 9, 12, 5].getD (num y) 0)
  left_inv x := by decide +kernel +revert
  right_inv y := by decide +kernel +revert

/-- From the masks 3 and 4, with no public shifts, the garbler computes the mask 11. -/
theorem toy_garbler : andMask toyPermutation (bin 4 3) (bin 4 4) 0 = bin 4 11 := by decide +kernel

/-- What the evaluator holds under the key (9, 3): the three labels, the same after P or encryption, their combination,
its half, and the label of the output. -/
def toyEvaluator (b₁ b₂ : F2) : List ℕ :=
  let (P, k, k') := (toyPermutation, bin 4 9, bin 4 3)
  let label (K : ℕ) (b : F2) := bin 4 K + b • k
  let forward (K : ℕ) (b : F2) := if b = 1 then mixedCipher P (k, k') (label K b) else P (label K b)
  let combined := forward 3 b₁ ⊞ₙ forward 4 b₂ ⊟ₙ forward 7 (b₁ + b₂)
  let output := if b₁ * b₂ = 1 then P.symm (halve combined ⊟ₙ k') + k else P.symm (halve combined)
  [label 3 b₁, label 4 b₂, label 7 (b₁ + b₂), forward 3 b₁, forward 4 b₂, forward 7 (b₁ + b₂), combined, halve combined,
    output].map num

/-- The paper's table. The last entry is 11 if b₁b₂ = 0, and 2 = 11 ⊕ 9 otherwise. -/
theorem toy_evaluator :
    toyEvaluator 0 0 = [3, 4, 7, 6, 10, 12, 4, 2, 11] ∧
    toyEvaluator 0 1 = [3, 13, 14, 6, 13, 15, 4, 2, 11] ∧
    toyEvaluator 1 0 = [10, 4, 14, 9, 10, 15, 4, 2, 11] ∧
    toyEvaluator 1 1 = [10, 13, 7, 9, 13, 12, 10, 5, 2] := by decide +kernel

/-! ## Two identities from Section 5 -/

/-- When the original Even–Mansour cipher P(x ⊕ k) ⊕ k' encrypts its key (k, k') in counter mode, the last XOR cancels
in the second block. Inverting P then gives k. -/
theorem evenMansour_reveals_key {n : ℕ} (P : Equiv.Perm (Str n)) (k k' r : Str n) :
    P.symm ((counterMode (fun x => P (x + k) + k') ![k, k'] r).2 1) + (r ⊞ₙ bin n 2) = k := by
  simp [counterMode, LinearBits.add_add_cancel_right, LinearBits.add_add_cancel_middle]

/-- If E is the mixed cipher, then E(x) ⊞ P(x) has the same value at x and at x ⊕ k. -/
theorem mixedCipher_period {n : ℕ} (P : Str n → Str n) (k k' x : Str n) :
    mixedCipher P (k, k') (x + k) ⊞ₙ P (x + k) = mixedCipher P (k, k') x ⊞ₙ P x := residue_injective <| by
  simp only [mixedCipher, LinearBits.add_add_cancel_right, residue_addMod]
  ring

end OwnKey
