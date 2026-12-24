import ArbitraryGates.Statements
import ArbitraryGates.Function.Parts
import ArbitraryGates.Function.StableSort
import Shared.Complexity.PolyTime
import Shared.Complexity.PolyTime.Bits.Compare

/-! # The explicit functions take polynomial time

The definition is itself the algorithm, except that we sort by counting. `PTime e f` says that `f a` is computed in
polynomial time from the code `e a`. The shared library's tactics `ptime` and `polytime` follow a definition operation
by operation. They have to be told that the lengths of a level are small, which holds once we have tested that the level
is allowed. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Superlinear Parts
variable {α : Type} {e : α → Complexity.Tree} {n l j T W k w : α → ℕ}

theorem ptime_pow_of_le (hl : PTime e l) (hk : PTime e k) (hn : PTime e n) (le : ∀ a, l a ^ k a ≤ n a) :
    PTime e fun a => l a ^ k a := (PTime.min_pow hl hk hn).congr fun a => (min_eq_left (le a)).symm

theorem ptime_partLength (hn : PTime e n) : PTime e fun a => partLength (n a) := by
  refine ptime_pow_of_le (n := fun a => n a / 3 + 1) (.const 2) (by polytime) (by polytime) fun a => ?_
  rcases eq_or_ne (n a / 3) 0 with zero | pos
  · simp [zero]
  · exact (Nat.pow_log_le_self 2 pos).trans (Nat.le_succ _)

/-- To find the word for a place, count for each word how many belong in front of it. -/
theorem ptime_sortBlock {key : ∀ a, Fin (W a) → Word (k a)} {word : ∀ a, Fin (W a) → Word (w a)} (hW : PTime e W)
    (keys : PTime e key) (words : PTime e word) : PTime e fun a => sortBlock (key a) (word a) := by
  have order : PTime (ext e fun a => Fin (W a)) fun p => sortBlock (key p.1) id p.2 :=
    .of_unique (by ptime) (by simp only [stableKey_lt_iff]; ptime [PDec.num_lt_num])
      fun p i => card_earlier_eq_iff (key p.1) i p.2
  show PTime e fun a p => word a (sortBlock (key a) id p)
  ptime

theorem ptime_sortBlocks {s : ∀ a, Blocks (T a) (W a) (k a)} {X : ∀ a, Blocks (T a) (W a) (w a)} (hT : PTime e T)
    (hW : PTime e W) (keys : PTime e s) (words : PTime e X) : PTime e fun a t => sortBlock (s a t) (X a t) := by
  ptime [ptime_sortBlock]

theorem ptime_readBlocks {x : ∀ a, Word (n a)} {start : α → ℕ} (hn : PTime e n) (hx : PTime e x) (hs : PTime e start)
    (hT : PTime e T) (hW : PTime e W) (hk : PTime e k) :
    PTime e fun a => (readBlocks (x a) (start a) : Blocks (T a) (W a) (k a)) := by
  unfold readBlocks bitAt position
  ptime

theorem ptime_writeBlocks {Y : ∀ a, Blocks (T a) (W a) (k a)} (hn : PTime e n) (hY : PTime e Y) (hT : PTime e T)
    (hW : PTime e W) (hk : PTime e k) : PTime e fun a (p : Fin (n a)) => writeBlocks (Y a) p := by
  unfold writeBlocks position
  ptime

/-- An allowed level has at most ν words in a block, so there is time to read its blocks and sort them. -/
theorem ptime_allowed_level {x : ∀ a, Word (n a)} (hn : PTime e n) (hl : PTime e l) (hj : PTime e j) (hx : PTime e x)
    (allowed : ∀ a, Allowed (n a) (2 ^ l a) (j a)) : PTime e fun a => sortAtLevel (n a) (2 ^ l a) (j a) (x a) := by
  have field : PTime e fun a => fieldLength (n a) := by polytime
  have part := ptime_partLength hn
  have short (a) : addressLength (2 ^ l a) (j a) ≤ fieldLength (n a) := by have := allowed a; omega
  have base := ptime_pow_of_le (.const 2) hl field fun a => (lt_addressLength (allowed a).1).1.trans (short a)
  have address : PTime e fun a => addressLength (2 ^ l a) (j a) := ptime_pow_of_le base (by ptime) field short
  have array := ptime_pow_of_le (.const 2) address part fun a => two_pow_le (short a)
  have block : PTime e fun a => blockLength (2 ^ l a) (j a) := by unfold blockLength; ptime
  have key : PTime e fun a => keyLength (2 ^ l a) (j a) := by unfold keyLength; ptime
  have word : PTime e fun a => wordLength (2 ^ l a) (j a) := by unfold wordLength; ptime
  have count : PTime e fun a => blockCount (n a) (2 ^ l a) (j a) := by unfold blockCount; ptime
  have sorted := ptime_sortBlocks count block
    (ptime_readBlocks (start := fun a => 2 * fieldLength (n a)) hn hx (by ptime) count block key)
    (ptime_readBlocks hn hx part count block word)
  exact (ptime_writeBlocks part sorted count block word).congr fun a => funext fun _ => ite_eq_left (allowed a)

theorem ptime_sortingMap {x : ∀ a, Word (n a)} (hn : PTime e n) (hx : PTime e x) :
    PTime e fun a => sortingMap (n a) (x a) := by
  have part : PTime e fun a => 2 ^ fieldLength (n a) := ptime_partLength hn
  have small := part.pbound
  have hl : PTime e fun a => num (header (x a)).1 := by polytime
  have hj : PTime e fun a => num (header (x a)).2 := by polytime
  -- This test is made in binary, since the address length may be exponential in `n`.
  have test : PDec e fun a => Allowed (n a) (2 ^ num (header (x a)).1) (num (header (x a)).2) := by
    unfold Allowed addressLength
    polytime
  have zero : PTime e fun a (_ : Fin (partLength (n a))) => (0 : F2) := by unfold partLength; ptime
  refine (PTime.dite (f := fun a _ => sortingMap (n a) (x a)) (g := fun _ _ _ => 0) test
    (ptime_allowed_level hn.restrict hl.restrict hj.restrict hx.restrict Subtype.prop) zero.restrict).congr fun a => ?_
  split_ifs with allowed
  exacts [rfl, funext fun _ => ite_eq_right allowed]

/-- **Both functions are computable in polynomial time.** -/
theorem explicit : Explicit := by
  have map : PTime enc fun x : Σ n, Word n => sortingMap x.1 x.2 := ptime_sortingMap (by ptime) (by ptime)
  have part : PTime enc fun x : Σ n, Word n => partLength x.1 := ptime_partLength (by ptime)
  exact ⟨map.polyTime, PTime.polyTime (by unfold sortingParity bitAt; ptime)⟩

end ArbitraryGates
