import LossyFunctions.Sorting.Numbering
import LossyFunctions.Hybrids.Blind

/-!
# Moving the occurrences of a value

Swaps with blanks can move the occurrences of a value from one set of entries to another of the same size. Taken in
increasing order, the entries that have been left and those that have been filled are initial segments, so the table
stays small. This is Step 2 of Lemma 8.2 and Step 1 of Theorem 8.3.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

open Classical in
/-- The table `h` with the value `y` at the entries in `A`. -/
def withValue {X Y : Type} (h : X → Y) (y : Y) (A : X → Prop) (x : X) : Y := if A x then y else h x

section
variable {X Y : Type} {key : X → ℕ} {A B : Set X} {x x' : X}

/-! ## Listing a set -/

section
open scoped Classical

/-- The position of `x` when the elements of `A` are listed by increasing key. -/
def position (key : X → ℕ) (A : Set X) (x : X) : ℕ := Nat.count (· ∈ key '' A) (key x)

theorem position_mono (h : key x ≤ key x') : position key A x ≤ position key A x' := Nat.count_monotone _ h

theorem position_inj (inj : Injective key) (hx : x ∈ A) (hx' : x' ∈ A) (e : position key A x = position key A x') :
    x = x' := inj (Nat.count_injective (p := (· ∈ key '' A)) ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩ e)

/-- The positions are the numbers below the size of the set. -/
theorem exists_position_iff [Finite X] (inj : Injective key) {j : ℕ} :
    (∃ x ∈ A, position key A x = j) ↔ j < A.ncard := by
  have keys : {k | k ∈ key '' A}.Finite := A.toFinite.image key
  rw [← A.ncard_image_of_injective inj, Set.ncard_eq_toFinset_card (key '' A) keys]
  refine ⟨fun ⟨x, hx, e⟩ => e ▸ Nat.count_lt_card keys ⟨x, hx, rfl⟩, fun lt => ?_⟩
  obtain ⟨x, hx, e⟩ := Nat.nth_mem_of_lt_card keys lt
  exact ⟨x, hx, by rw [position, e, Nat.count_nth_of_lt_card_finite keys lt]⟩

end

/-! ## The moves -/

/-- The entries that hold the value after `j` moves from `A` to `B`. -/
def afterMoves (key : X → ℕ) (A B : Set X) (j : ℕ) (x : X) : Prop :=
  x ∈ A ∩ B ∨ x ∈ A \ B ∧ ¬ position key (A \ B) x < j ∨ x ∈ B \ A ∧ position key (B \ A) x < j

theorem afterMoves_zero : afterMoves key A B 0 = (· ∈ A) :=
  funext fun x => by by_cases hB : x ∈ B <;> simp [afterMoves, hB]

variable [Finite X]

theorem afterMoves_all (inj : Injective key) (count : (A \ B).ncard = (B \ A).ncard) :
    afterMoves key A B (A \ B).ncard = (· ∈ B) := by
  funext x
  have listed {C : Set X} (h : x ∈ C) := (exists_position_iff inj).1 ⟨x, h, rfl⟩
  have left := @listed (A \ B)
  have filled := @listed (B \ A)
  grind [afterMoves]

/-- A move is a swap with a blank. -/
theorem afterMoves_succ [DecidableEq X] (inj : Injective key) (count : (A \ B).ncard = (B \ A).ncard) {h : X → Y}
    (y : Y) {blank : Y} (free : ∀ x ∈ A ∪ B, h x = blank) {j : ℕ} (hj : j < (A \ B).ncard) : ∃ a b, ∀ x,
      withValue h y (afterMoves key A B j) (Equiv.swap a b x) = withValue h y (afterMoves key A B (j + 1)) x := by
  obtain ⟨a, ha, ea⟩ := (exists_position_iff inj).2 hj
  obtain ⟨b, hb, eb⟩ := (exists_position_iff inj).2 (count ▸ hj)
  refine ⟨a, b, fun x => ?_⟩
  have := fun hx => position_inj (x := x) inj hx ha
  have := fun hx => position_inj (x := x) inj hx hb
  have := free a (.inl ha.1)
  have := free b (.inr hb.1)
  clear free inj count hj
  simp only [withValue, afterMoves, Equiv.swap_apply_def]
  grind (splits := 40)

end

variable [Regime] {s : Scale} {X Y : Index → Type} [∀ i, Bits (X i)] [∀ i, Bits (Y i)] [∀ i, Data (X i)]

/-- At every stage, two thresholds describe the entries that hold the value. -/
theorem small_afterMoves {key : ∀ i, X i → ℕ} (hkey : SmallNat s key) {A B : ∀ i, X i → Prop} (hA : Small s A)
    (hB : Small s B) (j : Index → ℕ) : Small s fun i => afterMoves (key i) {x | A i x} {x | B i x} (j i) := by
  have first (C : ∀ i, Set (X i)) : Small s fun i x => position (key i) (C i) x < j i :=
    hkey.initialSegment fun i x x' le => (position_mono le).trans_lt
  exact (hA.and hB).or (((hA.and hB.not).and (first _).not).or ((hB.and hA.not).and (first _)))

/-- An observer that is blind to swaps sees how many blank entries are given the value `y`, but not which. -/
theorem BlindToSwaps.near_of_same_count [∀ i, DecidableEq (X i)] {F : ∀ i, (X i → Y i) → ℝ} (hF : BlindToSwaps s F)
    {h : ∀ i, X i → Y i} (hh : Small s h) (y blank : ∀ i, Y i) {A B : ∀ i, X i → Prop} (hA : Small s A) (hB : Small s B)
    (free : ∀* i, ∀ x, A i x ∨ B i x → h i x = blank i)
    (count : ∀* i, {x | A i x}.ncard = {x | B i x}.ncard) :
    (fun i => F i (withValue (h i) (y i) (A i))) ~[s] fun i => F i (withValue (h i) (y i) (B i)) := by
  obtain ⟨key, hkey, inj, -⟩ := hh.dom.exists_key
  -- There are as many entries to leave as to fill.
  replace count := count.mono fun _ =>
    (Set.ncard_eq_ncard_iff_ncard_sdiff_eq_ncard_sdiff (Set.toFinite _) (Set.toFinite _)).1
  refine (Near.chain (fun i j => F i (withValue (h i) (y i) (afterMoves (key i) {x | A i x} {x | B i x} j)))
    (hh.dom.exp_ncard fun i => {x | A i x} \ {x | B i x}) fun j hj => ?_).of_sub_eq
    (count.mono fun i count => by rw [afterMoves_zero, afterMoves_all (inj i) count]; rfl)
  obtain ⟨a, b, step⟩ := choose_two_families <| (count.and (free.and hj)).mono fun i h =>
    afterMoves_succ (inj i) h.1 (y i) h.2.1 h.2.2
  exact (hF _ (by small [small_afterMoves hkey hA hB j]) a b).trans
    (.of_eventuallyEq (step.mono fun i e => congrArg (F i) (funext e)))

end LossyFunctions
