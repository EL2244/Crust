import LossyFunctions.Sorting.Order
import LossyFunctions.Hybrids.Blind

/-!
# Sort into a blank row

The paper's Figure 1. The entries of a regular table `f` move from the upper row to the blank lower row in sorted
order, and each value is renamed to the next label when its turn comes.

    65 17 88 17 42 88 65 42        65  ⊥ 88  ⊥  ⊥ 88 65  ⊥         ⊥  ⊥  ⊥  ⊥  ⊥  ⊥  ⊥  ⊥
     ⊥  ⊥  ⊥  ⊥  ⊥  ⊥  ⊥  ⊥    →    0  0  1  1  ⊥  ⊥  ⊥  ⊥    →    0  0  1  1  2  2  3  3

At every stage the upper row is `f` above a threshold and the lower row is an initial piece of a fixed pattern, so the
table has a small circuit. At the end no trace of `f` is left.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

section
variable {v m d p : ℕ} {f : Str v → Str m} {rank : Equiv.Perm (Str v)}

/-- Two rows, of which `false` is the upper. An entry is blank, a value `(false, y)`, or a label `(true, y)`. -/
abbrev TwoRows (v m : ℕ) : Type := Bool × Str v → Option (Bool × Str m)

/-- The label at position `q` of the pattern in which every label occurs `d` times. -/
def blockLabel (m d q : ℕ) : Bool × Str m := (true, bin m (q / d))

/-- Before the sort. -/
def unsortedRows (f : Str v → Str m) (x : Bool × Str v) : Option (Bool × Str m) :=
  if x.1 then none else some (false, f x.2)

/-- After `p` entries have been moved. Those with the same value as the last one already have its label. -/
def halfSorted (f : Str v → Str m) (rank : Equiv.Perm (Str v)) (d p : ℕ) (x : Bool × Str v) : Option (Bool × Str m) :=
  if x.1 then
    if num x.2 < p then some (blockLabel m d (num x.2)) else none
  else if num (rank x.2) < p then none
  else if 0 < p ∧ num (rank x.2) / d < (p - 1) / d + 1 then some (blockLabel m d (p - 1))
  else some (false, f x.2)

/-- After the sort. -/
def sortedRows (m d : ℕ) (x : Bool × Str v) : Option (Bool × Str m) :=
  if x.1 then some (blockLabel m d (num x.2)) else none

@[simp] theorem halfSorted_zero : halfSorted f rank d 0 = unsortedRows f :=
  funext fun x => by simp [halfSorted, unsortedRows]

@[simp] theorem halfSorted_all : halfSorted f rank d (2 ^ v) = sortedRows m d :=
  funext fun x => by simp [halfSorted, sortedRows, num_lt]

/-- **One step of the sort** is a swap of two entries and a swap of two values. -/
theorem halfSorted_succ (vm : v ≤ m) (blocks : ∀ w w', f w = f w' ↔ num (rank w) / d = num (rank w') / d)
    (hp : p < 2 ^ v) : ∃ y y', ∀ x, halfSorted f rank d (p + 1) x =
      (halfSorted f rank d p (Equiv.swap (false, rank.symm (bin v p)) (true, bin v p) x)).map (Equiv.swap y y') := by
  generalize hc : rank.symm (bin v p) = c
  have next : num (rank c) = p := by rw [← hc, Equiv.apply_symm_apply, num_bin hp]
  have before : (p - 1) / d ≤ p / d := Nat.div_le_div_right (Nat.sub_le _ _)
  -- The value is renamed only if it is the first of its block to move.
  refine ⟨if 0 < p ∧ p / d = (p - 1) / d then blockLabel m d p else (false, f c), blockLabel m d p, ?_⟩
  rintro ⟨_ | _, w⟩
  · -- The upper row loses the entry `c`, and the rest of its block takes the label.
    by_cases moves : w = c
    · simp [moves, halfSorted, next, num_bin hp]
    have other : num (rank w) ≠ p := fun e => moves (rank.injective (num_injective (e.trans next.symm)))
    have later : p ≤ num (rank w) → p / d ≤ num (rank w) / d := Nat.div_le_div_right
    have same := blocks w c
    rw [Equiv.swap_apply_of_ne_of_ne (by simpa using moves) (by simp)]
    simp only [halfSorted, blockLabel, Nat.add_sub_cancel, next, Bool.false_eq_true, ite_false, apply_ite (Option.map _),
      Option.map_none, Option.map_some, Equiv.swap_apply_def] at same ⊢
    clear blocks hc hp
    generalize (p - 1) / d = a, p / d = b, num (rank w) / d = e at *
    grind (splits := 40)
  · -- The lower row gains the label at position `p`. A new label differs from all the earlier ones.
    by_cases moves : w = bin v p
    · rw [moves, Equiv.swap_apply_right]
      simp only [halfSorted, blockLabel, next, num_bin hp, Bool.false_eq_true, ite_false, ite_true,
        apply_ite (Option.map _), Option.map_none, Option.map_some, Equiv.swap_apply_def]
      clear blocks hc hp
      generalize (p - 1) / d = a, p / d = b at *
      grind (splits := 40)
    have other : num w ≠ p := fun e => moves (by rw [← e, bin_num])
    have earlier : num w < p → num w / d ≤ (p - 1) / d := fun h => Nat.div_le_div_right (by omega)
    have room {q : ℕ} (h : q < 2 ^ v) : q / d < 2 ^ m :=
      (Nat.div_le_self _ _).trans_lt (h.trans_le (Nat.pow_le_pow_right Nat.two_pos vm))
    have labels := bin_injOn (room (num_lt w)) (room hp)
    rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using moves)]
    simp only [halfSorted, blockLabel, ite_true, apply_ite (Option.map _), Option.map_none, Option.map_some,
      Equiv.swap_apply_def]
    clear blocks hc hp room
    generalize (p - 1) / d = a, p / d = b, num w / d = e at *
    grind (splits := 40)

end

variable [Regime] {s : Scale} {v m d : Index → ℕ} {f : ∀ i, Str (v i) → Str (m i)} {rank : ∀ i, Equiv.Perm (Str (v i))}

/-- **Every half-sorted table has a small circuit.** -/
theorem small_halfSorted (hf : Small s f) (hrank : HasThresholds s rank) (regular : ∀* i, Regular (d i) (f i))
    (p : Index → ℕ) : Small s fun i => halfSorted (f i) (rank i) (d i) (p i) := by
  have : Exp s d := ⟨v, hf.dom.length, regular.mono fun _ h => h.le⟩
  have moved : Small s fun i w => num (rank i w) < p i := by simpa using hrank (fun _ => 1) p
  have renamed := hrank d fun i => (p i - 1) / d i + 1
  small

/-- **The sort goes unnoticed** by an observer that notices no swap of two entries or of two values. -/
theorem near_sortedRows {G : ∀ i, TwoRows (v i) (m i) → ℝ} (entries : BlindToSwaps s G)
    (values : ∀ t, Small s t → ∀ y y' : ∀ i, Bool × Str (m i),
      (fun i => G i (t i)) ~[s] fun i => G i fun x => (t i x).map (Equiv.swap (y i) (y' i)))
    (hf : Small s f) (vm : ∀* i, v i ≤ m i) (regular : ∀* i, Regular (d i) (f i)) :
    (fun i => G i (unsortedRows (f i))) ~[s] fun i => G i (sortedRows (m i) (d i)) := by
  obtain ⟨rank, hrank, sorted⟩ := exists_rank (SmallNat.num hf)
  refine (Near.chain (s := s) (m := fun i => 2 ^ v i) (fun i p => G i (halfSorted (f i) (rank i) (d i) p)) (by small)
    fun p hp => ?_).congr (by simp) (by simp)
  have stage := small_halfSorted hf hrank regular p
  obtain ⟨y, y', step⟩ := choose_two_families <| (vm.and (regular.and hp)).mono fun i h =>
    halfSorted_succ h.1 (h.2.1.blocks_of_strings (sorted i)) h.2.2
  have move := entries _ stage (fun i => (false, (rank i).symm (bin (v i) (p i)))) fun i => (true, bin (v i) (p i))
  exact (move.trans (values _ (by small) y y')).trans
    (.of_eventuallyEq (step.mono fun i step => congrArg (G i) (funext step).symm))

end LossyFunctions
