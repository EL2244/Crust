import LossyFunctions.Sorting.Regular

/-!
# Sorting two tables at once

Lemma 11.2. Suppose that every preimage set of one regular table lies inside a preimage set of another. Then one order
sorts them both, so the same swaps of entries serve for both, and only the renamings differ.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

/-- The first component of the table is `d`-to-one, the second is `d'`-to-one, and the second determines the first. -/
structure NestedRegular {W V : Type} (d d' : ℕ) (f : W → V × V) : Prop where
  coarse : Regular d fun w => (f w).1
  fine : Regular d' fun w => (f w).2
  nested : ∀ w w', (f w).2 = (f w').2 → (f w).1 = (f w').1

/-- Both components, repeated in every row. -/
def bothInEveryRow {Z W V : Type} (f : W → V × V) (x : Z × W) : Option (Z × Bool × V) × Option (Z × Bool × V) :=
  (inEveryRow (fun w => (f w).1) x, inEveryRow (fun w => (f w).2) x)

variable [Regime] {u ℓ s : Scale} {v m d d' : Index → ℕ}

/-- `F` does not notice if the values of each component are renamed. -/
def BlindToBothNames {X Y Y' : Index → Type} [∀ i, Bits (X i)] [∀ i, Bits (Y i)] [∀ i, Bits (Y' i)] (s : Scale)
    (F : ∀ i, (X i → Y i × Y' i) → ℝ) : Prop :=
  ∀ g g' : ∀ i, X i → Y i × Y' i, Small s g → Small s g' →
    (∀* i, SameFibers (fun x => (g i x).1) (fun x => (g' i x).1) ∧
      SameFibers (fun x => (g i x).2) fun x => (g' i x).2) →
    (fun i => F i (g i)) ~[s] fun i => F i (g' i)

/-- One order puts both components into blocks. -/
theorem exists_rank_nested {f : ∀ i, Str (v i) → Str (m i) × Str (m i)} (hf : Small s f)
    (regular : ∀* i, NestedRegular (d i) (d' i) (f i)) : ∃ rank : ∀ i, Equiv.Perm (Str (v i)), HasThresholds s rank ∧
      (∀* i, ∀ w w', (f i w).1 = (f i w').1 ↔ num (rank i w) / d i = num (rank i w') / d i) ∧
      ∀* i, ∀ w w', (f i w).2 = (f i w').2 ↔ num (rank i w) / d' i = num (rank i w') / d' i := by
  obtain ⟨rank, hrank, sorted⟩ :=
    exists_rank (s := s) (key := fun i w => num (f i w).1 * 2 ^ m i + num (f i w).2) (by small)
  refine ⟨rank, hrank, regular.mono fun i h w w' => ?_, regular.mono fun i h w w' => ?_⟩
  · exact h.coarse.blocks_of_strings (fun w w' lt => sorted i w w' (mul_add_num_lt lt _ _)) w w'
  · have same (w w') : (f i w).2 = (f i w').2 ↔
        num (f i w).1 * 2 ^ m i + num (f i w).2 = num (f i w').1 * 2 ^ m i + num (f i w').2 :=
      ⟨fun e => by rw [e, h.nested w w' e], eq_of_mul_add_num_eq⟩
    exact (same w w').trans ((h.fine.congr same).blocks (sorted i) w w')

/-- The sort of both components goes unnoticed. -/
theorem near_sortedRows_pair {G : ∀ i, (Bool × Str (v i) → Option (Bool × Str (m i)) × Option (Bool × Str (m i))) → ℝ}
    (entries : BlindToSwaps s G)
    (values : ∀ t, Small s t → ∀ y y' z z' : ∀ i, Bool × Str (m i), (fun i => G i (t i)) ~[s]
      fun i => G i fun x => ((t i x).1.map (Equiv.swap (y i) (y' i)), (t i x).2.map (Equiv.swap (z i) (z' i))))
    {f : ∀ i, Str (v i) → Str (m i) × Str (m i)} (hf : Small s f) (vm : ∀* i, v i ≤ m i)
    (regular : ∀* i, NestedRegular (d i) (d' i) (f i)) :
    (fun i => G i fun x => (unsortedRows (fun w => (f i w).1) x, unsortedRows (fun w => (f i w).2) x)) ~[s]
      fun i => G i fun x => (sortedRows (m i) (d i) x, sortedRows (m i) (d' i) x) := by
  obtain ⟨rank, hrank, blocks, blocks'⟩ := exists_rank_nested hf regular
  refine (Near.chain (s := s) (m := fun i => 2 ^ v i) (fun i p => G i fun x =>
    (halfSorted (fun w => (f i w).1) (rank i) (d i) p x, halfSorted (fun w => (f i w).2) (rank i) (d' i) p x))
    (by small) fun p hp => ?_).congr (by simp) (by simp)
  have stage := small_halfSorted hf.fst hrank (regular.mono fun _ h => h.coarse) p
  have stage' := small_halfSorted hf.snd hrank (regular.mono fun _ h => h.fine) p
  obtain ⟨y, y', step⟩ := choose_two_families <| (vm.and (blocks.and hp)).mono fun i h =>
    halfSorted_succ (f := fun w => (f i w).1) h.1 h.2.1 h.2.2
  obtain ⟨z, z', step'⟩ := choose_two_families <| (vm.and (blocks'.and hp)).mono fun i h =>
    halfSorted_succ (f := fun w => (f i w).2) h.1 h.2.1 h.2.2
  have move := entries _ (stage.pair stage') (fun i => (false, (rank i).symm (bin (v i) (p i))))
    fun i => (true, bin (v i) (p i))
  refine (move.trans (values _ (by small) y y' z z')).trans (.of_eventuallyEq ?_)
  filter_upwards [step, step'] with i step step'
  simp only [step, step']

/-- **Lemma 11.2.** A nested pair of regular tables, repeated in many rows, reveals only how many bits each loses. -/
theorem near_of_nestedRegular [Attackers] [HasGenerator] {F : ∀ i, (Str (ℓ i) × Str (v i) →
      Option (Str (ℓ i) × Bool × Str (m i)) × Option (Str (ℓ i) × Bool × Str (m i))) → ℝ}
    (hF : Observer s F) (swaps : BlindToSwaps s F) (names : BlindToBothNames s F) (uℓ : u ≪ ℓ) (le : ℓ ≤ s)
    (vm : ∀* i, v i ≤ m i) {f f' : ∀ i, Str (v i) → Str (m i) × Str (m i)} (hf : Small s f) (hf' : Small s f')
    (regular : ∀* i, NestedRegular (d i) (d' i) (f i)) (regular' : ∀* i, NestedRegular (d i) (d' i) (f' i)) :
    (fun i => F i (bothInEveryRow (f i))) ~[u] fun i => F i (bothInEveryRow (f' i)) := by
  refine near_row_by_row uℓ le hF (fun _ => (none, none)) (by small) (by small) fun h z z₀ z₁ hh rows values => ?_
  have own (i x y) (e : (h i x).1 = some y) : y.1 = x.1 := by
    rcases values i x with e' | e' | e' <;> rw [e'] at e <;> cases e <;> rfl
  have own' (i x y) (e : (h i x).2 = some y) : y.1 = x.1 := by
    rcases values i x with e' | e' | e' <;> rw [e'] at e <;> cases e <;> rfl
  -- What the observer makes of the rows `z` and `z₀`.
  let G (i) (t : Bool × Str (v i) → Option (Bool × Str (m i)) × Option (Bool × Str (m i))) :=
    F i (withTwoRows (h i) (z i) (z₀ i) fun x => ((t x).1.map (z i, ·), (t x).2.map (z i, ·)))
  have entries : BlindToSwaps s G := fun t ht => swaps.twoRows hh (rows.mono fun _ h => h.distinct.1)
    (fun i x => ((t i x).1.map (z i, ·), (t i x).2.map (z i, ·))) (by small)
  have sort {f : ∀ i, Str (v i) → Str (m i) × Str (m i)} (hf : Small s f)
      (regular : ∀* i, NestedRegular (d i) (d' i) (f i)) :
      (fun i => F i (withRow (h i) (z i) fun w => bothInEveryRow (f i) (z i, w))) ~[s]
        fun i => G i fun x => (sortedRows (m i) (d i) x, sortedRows (m i) (d' i) x) := by
    refine .trans (.of_eventuallyEq (rows.mono fun i rows => congrArg (F i) ?_)) (near_sortedRows_pair entries
      (fun t ht a a' b b' => names _ _ (by small) (by small) (.of_forall fun i => ⟨?_, ?_⟩)) hf vm regular)
    · exact (withTwoRows_blank rows (t := fun x => ((unsortedRows (fun w => (f i w).1) x).map (z i, ·),
        (unsortedRows (fun w => (f i w).2) x).map (z i, ·))) fun _ => rfl).symm
    · simpa only [SameFibers, withTwoRows, apply_ite Prod.fst] using
        sameFibers_withTwoRows (own i) (z i) (z₀ i) (fun x => (t i x).1) (a i) (a' i)
    · simpa only [SameFibers, withTwoRows, apply_ite Prod.snd] using
        sameFibers_withTwoRows (own' i) (z i) (z₀ i) (fun x => (t i x).2) (b i) (b' i)
  exact ((sort hf regular).trans (sort hf' regular').symm).mono le

end LossyFunctions
