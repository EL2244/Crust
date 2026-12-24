import LossyFunctions.Sorting.Sort
import LossyFunctions.Sorting.BlankRows
import LossyFunctions.Sorting.Scrambled

/-!
# A regular circuit reveals only how many bits it loses

Theorem 7.4. In each row in turn, one regular table is sorted into the blank row, and the sort of the other is run
backwards.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

section
variable {Z W Y V : Type} [DecidableEq Z]

/-- The paper's `f̂`: a copy of `f` in every row, each with values of its own. The blank and the labels stay unused. -/
def inEveryRow (f : W → V) (x : Z × W) : Option (Z × Bool × V) := some (x.1, false, f x.2)

/-- The table `h` with the two rows of `t` in the rows `z` and `z'`. -/
def withTwoRows (h : Z × W → Y) (z z' : Z) (t : Bool × W → Y) (x : Z × W) : Y :=
  if x.1 = z then t (false, x.2) else if x.1 = z' then t (true, x.2) else h x

/-- A swap of two values that belong to row `z` does not affect the other rows. -/
theorem sameFibers_withTwoRows [DecidableEq V] {h : Z × W → Option (Z × V)} (own : ∀ x y, h x = some y → y.1 = x.1)
    (z z' : Z) (t : Bool × W → Option V) (y y' : V) : SameFibers (withTwoRows h z z' fun x => (t x).map (z, ·))
      (withTwoRows h z z' fun x => ((t x).map (Equiv.swap y y')).map (z, ·)) := by
  have inside (o : Option V) :
      (o.map (Equiv.swap y y')).map (z, ·) = (o.map (z, ·)).map (Equiv.swap (z, y) (z, y')) := by
    cases o with
    | none => rfl
    | some a => exact congrArg some ((Prod.mk_right_injective z).map_swap y y' a)
  have all (x) : withTwoRows h z z' (fun x => ((t x).map (Equiv.swap y y')).map (z, ·)) x =
      (withTwoRows h z z' (fun x => (t x).map (z, ·)) x).map (Equiv.swap (z, y) (z, y')) := by
    simp only [withTwoRows, inside]
    split_ifs with upper lower
    · rfl
    · rfl
    cases e : h x with
    | none => rfl
    | some a =>
      have ne (b) : a ≠ (z, b) := fun e' => upper (by rw [← own x a e, e'])
      rw [Option.map_some, Equiv.swap_apply_of_ne_of_ne (ne _) (ne _)]
  intro x x'
  rw [all, all, (Option.map_injective (Equiv.injective _)).eq_iff]

/-- A swap within the two rows is a swap in the whole table. -/
theorem withTwoRows_swap [DecidableEq W] (h : Z × W → Y) {z z' : Z} (ne : z ≠ z') (t : Bool × W → Y) (a b : Bool × W)
    (x : Z × W) : withTwoRows h z z' t (Equiv.swap (cond a.1 z' z, a.2) (cond b.1 z' z, b.2) x) =
      withTwoRows h z z' (fun x => t (Equiv.swap a b x)) x := by
  let place (a : Bool × W) := (cond a.1 z' z, a.2)
  have inj : Injective place := by rintro ⟨_ | _, _⟩ ⟨_ | _, _⟩ <;> simp [place, ne, ne.symm]
  have read (t : Bool × W → Y) (c) : withTwoRows h z z' t (place c) = t c := by
    rcases c with ⟨_ | _, _⟩ <;> simp [place, withTwoRows, ne.symm]
  change withTwoRows h z z' t (Equiv.swap (place a) (place b) x) = _
  by_cases inside : ∃ c, x = place c
  · obtain ⟨c, rfl⟩ := inside
    rw [← inj.map_swap, read, read]
  have upper : x.1 ≠ z := fun e => inside ⟨(false, x.2), Prod.ext e rfl⟩
  have lower : x.1 ≠ z' := fun e => inside ⟨(true, x.2), Prod.ext e rfl⟩
  rw [Equiv.swap_apply_of_ne_of_ne (fun e => inside ⟨a, e⟩) fun e => inside ⟨b, e⟩]
  simp [withTwoRows, upper, lower]

theorem withTwoRows_blank {h : Z × W → Y} {blank : Y} {z z₀ z₁ : Z} (rows : TwoBlankRows h blank z z₀ z₁)
    {t : Bool × W → Y} (lower : ∀ w, t (true, w) = blank) :
    withTwoRows h z z₀ t = withRow h z fun w => t (false, w) := by
  funext ⟨z', w⟩
  simp only [withTwoRows, withRow]
  split_ifs with upper second
  exacts [rfl, by rw [lower, second, rows.first], rfl]

end

variable [Regime] {u ℓ s : Scale} {v m d : Index → ℕ}

/-- With the other rows fixed, two rows form a table in which swaps go unnoticed. -/
theorem BlindToSwaps.twoRows {Y : Index → Type} [∀ i, Bits (Y i)] {F : ∀ i, (Str (ℓ i) × Str (v i) → Y i) → ℝ}
    (hF : BlindToSwaps s F) {h : ∀ i, Str (ℓ i) × Str (v i) → Y i} (hh : Small s h) {z z' : ∀ i, Str (ℓ i)}
    (ne : ∀* i, z i ≠ z' i) : BlindToSwaps s fun i t => F i (withTwoRows (h i) (z i) (z' i) t) :=
  fun t ht a b => (hF (fun i => withTwoRows (h i) (z i) (z' i) (t i)) (by small)
    (fun i => (cond (a i).1 (z' i) (z i), (a i).2)) fun i => (cond (b i).1 (z' i) (z i), (b i).2)).trans
      (.of_eventuallyEq (ne.mono fun i ne => congrArg (F i) (funext (withTwoRows_swap (h i) ne (t i) (a i) (b i)))))

variable [Attackers] {F : ∀ i, (Str (ℓ i) × Str (v i) → Option (Str (ℓ i) × Bool × Str (m i))) → ℝ}

/-- Inside a table `h` whose rows have values of their own, the copy of `f` in row `z` can be sorted into the blank row
`z₀`. The result does not depend on `f`. -/
theorem Blind.sort_row (hF : Blind s F) {h : ∀ i, Str (ℓ i) × Str (v i) → Option (Str (ℓ i) × Bool × Str (m i))}
    (hh : Small s h) (own : ∀ i x y, h i x = some y → y.1 = x.1) {z z₀ z₁ : ∀ i, Str (ℓ i)}
    (rows : ∀* i, TwoBlankRows (h i) none (z i) (z₀ i) (z₁ i)) (vm : ∀* i, v i ≤ m i)
    {f : ∀ i, Str (v i) → Str (m i)} (hf : Small s f) (regular : ∀* i, Regular (d i) (f i)) :
    (fun i => F i (withRow (h i) (z i) fun w => inEveryRow (f i) (z i, w))) ~[s]
      fun i => F i (withTwoRows (h i) (z i) (z₀ i) fun x => (sortedRows (m i) (d i) x).map (z i, ·)) := by
  let G (i) (t : TwoRows (v i) (m i)) := F i (withTwoRows (h i) (z i) (z₀ i) fun x => (t x).map (z i, ·))
  have entries : BlindToSwaps s G := fun t ht =>
    hF.swaps.twoRows hh (rows.mono fun _ h => h.distinct.1) (fun i x => (t i x).map (z i, ·)) (by small)
  have sort := near_sortedRows entries (fun t ht y y' => hF.names _ _ (by small) (by small)
    (.of_forall fun i => sameFibers_withTwoRows (own i) (z i) (z₀ i) (t i) (y i) (y' i))) hf vm regular
  refine .trans (.of_eventuallyEq (rows.mono fun i rows => congrArg (F i) ?_)) sort
  exact (withTwoRows_blank rows (t := fun x => (unsortedRows (f i) x).map (z i, ·)) fun _ => rfl).symm

/-- **Theorem 7.4.** An observer that is blind to swaps and names cannot tell two small `d`-to-one tables apart, once
each is repeated in many rows. -/
theorem Blind.near_of_regular [HasGenerator] (hF : Blind s F) (uℓ : u ≪ ℓ) (le : ℓ ≤ s) (vm : ∀* i, v i ≤ m i)
    {f f' : ∀ i, Str (v i) → Str (m i)} (hf : Small s f) (hf' : Small s f')
    (regular : ∀* i, Regular (d i) (f i)) (regular' : ∀* i, Regular (d i) (f' i)) :
    (fun i => F i (inEveryRow (f i))) ~[u] fun i => F i (inEveryRow (f' i)) := by
  refine near_row_by_row uℓ le hF.observer (fun _ => none) (by small) (by small) fun h z z₀ z₁ hh rows values => ?_
  have own (i x y) (e : h i x = some y) : y.1 = x.1 := by
    rcases values i x with e' | e' | e' <;> cases e.symm.trans e' <;> rfl
  exact ((hF.sort_row hh own rows vm hf regular).trans (hF.sort_row hh own rows vm hf' regular').symm).mono le

end LossyFunctions
