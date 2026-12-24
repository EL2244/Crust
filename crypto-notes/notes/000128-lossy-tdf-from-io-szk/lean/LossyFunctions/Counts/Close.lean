import LossyFunctions.Counts.Correct
import LossyFunctions.Sorting.BlankRows

/-!
# Tables with nearly the same distribution in each row

Theorem 8.3. A row of one table is moved into a blank row value by value, where it takes the arrangement of the other
table, and each count is corrected on the way. The error of a move is small enough to add up over all values, while a
correction can only be made `2 ^ poly(ℓ)` times. No value is renamed, so the output permutation is not needed.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

/-- Two distributions differ at no more than `M` values, and by at most `ε` at each. -/
def FewSmallDifferences {α : Type} (M : ℕ) (ε : ℝ) (μ ν : Law α) : Prop :=
  (∀ y, |μ.mass y - ν.mass y| ≤ ε) ∧ ∃ S : Finset α, S.card ≤ M ∧ ∀ y ∉ S, μ.mass y = ν.mass y

theorem FewSmallDifferences.refl {α : Type} {M : ℕ} {ε : ℝ} (h : 0 ≤ ε) (μ : Law α) : FewSmallDifferences M ε μ μ :=
  ⟨by simp [h], ∅, by simp⟩

/-! ## Moving one row into another -/

section
variable {Z W Y : Type} {key : Y → ℕ} {v θ : ℕ}

/-- The entries at which row `z`, if it holds `r`, has the value with the number `θ`. -/
def occurrences (key : Y → ℕ) (z : Z) (r : W → Y) (θ : ℕ) (x : Z × W) : Prop := x.1 = z ∧ key (r x.2) = θ

theorem ncard_occurrences (z : Z) (r : W → Y) : {x | occurrences key z r θ x}.ncard = {w | key (r w) = θ}.ncard :=
  (Set.ncard_prod (s := {z}) (t := {w | key (r w) = θ})).trans (by simp)

/-- Close probabilities are close counts. -/
theorem abs_ncard_sub_le (z z' : Z) {r r' : Str v → Y} {ε : ℝ} (inj : Injective key) (nonneg : 0 ≤ ε)
    (h : ∀ y, key y = θ → |(law r).mass y - (law r').mass y| ≤ ε) :
    |({x | occurrences key z r θ x}.ncard : ℝ) - {x | occurrences key z' r' θ x}.ncard| ≤ 2 ^ v * ε := by
  rw [ncard_occurrences, ncard_occurrences]
  by_cases occurs : ∃ y, key y = θ
  · obtain ⟨y, rfl⟩ := occurs
    have := h y rfl
    rw [Law.mass_def, Law.mass_def, pr_law, pr_law, pr_eq_ncard, pr_eq_ncard, ← sub_div, abs_div,
      abs_of_pos (a := (2 : ℝ) ^ v) (by positivity), div_le_iff₀' (by positivity)] at this
    simpa only [inj.eq_iff] using this
  · simp only [not_exists.1 occurs, sub_self, abs_zero]
    positivity

variable [DecidableEq Z] {h : Z × W → Y} {blank y : Y} {z z₀ z₁ : Z} {r r' : W → Y}

/-- Row `z` holds the values of `r` from the threshold `θ` on, and row `z₀` holds the values of `r'` below `θ'`. -/
def halfMoved (key : Y → ℕ) (h : Z × W → Y) (blank : Y) (z z₀ : Z) (r r' : W → Y) (θ θ' : ℕ) (x : Z × W) : Y :=
  if x.1 = z then (if key (r x.2) < θ then blank else r x.2)
  else if x.1 = z₀ then (if key (r' x.2) < θ' then r' x.2 else blank)
  else h x

theorem halfMoved_zero (rows : TwoBlankRows h blank z z₀ z₁) : halfMoved key h blank z z₀ r r' 0 0 = withRow h z r :=
  funext fun ⟨z', w⟩ => by by_cases lower : z' = z₀ <;> simp [halfMoved, withRow, lower, rows.first]

theorem halfMoved_all (bound : ∀ y, key y < θ) :
    halfMoved key h blank z z₀ r r' θ θ = withRow (withRow h z₀ r') z fun _ => blank :=
  funext fun x => by simp [halfMoved, withRow, bound]

/-- Before and after a step, the tables differ only in where they hold the value `y` with the number `θ`. -/
theorem halfMoved_succ (ne : z ≠ z₀) (hy : ∀ y', key y' = θ → y' = y) :
    withValue (halfMoved key h blank z z₀ r r' (θ + 1) θ) y (occurrences key z r θ) =
      halfMoved key h blank z z₀ r r' θ θ ∧
    withValue (halfMoved key h blank z z₀ r r' (θ + 1) θ) y (occurrences key z₀ r' θ) =
      halfMoved key h blank z z₀ r r' (θ + 1) (θ + 1) := by
  constructor <;>
  · funext x
    simp only [withValue, halfMoved]
    grind [occurrences]

end

/-! ## The hybrids -/

variable [Regime] {u ℓ t s : Scale} {v m M : Index → ℕ}

/-- A long chain of steps with tiny errors may contain a few steps with larger ones. -/
theorem Near.chain_except (H : Index → ℕ → ℝ) (hm : Exp s m) (le : ℓ ≤ s) (E : Index → Finset ℕ)
    (few : Exp ℓ fun i => (E i).card) (step : ∀ j : Index → ℕ, ((fun i => H i (j i)) ~[ℓ] fun i => H i (j i + 1)) ∧
      ((∀* i, j i ∉ E i) → (fun i => H i (j i)) ~[s] fun i => H i (j i + 1))) :
    (fun i => H i 0) ~[ℓ] fun i => H i (m i) := by
  have exceptional := Near.sum (S := fun i => (Finset.range (m i)).filter (· ∈ E i)) (φ := H)
    (ψ := fun i j => H i (j + 1))
    (few.of_le (.of_forall fun i => Finset.card_le_card fun j h => (Finset.mem_filter.1 h).2)) fun j _ => (step j).1
  have usual := Near.sum (S := fun i => (Finset.range (m i)).filter (· ∉ E i)) (φ := H) (ψ := fun i j => H i (j + 1))
    (hm.of_le (.of_forall fun i => (Finset.card_filter_le _ _).trans (Finset.card_range _).le))
    fun j h => (step j).2 (h.mono fun _ h => (Finset.mem_filter.1 h).2)
  refine (exceptional.add (usual.mono le)).of_sub_eq (.of_forall fun i => ?_)
  rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_filter_add_sum_filter_not, ← Finset.sum_sub_distrib,
    Finset.sum_range_sub']

variable [Attackers] [HasGenerator] {Y : Index → Type} [∀ i, Bits (Y i)] [∀ i, Data (Y i)]
  {F : ∀ i, (Str (ℓ i) × Str (v i) → Y i) → ℝ}

/-- The row `r` can be moved into the blank row `z₀`, where it arrives as `r'`. Counts are corrected in row `z₁`. -/
theorem near_moved (hF : Observer s F) (swaps : BlindToSwaps s F) (ℓt : ℓ ≪ t) (le : t ≤ s) (tv : ∀* i, t i ≤ v i)
    {h : ∀ i, Str (ℓ i) × Str (v i) → Y i} (hh : Small s h) {blank : ∀ i, Y i} {z z₀ z₁ : ∀ i, Str (ℓ i)}
    (rows : ∀* i, TwoBlankRows (h i) (blank i) (z i) (z₀ i) (z₁ i))
    (r r' : ∀ i, Str (v i) → Y i) (hr : Small s r) (hr' : Small s r')
    (hM : Exp ℓ M) (close : ∀* i, FewSmallDifferences (M i) (1 / 2 ^ t i) (law (r i)) (law (r' i))) :
    (fun i => F i (withRow (h i) (z i) (r i))) ~[ℓ]
      fun i => F i (withRow (withRow (h i) (z₀ i) (r' i)) (z i) fun _ => blank i) := by
  obtain ⟨key, hkey, inj, bound⟩ := hh.cod.exists_key
  have exceptions := close.mono fun _ h => h.2
  obtain ⟨S, hS⟩ := Filter.skolem.1 exceptions
  let stage (i) := halfMoved (key i) (h i) (blank i) (z i) (z₀ i) (r i) (r' i)
  refine (Near.chain_except (s := s) (m := fun i => 2 ^ len (Y i)) (fun i θ => F i (stage i θ θ)) (by small) (by small)
    (fun i => (S i).image (key i)) (hM.of_le (hS.mono fun i h => Finset.card_image_le.trans h.1)) fun θ => ?_).of_sub_eq
    (rows.mono fun i rows => by simp only [stage, halfMoved_zero rows, halfMoved_all (bound i)])
  -- One step takes the value `y` from the entries `A` in row `z` to the entries `B` in row `z₀`.
  obtain ⟨y, hy⟩ : ∃ y : ∀ i, Y i, ∀ i y', key i y' = θ i → y' = y i :=
    ⟨fun i => invFun (key i) (θ i), fun i y' e => by simp only [← e, leftInverse_invFun (inj i) y']⟩
  let rest (i) := halfMoved (key i) (h i) (blank i) (z i) (z₀ i) (r i) (r' i) (θ i + 1) (θ i)
  let A (i) := occurrences (key i) (z i) (r i) (θ i)
  let B (i) := occurrences (key i) (z₀ i) (r' i) (θ i)
  obtain ⟨hrest, hA, hB⟩ : Small s rest ∧ Small s A ∧ Small s B := ⟨by small, by small, by small⟩
  have ends : ∀* i, withValue (rest i) (y i) (A i) = stage i (θ i) (θ i) ∧
      withValue (rest i) (y i) (B i) = stage i (θ i + 1) (θ i + 1) :=
    rows.mono fun i rows => halfMoved_succ rows.distinct.1 (hy i)
  have free : ∀* i, ∀ x, A i x ∨ B i x → rest i x = blank i ∧ x.1 ≠ z₁ i := by
    filter_upwards [rows] with i rows
    obtain ⟨ne, ne', ne''⟩ := rows.distinct
    rintro x (⟨row, value⟩ | ⟨row, value⟩) <;> simp [rest, halfMoved, row, value, ne.symm, ne', ne'']
  constructor
  · -- The two counts are always close.
    refine (near_of_close_count hF swaps ℓt le tv hrest y blank z₁ (rows.mono fun i rows w => ?_) hA hB free
      (close.mono fun i close => ?_)).of_sub_eq (ends.mono fun i e => by rw [e.1, e.2])
    · simp [rest, halfMoved, rows.distinct.2.1.symm, rows.distinct.2.2.symm, rows.second]
    · exact (abs_ncard_sub_le _ _ (inj i) (by positivity) fun y _ => close.1 y).trans_eq (mul_one_div _ _)
  · -- For all but `M` values they are equal.
    refine fun usual => (swaps.near_of_same_count hrest y blank hA hB (free.mono fun i h x hx => (h x hx).1)
      ?_).of_sub_eq (ends.mono fun i e => by rw [e.1, e.2])
    filter_upwards [usual, hS] with i usual hS
    have same (y) (e : key i y = θ i) : |(law (r i)).mass y - (law (r' i)).mass y| ≤ 0 := by
      rw [hS.2 y fun mem => usual (e ▸ Finset.mem_image_of_mem _ mem), sub_self, abs_zero]
    simpa [sub_eq_zero] using abs_ncard_sub_le (z i) (z₀ i) (inj i) le_rfl same

/-- **Theorem 8.3.** An observer that is blind to swaps cannot tell two small tables apart if, in every row, their
distributions differ at no more than `2 ^ poly(ℓ)` values, and by at most `2 ^ (-t)` at each. -/
theorem near_of_close_rows (hF : Observer s F) (swaps : BlindToSwaps s F) (uℓ : u ≪ ℓ) (ℓt : ℓ ≪ t) (le : t ≤ s)
    (tv : ∀* i, t i ≤ v i) {g g' : ∀ i, Str (ℓ i) × Str (v i) → Y i} (hg : Small s g) (hg' : Small s g') (hM : Exp ℓ M)
    (close : ∀* i, ∀ z, FewSmallDifferences (M i) (1 / 2 ^ t i) (law fun w => g i (z, w)) (law fun w => g' i (z, w))) :
    (fun i => F i (g i)) ~[u] fun i => F i (g' i) :=
  near_row_by_row uℓ (ℓt.trans_le le).le hF (fun _ => Classical.arbitrary _) hg hg' fun _ z _ _ hh rows _ =>
    (near_moved hF swaps ℓt le tv hh rows (fun i w => g i (z i, w)) (fun i w => g' i (z i, w)) (by small) (by small) hM
      (close.mono fun i h => h (z i))).trans
    (near_moved hF swaps ℓt le tv hh rows (fun i w => g' i (z i, w)) (fun i w => g' i (z i, w)) (by small) (by small) hM
      (.of_forall fun _ => .refl (by positivity) _)).symm

/-- The case in which no count needs correcting. -/
theorem near_of_same_rows (hF : Observer s F) (swaps : BlindToSwaps s F) (uℓ : u ≪ ℓ) (ℓt : ℓ ≪ t) (le : t ≤ s)
    (tv : ∀* i, t i ≤ v i) {g g' : ∀ i, Str (ℓ i) × Str (v i) → Y i} (hg : Small s g) (hg' : Small s g')
    (same : ∀* i, ∀ z, (law fun w => g i (z, w)) = law fun w => g' i (z, w)) :
    (fun i => F i (g i)) ~[u] fun i => F i (g' i) :=
  near_of_close_rows hF swaps uℓ ℓt le tv hg hg' (.const 0) (same.mono fun i h z => h z ▸ .refl (by positivity) _)

end LossyFunctions
