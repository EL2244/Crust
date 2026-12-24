import KeysThatCompose.Counting.RunningTime.Cars
import KeysThatCompose.Counting.RunningTime.Colors

/-!
# The counting derivation (Sections 8.2 and 9, Lemma 9.1)

> If `n - 3` of the marks are hidden by a key, then some mark is hidden even without one.

`Counting/SmallTheorem` proves this by divisibility. Here it is proved by the rules, so that the parties can run the
proof. As in the paper, we fix the key one letter at a time, and count with Shamir's thresholds.

* `Subgroups`, `Literals`: the three inferences about symmetries, by *refine*, *chain* and *conjugate*.
* `Thresholds`, `Recoloring`: the scheme "the true entries have at least `k` colors", and its one rule.
* `Tokens`, `Sums`: that rule takes `O(log n)` rounds.
* `Parking`: if there are more cars than spots, then some car reaches the end of the street.
* `Cars`: hidden marks are the cars, and the spots lie in the columns of the paper's Figure 3.
* `RunningTime`: the derivation is written down in polynomial time.

The inferences about symmetries are the paper's, but the bookkeeping is not. The paper counts spots and cars in
separate thresholds. Here every line is a single threshold, which counts both. There are `20 n⁵` entries to treat, so
the number of rounds is `O(n⁵ log n)`, as in the paper. The lines are longer than the paper's, and we show only that
their size is polynomial. Where the paper keeps the first `2 n` blocks that a mark changes, we keep the whole tuple and
give no cars to the blocks that it does not change.
-/

noncomputable section
namespace KeysThatCompose.Counting
open Complexity Cryptography Derivations Filter Finset

/-- A field with a color for each spot and each car. -/
abbrev Colors (n : ℕ) : Type := Color (spots n + cars n)

/-- The tokens of all conjunctions of two entries. -/
abbrev Tokens (n : ℕ) : Type := Token (Entry n × Entry n) (Colors n)

/-- The number of rounds that it takes to add up the outputs of all gates. -/
def depth (n : ℕ) : ℕ := bitLength (Fintype.card ((Tokens n × Colors n) × Option (Fin n)))

/-- The shares of every line: each token is kept in several parts while sums are being formed. -/
abbrev Share (n : ℕ) : Type := Tokens n × Fin (2 ^ depth n)

abbrev Gate (n : ℕ) : Type := (Tokens n × Colors n) × Fin (2 ^ depth n)

/-- Each entry takes three wide rounds, and each of those takes `depth n + 1` ordinary ones. -/
def rounds (n : ℕ) : ℕ := (depth n + 1) * (3 * (cars n * n * n))

section
variable {n : ℕ} {X : Type} [MulAction (Key n) X] (w : Tuple n X)

/-- The derivation for Bob's tuple `w`. -/
def derivation : Derivation (Share n) (Gate n) (Summary (Colors n)) (Triple (Tuple n (Key n))) (Triple (Tuple n X))
    (Option (Fin n)) :=
  ((street w).wide (palette (spots n + cars n)) (thrice w)).narrow (depth n)

/-- **Every line follows from the one before,** for every action and every tuple. -/
theorem valid_derivation : (derivation w).Valid (thrice w) (rounds n) :=
  WideDerivation.valid_narrow ((valid_street w).masks_wide _) ((valid_street w).round_wide _)
    (lt_two_pow_bitLength _).le _

/-! ## The first line says that `n - 3` marks are hidden -/

/-- The entry whose literal labels a share of the first line. -/
def entryOf (v : Share n) : Entry n := member v.1.2.2 v.1.1

/-- The mark that a share of the first line claims to be hidden, if it belongs to a car at the start of the street. -/
def coordinate (v : Share n) : Option (Coordinate n) :=
  let (_, i, j, q) := entryOf v
  if j.val = 2 ∧ q = j then some i else none

theorem line_zero : (derivation w).line 0 =
    spread (depth n) 1 (((street w).wide (palette (spots n + cars n)) (thrice w)).line 0) :=
  WideDerivation.line_narrow_mul _ 0

/-- Such a share is labeled by the literal "a key hides mark `i`", which is the paper's `G₃(i)`. -/
theorem label_first {v : Share n} {i : Coordinate n} (h : coordinate v = some i) :
    ((derivation w).line 0).label v = (Literal.of (hiders i) 1 (mark i)).lift := by
  have label : ((derivation w).line 0).label v = (street w).literal (entryOf v) := by
    rw [line_zero, (street w).line_wide _ 0]
    rfl
  rw [label]
  unfold coordinate at h
  generalize entryOf v = entry at h
  obtain ⟨b, i', j, q⟩ := entry
  obtain ⟨⟨start, rfl⟩, rfl⟩ : (j.val = 2 ∧ q = j) ∧ i' = i := by simpa using h
  have letters : fixing (Iic q) = fixing ∅ := congrArg (fixingSubgroup (Key n)) (Set.ext fun p => by grind)
  simp only [street, symmetry_self, hiders, markGroup, letters]

/-- **Any `n - 3` marks make the first line true,** among those that change their block. -/
theorem first_true (large : 4 ≤ n) {S : Finset (Coordinate n)} (hS : S ⊆ changed w) (many : n - 3 ≤ #S) :
    ∃ c, (1, c) ∈ ((derivation w).line 0).scheme ∧ ∀ v, c v ≠ 0 → ∃ i ∈ S, coordinate v = some i := by
  let start : Fin n := ⟨2, by omega⟩
  let T : Finset (Entry n) := univ ×ˢ S ×ˢ {(start, start)}
  have members {e : Entry n} (he : e ∈ T) : ∃ b, ∃ i ∈ S, e = (b, i, start, start) := by
    obtain ⟨b, i, place⟩ := e
    obtain ⟨hi, rfl⟩ : i ∈ S ∧ place = (start, start) := by
      simpa only [T, mem_product, mem_univ, true_and, mem_singleton] using he
    exact ⟨b, i, hi, rfl⟩
  have color (b : Fin (n ^ 2)) {i} (hi : i ∈ S) :
      (street w).before (b, i, start, start) = spots n + 1 + (b * (20 * n) + i) :=
    ite_eq_left ⟨hS hi, .inl ⟨le_rfl, rfl⟩⟩
  have crowded : spots n < #T := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' large
    simp only [T, card_product, card_univ, Fintype.card_fin, card_singleton, mul_one, spots, Nat.add_sub_cancel]
    exact lt_of_lt_of_le (by linarith) (Nat.mul_le_mul_left _ (show m + 1 ≤ #S by omega))
  obtain ⟨c, mem, support⟩ := (valid_street w).first_wide (palette _) T
    (fun e he => by obtain ⟨b, i, hi, rfl⟩ := members he; rw [color b hi]; omega)
    (fun e he e' he' same => by
      obtain ⟨b, i, hi, rfl⟩ := members he
      obtain ⟨b', i', hi', rfl⟩ := members he'
      rw [color b hi, color b' hi', Nat.add_left_cancel_iff, digits_eq_iff i.2 i'.2] at same
      rw [Fin.ext same.1, Fin.ext same.2]) crowded
  refine ⟨fun v => c v.1, by rwa [line_zero, mem_spread_one], fun v hv => ?_⟩
  obtain ⟨b, i, hi, eq⟩ := members (support v.1 hv)
  exact ⟨i, hi, by simp [coordinate, entryOf, eq, start]⟩

/-! ## The last line says that some mark is hidden without a key -/

/-- **The last line is visibly false.** -/
theorem reveals_derivation (large : 4 ≤ n) (full : Full w) : (derivation w).Reveals (thrice w) (rounds n) where
  first := (first_true w large subset_rfl (le_trans (by omega) full)).imp fun _ h => h.1
  read := WideDerivation.read_narrow ((street w).read_wide _ rank_lt look_street)

end

/-! ## Length and running time -/

section
variable {α : Type} {e : α → Tree} {n : α → ℕ}

theorem ppalette_colors (hn : PTime e n) : PPalette e fun a => palette (spots (n a) + cars (n a)) :=
  ppalette.pull _ (show PTime e fun a => spots (n a) + cars (n a) by unfold spots cars; ptime)

@[ptime] theorem listed_colors (hn : PTime e n) : Listed e fun a => Color (spots (n a) + cars (n a)) :=
  (ppalette_colors hn).listed

@[ptime] theorem padd_colors (hn : PTime e n) : PAdd e fun a => Color (spots (n a) + cars (n a)) :=
  (ppalette_colors hn).field.add

@[ptime] theorem ptime_depth (hn : PTime e n) : PTime e fun a => depth (n a) := by
  unfold depth
  ptime

theorem ptime_parts (hn : PTime e n) : PTime e fun a => 2 ^ depth (n a) := ptime_two_pow_bitLength (by ptime)

theorem listed_share (hn : PTime e n) : Listed e fun a => Share (n a) := .prod (by ptime) (.fin (ptime_parts hn))

theorem listed_gate (hn : PTime e n) : Listed e fun a => Gate (n a) := .prod (by ptime) (.fin (ptime_parts hn))

@[ptime] theorem ptime_rounds (hn : PTime e n) : PTime e fun a => rounds (n a) := by
  unfold rounds cars
  ptime

@[ptime] theorem ptime_coordinate {v : ∀ a, Share (n a)} (hv : PTime e v) : PTime e fun a => coordinate (v a) := by
  dsimp only [coordinate, entryOf, member]
  ptime

/-- **The derivation is written down in polynomial time.** -/
theorem pderivation {X : α → Type} [∀ a, Coded (X a)] [∀ a, MulAction (Key (n a)) (X a)] {w : ∀ a, Tuple (n a) (X a)}
    (hX : PAction e (fun a => Key (n a)) X) (hn : PTime e n) (hw : PTime e w) :
    PDerivation e fun a => derivation (w a) :=
  (pstreet hX hn hw).derivation (by ptime) (by ptime) (by ptime) (by ptime) (ppalette_colors hn) (by ptime)
    (ptime_depth hn) (ptime_parts hn)

end

/-- **The derivation is short:** it has `O(n⁵ log n)` rounds. -/
theorem rounds_le : ∃ K, ∀ᶠ n in atTop, rounds n ≤ K * n ^ 5 * Nat.log 2 n := by
  obtain ⟨c, parts⟩ := Shared.polyBounded_iff_eventually.1 (polyBounded_of_pbound (ptime_parts PTime.self).pbound)
  refine ⟨60 * (2 * c + 1), ?_⟩
  filter_upwards [parts, eventually_ge_atTop 2] with n parts large
  have pos : 0 < Nat.log 2 n := Nat.log_pos Nat.one_lt_two large
  have shallow : depth n ≤ (Nat.log 2 n + 1) * c := (Nat.pow_le_pow_iff_right Nat.one_lt_two).1 <|
    parts.trans ((Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self Nat.one_lt_two n).le c).trans_eq (pow_mul ..).symm)
  calc rounds n ≤ (2 * c + 1) * Nat.log 2 n * (3 * (cars n * n * n)) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = 60 * (2 * c + 1) * n ^ 5 * Nat.log 2 n := by unfold cars; ring

end KeysThatCompose.Counting
