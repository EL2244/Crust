import Shared.Complexity.Boolean.Counting
import Shared.Sanity.CircuitSize

/-!
# Tests of the circuit classes

These theorems test `atLength`, `SIZE`, `io`, `PPoly`, `NC`, `AC0`, `AC0Mod` and `TC0`. They place parity and majority, show that the
classes are non-uniform, and say at which lengths a bound holds.
-/

noncomputable section

namespace Complexity.Sanity.CircuitClasses

open Filter Finset CircuitSize

/-- The language of a family of functions has these functions at its lengths. -/
theorem atLength_ofFamily (f : ∀ n, (Fin n → Bool) → Bool) (n : ℕ) : atLength (Lang.ofFamily f) n = f n := by
  funext x
  have key (l : List Bool) (m : ℕ) (y : Fin m → Bool) (e : l = List.ofFn y) : f l.length l.get = f m y := by
    obtain rfl : m = l.length := by simp [e]
    rw [← List.ofFn_injective ((List.ofFn_get l).trans e)]
  simp [atLength, Lang.ofFamily, key _ n x rfl]

/-- Parity is in `SIZE s` exactly if `s n ≥ n - 1` for all large `n`. -/
theorem parity_mem_SIZE_iff {s : ℕ → ℕ} : PARITY ∈ SIZE s ↔ ∀ᶠ n in atTop, n ≤ s n + 1 := by
  simp [SIZE, atLength_PARITY, inSize_parity_iff]

/-- The classes are non-uniform: a language that depends only on the length, decidable or not, takes no gates. -/
theorem length_only (A : Set ℕ) : let L : Lang := {x | x.length ∈ A}
    L ∈ SIZE (fun _ => 0) ∧ L ∈ NC 0 ∧ L ∈ AC0 := by
  classical
  have const (B s d n) : InSizeDepth B (atLength {x | x.length ∈ A} n) s d :=
    (InSizeDepth.const (decide (n ∈ A))).congr fun x => by simp [atLength]
  exact ⟨.of_forall fun n => (const _ _ 0 n).size, ⟨0, .of_forall (const _ _ _)⟩, ⟨0, 0, .of_forall (const _ _ _)⟩⟩

/-- `io (SIZE s)` asks for the bound at infinitely many lengths. -/
theorem mem_io_SIZE_iff {L : Lang} {s : ℕ → ℕ} :
    L ∈ io (SIZE s) ↔ ∃ᶠ n in atTop, InSize .binary (atLength L n) (s n) := by
  constructor
  · rintro ⟨L', small, same⟩
    exact (same.and_eventually small).mono fun n h => h.1 ▸ h.2
  · intro h
    let good (n : ℕ) : Prop := InSize .binary (atLength L n) (s n)
    have same (n) (h : good n) : atLength L n = atLength {x | x ∈ L ∧ good x.length} n := funext fun x => by simp [atLength, h]
    refine ⟨{x | x ∈ L ∧ good x.length}, .of_forall fun n => ?_, h.mono same⟩
    by_cases h : good n
    · exact same n h ▸ h
    · exact (InSize.const false).congr fun x => by simp [atLength, h]

/-- The language of the codes of any set is easy at infinitely many lengths, since codes have odd length. -/
theorem language_mem_io {α : Type} [Coded α] (A : Set α) (s : ℕ → ℕ) : language A ∈ io (SIZE s) := by
  have odd (t : Tree) : t.word.length % 2 = 1 := by
    induction t with
    | nil => rfl
    | node l r hl hr => simp only [Tree.word, List.length_cons, List.length_append]; omega
  refine mem_io_SIZE_iff.2 (frequently_atTop.2 fun n => ⟨2 * n, by omega, (InSize.const false).congr fun x => ?_⟩)
  refine @decide_eq_false _ (_) fun ⟨a, _, e⟩ => ?_
  have := odd (enc a)
  rw [show (enc a).word = List.ofFn x from e, List.length_ofFn] at this
  omega

/-- Some language needs `2 ^ n / (2 n)` gates at all large lengths, and is not in `P/poly`. -/
theorem exists_notMem_PPoly : ∃ L, L ∉ io (SIZE fun n => 2 ^ n / (2 * n)) ∧ L ∉ PPoly := by
  have hard (n : ℕ) : ∃ f : (Fin n → Bool) → Bool, 8 ≤ n → ¬InSize .binary f (2 ^ n / (2 * n)) := by
    by_cases h : 8 ≤ n
    · simpa [h] using exists_hard_function (ι := Fin n) (by simpa using h)
    · exact ⟨fun _ => false, fun h' => absurd h' h⟩
  choose f hf using hard
  refine ⟨Lang.ofFamily f, fun h => ?_, fun ⟨c, h⟩ => ?_⟩
  · obtain ⟨n, h, large⟩ := ((mem_io_SIZE_iff.1 h).and_eventually (eventually_ge_atTop 8)).exists
    exact hf n large (atLength_ofFamily f n ▸ h)
  · have small := (tendsto_pow_const_div_const_pow_of_one_lt (c + 1) one_lt_two).eventually (gt_mem_nhds one_half_pos)
    obtain ⟨n, h, large, small⟩ := (Eventually.and h ((eventually_ge_atTop 8).and small)).exists
    refine hf n large ((atLength_ofFamily f n ▸ h).mono ((Nat.le_div_iff_mul_le (by omega)).2 ?_))
    rw [div_lt_iff₀ (by positivity)] at small
    exact_mod_cast (by rw [pow_succ] at small; linarith : (n : ℝ) ^ c * (2 * n) ≤ 2 ^ n)

/-- Parity is in NC¹ and not in NC⁰. -/
theorem parity_NC : PARITY ∈ NC 1 ∧ PARITY ∉ NC 0 := by
  constructor
  · exact TC0_subset_NC_one (AC0Mod_subset_TC0 2 PARITY_mem_AC0Mod_two)
  · rintro ⟨c, h⟩
    obtain ⟨n, small, large⟩ := (h.and (eventually_gt_atTop (2 ^ c))).exists
    rw [atLength_PARITY] at small
    have := inDepth_parity_iff.1 ⟨_, small⟩
    simp at this
    omega

/-- Majority is in `TC⁰`. -/
theorem majority_mem_TC0 : {x : List Bool | x.length < 2 * x.count true} ∈ TC0 :=
  ⟨1, 1, (eventually_ge_atTop 1).mono fun n pos =>
    ((inSizeDepth_majority (κ := Fin n) (by simp) (fun _ => true) false).mono (by simpa using pos) le_rfl).congr fun x => by
      simp [atLength, ← countOnes_eq_card, countOnes]⟩

/-- AC⁰ is a proper part of TC⁰. -/
theorem AC0_ssubset_TC0 : AC0 ⊂ TC0 := AC0_ssubset_AC0Mod_two.trans_subset (AC0Mod_subset_TC0 2)

/-- The moduli 0 and 1 add nothing to AC⁰. -/
theorem AC0Mod_zero_one : AC0Mod 0 = AC0 ∧ AC0Mod 1 = AC0 := by
  have same {m : ℕ} (sim : ∀ g, GateSet.andOrMod m g → InSizeDepth .andOr g.fn 1 1) : AC0Mod m = AC0 :=
    Set.Subset.antisymm (fun _ ⟨c, d, h⟩ => ⟨c, d, h.mono fun _ h => by simpa using h.change_gates sim⟩)
      (AC0_subset_AC0Mod m)
  refine ⟨same fun g hg => ?_, same fun g hg => ?_⟩ <;> rcases GateSet.andOrMod_iff.1 hg with h | ⟨s, t, e⟩
  · exact .gate h
  · refine (inSizeDepth_forall (fun i => !s i) t).congr fun x => (e x).trans (congrArg (t ^^ ·) ?_)
    simp [filter_eq_empty_iff, Bool.eq_not]
  · exact .gate h
  · exact (InSizeDepth.const (t ^^ true)).congr fun x => (e x).trans (by simp)

end Complexity.Sanity.CircuitClasses
