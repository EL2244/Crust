import Superlinear.Routing.CountingSort

/-! # Multiprefix sums from permuting (Lemma 17.3(b), by Steps 1 and 2)

Suppose that we can permute a long array, but have multiprefix sums only for short blocks. Radix sort finds the
permutation that sorts the long array by its keys, with one counting sort for each digit. Once the items have been moved
into that order, their prefix sums are a linear scan.

The sorting moves only digits and addresses, three arrays of them for each digit. Whole words are moved just twice. So
if the words are long enough, the cost for each bit grows by a constant factor, however many digits there are. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
set_option synthInstance.maxSize 4096
variable {O : Oracle} {ω ω' : Type} [Strings ω] [Strings ω'] {N B D d k v κ w c : ℕ}

/-- Permute an array by the given labels, run the program for `f` on it, and bring each answer back to where its word
came from. -/
theorem Permutes.there_and_back (P : Permutes O N B κ w) {f : (Word B → ω) → Word B → ω'} (tool : Computes O N f c)
    (pos : 0 < κ) (wide : w ≤ v) (addresses : B < v) (wordsFit : len ω ≤ v := by lengths; omega)
    (answersFit : len ω' ≤ v := by lengths; omega) :
    ComputesOn O N (fun x : (Word B → Word B) × (Word B → ω) => Function.Bijective x.1)
      (fun (π, X) i => f (fun p => X (origin π p)) (π i)) (c + 9 * (κ * 2 ^ B * v)) := by
  have answers := (P.move wide wordsFit).call tool fun (_, moved) => moved
  -- Permuting the addresses themselves gives the labels for the way back.
  have origins := (P.move (ω := Word B) wide (by simpa using addresses.le)).on
    (fun x : (Word B → Word B) × (Word B → ω) => Function.Bijective x.1) (fun (π, _) => (π, fun i => i)) fun _ h => h
  have program := (origins.pair answers).call (P.move wide answersFit) (fun (_, origins, answers) => (origins, answers))
    fun x _ => (origin x.1).bijective
  refine program.finish (fun (π, X) bijective => funext fun i => congrArg (f _) ?value) ?cost
  case value =>
    exact (origin π).injective ((origin_apply bijective i).trans (apply_origin (origin π).bijective i).symm)
  case cost =>
    lengths
    linarith [Nat.le_mul_of_pos_left (2 ^ B * v) pos, Nat.mul_le_mul_left (2 ^ B) answersFit, Nat.two_pow_pos B,
      Nat.mul_le_mul_left (2 ^ B) (show B + 1 ≤ v from addresses)]

/-! ## Long keys (Step 2) -/

/-- Sorting by a low part of the key, and then stably by a high part, sorts by the whole key. -/
theorem sortBy_twice {low : Word B → ℕ} {n : ℕ} (small : ∀ i, low i < n) (high : Word B → ℕ) (i : Word B) :
    sortBy (fun p => high (origin (sortBy low) p)) (sortBy low i) = sortBy (fun j => high j * n + low j) i := by
  refine congrArg (bin B) ?_
  rw [rankIn, rankIn, card_filter, card_filter, ← (sortBy_bijective low).sum_comp]
  refine sum_congr rfl fun j _ => if_congr ?_ rfl rfl
  have forward := two_digits_lt (a := high j) (a' := high i) (small j) (small i)
  have backward := two_digits_lt (a := high i) (a' := high j) (small i) (small j)
  simp only [stableKey_lt, origin_apply (sortBy_bijective low), sortBy_lt]
  omega

/-- **Radix sort** finds the permutation that sorts by the lowest `D` digits of the keys. A digit has `d` bits. -/
theorem radix_sort (M : Multiprefix O N (d + 1) κ w) (P : Permutes O N B κ w) (short : d ≤ B) (wide : B < w) (D : ℕ) :
    Computes O N (fun key : Word B → Word k => sortBy fun i => num (key i) % 2 ^ (d * D))
      ((109 * D + 3) * (κ * 2 ^ B * w)) := by
  induction D with
  | zero =>
    refine (ComputesOn.of_gates fun _ => sortBy fun _ => 0).finish (fun key _ => by simp [Nat.mod_one]) ?_
    lengths
    linarith [M.units le_rfl (2 ^ B), Nat.two_pow_pos B, Nat.mul_le_mul_left (2 ^ B) (show B + 1 ≤ w from wide)]
  | succ D sorted =>
    -- Move the next digits into the order `π` that has been found so far, and sort by them.
    have nextDigit := P.there_and_back (counting_sort M short wide) M.pos le_rfl wide
    have program := sorted.call nextDigit (fun (key, π) => (π, fun i => bin d (num (key i) / 2 ^ (d * D))))
      fun _ _ => sortBy_bijective _
    refine program.finish (fun key _ => funext fun i => ?_) (by linarith)
    refine Eq.trans (congrArg (sortBy · i) (funext fun j => ?_))
      (sortBy_twice (fun j => Nat.mod_lt (num (key j)) (Nat.two_pow_pos (d * D)))
        (fun j => num (bin d (num (key j) / 2 ^ (d * D)))) i).symm
    rw [num_bin_eq_mod, Nat.mul_succ, Nat.pow_add, Nat.mod_mul]
    ring

/-! ## Sort, scan and move back (Step 1) -/

section
variable (x : Word B → Word k × Word v)

/-- The items of `x`, sorted stably by their keys. -/
def sortedByKey (p : Word B) : Word k × Word v := x (origin (sortBy fun i => num (x i).1) p)

theorem sortedByKey_mono {p p' : Word B} (le : num p ≤ num p') :
    num (sortedByKey x p).1 ≤ num (sortedByKey x p').1 := by
  have order := sortBy_lt (fun i => num (x i).1) (origin (sortBy fun i => num (x i).1) p')
    (origin (sortBy fun i => num (x i).1) p)
  simp only [apply_origin (sortBy_bijective _)] at order
  unfold sortedByKey
  omega

/-- A stable sort keeps the order of the items with equal keys, so it does not change the prefix sum of any item. -/
theorem prefixSums_sortedByKey (i : Word B) :
    prefixSums num (sortedByKey x) (sortBy (fun i => num (x i).1) i) = prefixSums num x i := by
  have bijective := sortBy_bijective fun i => num (x i).1
  refine congrArg (bin v) ((bijective.sum_comp _).symm.trans (sum_congr rfl fun j _ => ?_))
  simp only [sortedByKey, origin_apply bijective]
  exact if_congr (and_congr_left fun same => by simp [sortBy_lt, same]) rfl rfl

end

/-- **The inductive step of Lemma 17.3(b):** multiprefix sums for the arrays of `2 ^ B` items that can be permuted, from
multiprefix sums for blocks of `2 ^ (d + 1)` items. A key has at most `4 * D` digits of `d` bits. This makes the least
word length `D` times as large, while the cost for each bit grows by a constant factor. -/
theorem Multiprefix.of_permutes (M : Multiprefix O N (d + 1) κ w) (P : Permutes O N B κ w) (short : d ≤ B)
    (wide : 2 * B < w) (digits : 2 * B ≤ d * (4 * D)) (pos : 0 < D) : Multiprefix O N B (500 * κ) (D * w) := by
  have longer : w ≤ D * w := Nat.le_mul_of_pos_left _ pos
  refine ⟨by have := M.pos; omega, by omega, fun v words => ?_⟩
  have allDigits (key : Word (2 * B)) : num key % 2 ^ (d * (4 * D)) = num key :=
    Nat.mod_eq_of_lt ((num_lt key).trans_le (Nat.pow_le_pow_right two_pos digits))
  have order : Computes O N (fun x : Word B → Word (2 * B) × Word v => sortBy fun i => num (x i).1) _ :=
    ((radix_sort M P short (by omega) (4 * D)).on (s := 0) _
      fun (x : Word B → Word (2 * B) × Word v) i => (x i).1).finish (fun x _ => by simp only [allDigits]) le_rfl
  obtain ⟨scan, circuit, scan_eq⟩ := exists_scan (binEquiv B).symm (2 * B) v
  have scanInOrder := P.there_and_back (v := 2 * v) (ComputesOn.of_gates scan circuit) M.pos (by omega) (by omega)
  have program := order.call scanInOrder (fun (x, π) => (π, x)) fun _ _ => sortBy_bijective _
  refine program.finish (fun x _ => funext fun i => ?value) ?cost
  case value =>
    have scanned : scan (sortedByKey x) = prefixSums num (sortedByKey x) := scan_eq _ fun _ _ => sortedByKey_mono x
    exact (prefixSums_sortedByKey x i).symm.trans (congrFun scanned.symm _)
  case cost =>
    lengths
    linarith [M.units (longer.trans words) (2 ^ B), Nat.two_pow_pos B, Nat.mul_le_mul_left (κ * 2 ^ B) words,
      Nat.mul_le_mul_left (κ * 2 ^ B) longer, Nat.mul_le_mul_left (2 ^ B) (show 2 * B + 1 ≤ v by omega)]

end Superlinear.Recursion
