import Superlinear.Routing.Scan

/-! # Counting sort (Lemma 17.3, Step 4)

We find the permutation that sorts a long array by one short digit, and use the multiprefix sum on short blocks only.
The items of one block with one value of the digit form a *group*. A first pass finds the size of each group. Ordinary
gates add up these sizes, which gives the place where each group starts. A second pass tells every item the start of its
group, and a third numbers the items within their groups.

The paper asks only for semisorting, and saves a pass by means of markers. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
set_option synthInstance.maxSize 4096
variable {O : Oracle} {N B d q n κ w : ℕ}

/-! ## Stable sorting -/

/-- The key of `i`, extended by the address so as to break ties. -/
def stableKey (key : Word B → ℕ) (i : Word B) : ℕ := key i * 2 ^ B + num i

theorem stableKey_lt (key : Word B → ℕ) (i j : Word B) :
    stableKey key i < stableKey key j ↔ key i < key j ∨ key i = key j ∧ num i < num j :=
  two_digits_lt (num_lt i) (num_lt j)

/-- The permutation that sorts an array stably by `key`. It sends each item to its rank. -/
def sortBy (key : Word B → ℕ) (i : Word B) : Word B := bin B (rankIn univ (stableKey key) i)

theorem rankIn_univ_lt (pos : Word B → ℕ) (i : Word B) : rankIn univ pos i < 2 ^ B := by
  simpa using rankIn_lt_card (pos := pos) (mem_univ i)

theorem sortBy_lt (key : Word B → ℕ) (i j : Word B) :
    num (sortBy key i) < num (sortBy key j) ↔ key i < key j ∨ key i = key j ∧ num i < num j := by
  rw [sortBy, sortBy, num_bin (rankIn_univ_lt _ _), num_bin (rankIn_univ_lt _ _), rankIn_lt_rankIn (mem_univ i),
    stableKey_lt]

theorem sortBy_bijective (key : Word B → ℕ) : Function.Bijective (sortBy key) :=
  Function.Injective.bijective_of_finite fun i j same => by
    have forward := sortBy_lt key i j
    have backward := sortBy_lt key j i
    rw [same] at forward backward
    exact num_injective (by omega)

/-! ## Groups

The array has `q` blocks of `n` items, and `address (u, p)` is the address of the item `p` of the block `u`. -/

section
variable (address : Fin q × Fin n ≃ Word B) (digit : Word B → Word d)

/-- The number of items of the block `u` with the digit `δ`. -/
def groupSize (δ : Word d) (u : Fin q) : ℕ := ∑ p, if digit (address (u, p)) = δ then 1 else 0

/-- The number of items in the earlier groups. The groups are ordered by digit first, and then by block. -/
def groupStart (δ : Word d) (u : Fin q) : ℕ :=
  ∑ g : Word d × Fin q, if num g.1 * q + g.2 < num δ * q + u then groupSize address digit g.1 g.2 else 0

theorem groupSize_le (δ : Word d) (u : Fin q) : groupSize address digit δ u ≤ n := by
  rw [groupSize, ← card_filter]
  exact (card_le_univ _).trans_eq (Fintype.card_fin n)

/-- The rank of an item is the start of its group plus its number within the group. -/
theorem rank_eq_groupStart_add (inOrder : ∀ c, num (address c) = c.1 * n + c.2) (u : Fin q) (p : Fin n) :
    rankIn univ (stableKey fun i => num (digit i)) (address (u, p)) =
      groupStart address digit (digit (address (u, p))) u + numberOf Fin.val (fun p' => digit (address (u, p'))) p := by
  -- Write all three terms as sums over the items `(u', p')`, and compare the summands.
  have own : numberOf Fin.val (fun p' => digit (address (u, p'))) p = ∑ u', ∑ p' : Fin n,
      if u' = u then (if digit (address (u', p')) = digit (address (u, p)) ∧ p'.val < p then 1 else 0) else 0 := by
    rw [sum_comm]
    simp only [numberOf, rankIn, filter_filter, card_filter, sum_ite_eq', mem_univ, ite_true]
  rw [own, groupStart, rankIn, card_filter, ← address.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type_right,
    ← sum_add_distrib]
  refine sum_congr rfl fun u' _ => ?_
  unfold groupSize
  rw [← sum_filter (s := (univ : Finset (Word d))), sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun p' _ => ?_
  simp only [sum_ite_eq, mem_filter, mem_univ, true_and, stableKey_lt]
  simp only [inOrder, two_digits_lt p'.2 p.2, two_digits_lt u'.2 u.2,
    ← num_injective.eq_iff (a := digit (address (u', p'))), Fin.ext_iff]
  split_ifs <;> omega

end

/-! ## The program -/

/-- Two passes and a scan tell each item where its group starts. -/
theorem computes_groupStart [Nonempty (Fin q)] (M : Multiprefix O N (d + 1) κ w)
    (address : Fin q × Fin (2 ^ d) ≃ Word B) :
    Computes O N (fun (digit : Word B → Word d) u p => bin w (groupStart address digit (digit (address (u, p))) u))
      (52 * (κ * (q * 2 ^ d) * w)) := by
  have fits {m : ℕ} (le : m ≤ 2 ^ d) : num (bin w m) = m :=
    num_bin (le.trans_lt (Nat.pow_lt_pow_right one_lt_two (by have := M.wide; omega)))
  -- In each block, letters go from the items to the values of the digit, or back.
  have toDigits := M.deliver (ι := Fin (2 ^ d)) (ι' := Word d) (K := Word d) (wide := le_rfl)
  have toItems := M.deliver (ι := Word d) (ι' := Fin (2 ^ d)) (K := Word d) (wide := le_rfl)
  -- Every item sends a 1 to its digit.
  have sizes : Computes O N (fun (digit : Word B → Word d) u δ => bin w (groupSize address digit δ u)) _ :=
    ((toDigits.each (Fin q)).on (s := 0) _
      fun (digit : Word B → Word d) u => (fun p => (true, digit (address (u, p)), bin w 1), fun δ => δ)).finish
      (fun _ _ => by simp only [groupSize, inbox, total, ite_true, fits Nat.one_le_two_pow]) le_rfl
  -- A scan without keys adds up the sizes, and every digit sends the result to its items.
  obtain ⟨groups, order⟩ : ∃ groups : Word d × Fin q ≃ Fin (2 ^ d * q), ∀ g, (groups g).val = num g.1 * q + g.2 :=
    ⟨((binEquiv d).symm.prodCongr (Equiv.refl _)).trans finProdFinEquiv,
      fun g => by show g.2.val + q * num g.1 = _; ring⟩
  obtain ⟨scan, circuit, scan_eq⟩ := exists_scan groups 0 w
  have starts := sizes.call (toItems.each (Fin q)) fun (digit, size) =>
    let start := scan fun g => (bin 0 0, size g.2 g.1)
    fun u => (fun δ => (true, δ, start (δ, u)), fun p => digit (address (u, p)))
  refine starts.finish (fun digit _ => funext fun u => funext fun p => ?value) ?cost
  case value =>
    simp only [inbox, total, ite_true, sum_ite_eq', mem_univ, Complexity.bin_num]
    rw [scan_eq _ fun _ _ _ => le_rfl]
    simp only [groupStart, prefixSums, order, and_true, fits (groupSize_le _ _ _ _)]
  case cost =>
    lengths
    rw [Nat.pow_succ]
    linarith [M.units le_rfl (q * 2 ^ d)]

/-- **Counting sort.** To find the permutation that sorts `2 ^ B` items by a digit of `d` bits costs a constant number
of passes over blocks of `2 ^ d` items. The words of these passes must have room for an address. -/
theorem counting_sort (M : Multiprefix O N (d + 1) κ w) (short : d ≤ B) (wide : B < w) :
    Computes O N (fun digit : Word B → Word d => sortBy fun i => num (digit i)) (100 * (κ * 2 ^ B * w)) := by
  obtain ⟨q, blocks⟩ := exists_eq_mul_left_of_dvd (Nat.pow_dvd_pow 2 short)
  have pos : 0 < q * 2 ^ d := blocks ▸ Nat.two_pow_pos B
  have : Nonempty (Fin q) := ⟨⟨0, Nat.pos_of_mul_pos_right pos⟩⟩
  obtain ⟨address, inOrder⟩ : ∃ address : Fin q × Fin (2 ^ d) ≃ Word B, ∀ c, num (address c) = c.1 * 2 ^ d + c.2 :=
    ⟨(finProdFinEquiv.trans (finCongr blocks.symm)).trans (binEquiv B),
      fun c => (num_bin (Fin.is_lt _)).trans (by simp; ring)⟩
  -- Number the items of each block by their digit, and add the start of the group.
  have numberBlock := M.number (ι := Fin (2 ^ d)) (K := Word d) Fin.val_injective (fun p => by have := p.2; omega)
    (by lengths; omega) le_rfl
  have numbers := (numberBlock.each (Fin q)).on (fun _ => True)
    fun (digit : Word B → Word d) u p => digit (address (u, p))
  have program := ((computes_groupStart M address).pair numbers).map fun (_, start, number) i =>
    let (u, p) := address.symm i
    bin B (num (start u p) + num (number u p))
  refine program.finish (fun digit _ => funext fun i => ?value) ?cost
  case value =>
    obtain ⟨⟨u, p⟩, rfl⟩ := address.surjective i
    have small := (rankIn_univ_lt (stableKey fun i => num (digit i)) (address (u, p))).trans
      (Nat.pow_lt_pow_right one_lt_two wide)
    simp only [sortBy, address.symm_apply_apply]
    rw [rank_eq_groupStart_add address digit inOrder] at small ⊢
    rw [num_bin (by omega), num_bin (by omega)]
  case cost =>
    lengths
    rw [blocks, Nat.pow_succ]
    linarith [M.units le_rfl (q * 2 ^ d), Nat.mul_le_mul_left (q * 2 ^ d) (show B + 1 ≤ w from wide)]

end Superlinear.Recursion
