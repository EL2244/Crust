import MerklePuzzles.Sums.Counting

/-!
# Counting zeros without finding them (Lemma 6.3)

An entry of a table together with its place is a point of `F ^ h`, and a zero of the table is a point of the second
array and a point of the third whose sum cancels a point of the first. So one convolution counts the zeros through every
entry of the first array.

As in the companion note 000076, the Fourier transform of a list of points is kept as the numbers `transform p u c` of points
on the hyperplanes `u · x = c`. The Lean proof of that note needs only one value of the convolution, so the inverse
transform is done here.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles MerklePuzzles.Sums
set_option synthInstance.maxSize 2000

theorem zeros_through_eq {F : Type} [Field F] [Fintype F] [DecidableEq F] {ν κ : ℕ}
    (W : Table (Fin 3) (Fin ν → F) (Fin κ → F)) (x : Fin ν → F) :
    (∑ i : (Fin ν → F) × (Fin ν → F), if points W 1 i.1 + points W 2 i.2 + points W 0 x = 0 then 1 else 0) =
      ∑ y, if (triples _).sum W (x, y) = 0 then 1 else 0 := by
  have zero (y z : Fin ν → F) :
      points W 1 y + points W 2 z + points W 0 x = 0 ↔ x + y + z = 0 ∧ W (0, x) + W (1, y) + W (2, z) = 0 := by
    rw [add_comm _ (points W 0 x), ← add_assoc, points_add_eq_zero]
  refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun y _ => ?_)
  rw [Fintype.sum_eq_single (-(x + y)) fun z other =>
    ite_eq_right fun h => other (neg_eq_of_add_eq_zero_right ((zero ..).1 h).1).symm]
  exact if_congr (by rw [zero, triples_sum]; exact and_iff_right (add_neg_cancel _)) rfl rfl

variable [Scale] [Model] {I X : ℕ → Type} [∀ N, Stored (X N)] [∀ N, Fintype (I N)] {q h : ℕ → ℕ} [∀ N, Fact (q N).Prime]
  [Param q] [Small q] [Param h] [Small h] {a b : ℝ}

/-- **The fast Fourier transform** of a list that is given by the number of its points at each place. The list may be
long. The coordinates are transformed one after the other. -/
theorem fast_transform_of_counts [Grows (fun N => q N ^ h N) a] (p : ∀ N, X N → I N → Vec (q N) (h N))
    (poly : Poly fun N => Fintype.card (I N)) (counts : Fast a fun N x z => ∑ i, if p N x i = z then 1 else (0 : ℕ)) :
    Fast a fun N x (k : Vec (q N) (h N) × ZMod (q N)) => transform (p N x) k.1 k.2 := by
  have := counts.input
  have := counts.nonneg
  have start := counts.step fun N _ counts (k : Vec (q N) (h N) × ZMod (q N)) => if 0 = k.2 then counts k.1 else 0
  refine (Fast.loop_of_bound h (fun N x t (k : Vec (q N) (h N) × ZMod (q N)) => stage (p N x) t k.1 k.2)
    (next := fun N s k => if lt : s.2.1 < h N then
      ∑ z, s.2.2 (Function.update k.1 ⟨s.2.1, lt⟩ z, k.2 - k.1 ⟨s.2.1, lt⟩ * z) else 0)
    (start.of_eq fun N x => funext fun ⟨z, c⟩ => by by_cases zero : 0 = c <;> simp [stage_zero, zero]) Fast.of_local
    (fun N x t lt => funext fun k => (dite_eq_left lt).trans (stage_succ (p N x) ⟨t, lt⟩ k.1 k.2).symm)
    poly fun N x t _ i => ?_).of_eq fun N x => funext fun k => stage_last (p N x) k.1 k.2
  -- No number in the loop exceeds the length of the list.
  rw [word_table]
  split_ifs
  · show (if _ then stage (p N x) t _ _ else 0) ≤ _
    split_ifs
    exacts [stage_le .., Nat.zero_le _]
  · exact Nat.zero_le _

/-- **The inverse transform.** A vector is zero if all its projections are, and otherwise a fraction `1 / q` of them
are. A second transform counts the projections of the vectors `p i + y` that vanish. -/
theorem fast_counts_of_transform [places : Grows (fun N => q N ^ h N) a] (p : ∀ N, X N → I N → Vec (q N) (h N))
    (size : Param fun N => Fintype.card (I N))
    (transformed : Fast a fun N x (k : Vec (q N) (h N) × ZMod (q N)) => transform (p N x) k.1 k.2) :
    Fast a fun N x (y : Vec (q N) (h N)) => ∑ i, if p N x i + y = 0 then 1 else (0 : ℕ) := by
  have := transformed.nonneg
  have : Grows (fun N => q N ^ (h N + 1)) a := Grows.infer (f := fun N => q N ^ h N * q N)
  -- The second list has the points `(u · p i, u)`, and the first transform says how many lie at each place.
  let second (N x) (i : Vec (q N) (h N) × I N) : Vec (q N) (h N + 1) := Fin.cons (i.1 ⬝ᵥ p N x i.2) i.1
  have counts : Fast a fun N x z => ∑ i, if second N x i = z then 1 else (0 : ℕ) := by
    refine (transformed.step fun N _ f (z : Vec (q N) (h N + 1)) => f (fun l => z ⟨l.val + 1, by omega⟩, z 0)).of_eq
      fun N x => funext fun z => ?_
    conv_rhs => rw [← Fin.cons_self_tail z]
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single (Fin.tail z) fun u other => by
      simp [second, Fin.cons_inj, other, -Fin.cons_self_tail]]
    exact Finset.sum_congr rfl fun i _ => if_congr (by simp only [second, Fin.cons_inj, and_true]; rfl) rfl rfl
  -- Its transform at the frequency `(1, y)` counts the pairs `u, i` with `u · (p i + y) = 0`.
  have projections := fast_transform_of_counts second ((places.poly.mul size.poly).of_le fun N => by simp) counts
  refine (projections.step fun N _ f (y : Vec (q N) (h N)) =>
    (q N * f (fun l => if zero : l.val = 0 then 1 else y ⟨l.val - 1, by omega⟩, 0) / count (Vec (q N) (h N)) -
      Fintype.card (I N)) / (q N - 1)).of_eq fun N x => funext fun y => ?_
  rw [← Finset.card_filter, card_zeros, ZMod.card, card_eq_count (Vec (q N) (h N)), transform, Fintype.sum_prod_type]
  congr 4
  refine Finset.sum_congr rfl fun u _ => .trans ?_ (Finset.card_filter ..).symm
  refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
  simp [second, dotProduct, Fin.sum_univ_succ, mul_add, Finset.sum_add_distrib, mul_comm]

/-- **Lemma 6.3.** Transform both lists, multiply, and transform back. -/
theorem fast_convolution [∀ N, Stored (I N)] [∀ N, Numbered (I N)] [Index I] [Count I b] [Grows (fun N => q N ^ h N) a]
    (le : b ≤ a) : Fast a fun N (p : (I N → Vec (q N) (h N)) × (I N → Vec (q N) (h N))) (y : Vec (q N) (h N)) =>
      ∑ i : I N × I N, if p.1 i.1 + p.2 i.2 + y = 0 then 1 else (0 : ℕ) := by
  have := Count.nonneg I
  have one := fast_transform q I h le
  have both := (one.comp (Local.id.fst.fast (one.input.prod one.input) one.input)).pair
    (one.comp (Local.id.snd.fast (one.input.prod one.input) one.input))
  have product := both.step fun N _ f (k : Vec (q N) (h N) × ZMod (q N)) => ∑ c, f.1 (k.1, c) * f.2 (k.1, k.2 - c)
  exact fast_counts_of_transform
    (fun N (p : (I N → Vec (q N) (h N)) × (I N → Vec (q N) (h N))) (i : I N × I N) => p.1 i.1 + p.2 i.2)
    (.of_eq (fun N => count (I N × I N)) fun _ => (card_eq_count _).symm)
    (product.of_eq fun N p => funext fun k => (transform_add ..).symm)

variable (q) in
/-- If the arrays of a table have length `L` and its entries take `Q` values, then the zeros through each place `x` of
the first array are counted at the total cost `L Q`. -/
theorem fast_zeros_through (ν κ : ℕ → ℕ) [Param ν] [Small ν] [Param κ] [Small κ] [places : Grows (fun N => q N ^ ν N) a]
    [values : Grows (fun N => q N ^ κ N) b] :
    Fast (a + b) fun N (W : Table (Fin 3) (Vec (q N) (ν N)) (Vec (q N) (κ N))) (x : Vec (q N) (ν N)) =>
      ∑ y, if (triples _).sum W (x, y) = 0 then 1 else (0 : ℕ) := by
  have := places.nonneg
  have := values.nonneg
  have : Grows (fun N => q N ^ (ν N + κ N)) (a + b) :=
    (Grows.mul (hf := places) (hg := values)).of_le fun _ => (pow_add ..).le
  have convolution := fast_convolution (q := q) (h := fun N => ν N + κ N) (I := fun N => Vec (q N) (ν N))
    (show a ≤ a + b by linarith)
  have sums := convolution.call fun N (W : Table (Fin 3) (Vec (q N) (ν N)) (Vec (q N) (κ N))) =>
    (fun y l => points W 1 y l, fun z l => points W 2 z l)
  exact (sums.step fun N W counts (x : Vec (q N) (ν N)) => counts fun l => points W 0 x l).of_eq
    fun N W => funext (zeros_through_eq W)

end AverageThreeSum
