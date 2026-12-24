import ShannonKEM.DecryptionFailures.NotCovered.CorrectBlocksTable
/-! The failure bound uses a table for the inner blocks that a test pattern keeps at their best
symbol. The main result, `quick_eq`, shows that `quick` computes the same table as the double sum
`pairs`, provided that the values `N.vn k` are nondecreasing in `k`. The faster form expands a power
by the binomial theorem and needs only one pass over `N.cuts` for each term. -/
noncomputable section
namespace ShannonKEM.ReedSolomon
open Classical Counting NoiseLaw NoiseLaw.Packed ShannonKEM.Tables.Metrics
variable {N : Nums} {b n D : ℕ}
/-- The invariant of the pass: from threshold `k` on, it adds the remaining terms to `z`. -/
theorem sweep_eq {j q r Y : ℕ} : ∀ d k z, k + d = N.cuts.length → ReedSolomon.sweep (2 ^ N.s) j q r Y (N.cuts.drop k) (N.yn j k) (ns (fun i => (N.yn j i - N.yn j (i + 1)) * N.vn i ^ q) k) z =
    z + ∑ i ∈ Finset.range (d + 1), ((N.yn j (k + i) - N.yn j (k + i + 1)) * ns (fun k' => N.om j (k + i) k' * N.vn k' ^ q) (k + i + 1) * (2 ^ N.s - N.vn (k + i) + N.vn (k + i) * Y) ^ r : ℕ) := by
  have om (k) : ns (fun k' => N.om j k k' * N.vn k' ^ q) (k + 1) = ns (fun i => (N.yn j i - N.yn j (i + 1)) * N.vn i ^ q) k + N.yn j k * N.vn k ^ q := by
    show ns (fun k' => N.om j k k' * N.vn k' ^ q) k + N.om j k k * N.vn k ^ q = _
    refine congr (congrArg HAdd.hAdd (Rat.natCast_inj.1 ?_)) ?_
    · exact (ns_eq ..).trans ((sum_range_congr _ fun i w => by rw [Nums.om, Nat.blt_eq.mpr w, Bool.cond_true]).trans (ns_eq ..).symm)
    · rw [Nums.om, show k.blt k = false from Bool.eq_false_iff.2 fun q => Nat.lt_irrefl _ (Nat.blt_eq.mp q), Bool.cond_false]
  intro d
  induction d with
  | zero =>
    rintro _ z (rfl : _ = N.cuts.length)
    have top : N.vn N.cuts.length = 2 ^ N.s := by rw [Nums.vn, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_refl _)]; rfl
    have y : N.yn j (N.cuts.length + 1) = 0 := by show cond _ _ _ = _; rw [show N.cuts.length.blt _ = false from Bool.eq_false_iff.2 fun q => Nat.lt_irrefl _ (Nat.blt_eq.mp q)]; rfl
    rw [List.drop_length, Finset.sum_range_one, Nat.add_zero, om, y, top]; rfl
  | succ d ih =>
    intro k z h
    have w : k < N.cuts.length := by omega
    have g (x) : N.cuts.getD k x = N.cuts[k] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem w]; rfl
    have y : N.yn j (k + 1) = 2 ^ N.s - (2 ^ N.s - j * N.cuts[k].2.1) := by show cond _ _ _ = _; rw [Nat.blt_eq.mpr w, g]; rfl
    have v : N.vn k = N.cuts[k].2.2 := by rw [Nums.vn, g]
    rw [List.drop_eq_getElem_cons w, Nat.add_comm (d + 1), Finset.sum_range_add,
      Finset.sum_range_one, Nat.add_zero, ← Nat.add_assoc z]
    simp only [← Nat.add_assoc]
    rw [← ih (k + 1) _ (by omega), om, ReedSolomon.sweep, ReedSolomon.sweep]
    simp only [force_eq, ← y, ← v]; rfl
theorem binomN (x y n : ℕ) : (((x + y) ^ n : ℕ) : ℚ) =
    ∑ q ∈ Finset.range (n + 1), ((n.choose q * (y ^ q * x ^ (n - q)) : ℕ) : ℚ) := by
  simp only [add_comm x, add_pow, Nat.cast_sum, Nat.cast_id, mul_comm]
/-- The fast computation gives the same table. -/
theorem quick_eq {j : ℕ} (hv : ∀ k k', k' ≤ k → k ≤ N.cuts.length → N.vn k' ≤ N.vn k) : quick N b D j n = pairs N b D j n := by
  have e : pairs N b D j n = ns (fun k => (N.yn j k - N.yn j (k + 1)) * ns (fun k' => N.om j k k' * tri b D (2 ^ N.s) (N.vn k) (N.vn k') n) (k + 1)) (N.cuts.length + 1) :=
    congrArg (ns · _) (funext fun k => by simp only [force_eq]; cases N.yn j k - N.yn j (k + 1); exact (Nat.zero_mul _).symm; rfl)
  have r (q r Y) : ReedSolomon.sweep (2 ^ N.s) j q r Y N.cuts (2 ^ N.s) 0 0 = _ :=
    sweep_eq (N := N) (j := j) (q := q) (r := r) (Y := Y) _ 0 0 (Nat.zero_add _)
  refine Rat.natCast_inj.1 ?_
  simp only [e, quick, force_eq, ns_eq, Rat.natCast_mul, r, Nat.zero_add, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_range_congr _ fun k w => ?_
  simp only [Rat.mul_comm (Finset.sum (Finset.range _) _), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_range_congr _ fun i o => ?_
  obtain ⟨c, hc⟩ := Nat.le.dest (hv k i (by omega) (by omega))
  obtain ⟨u, hu⟩ := Nat.le.dest (show 1 ≤ 2 ^ b from Nat.two_pow_pos b)
  rw [tri, show 2 ^ N.s - N.vn k + (N.vn k - N.vn i) <<< (b * D) + N.vn i <<< (b * (D + 1)) = 2 ^ N.s - N.vn k + N.vn k * 1 <<< (b * D) + N.vn i * (1 <<< (b * D) * (1 <<< b - 1)) by
    simp only [Nat.shiftLeft_eq, Nat.mul_succ, Nat.pow_add, Nat.one_mul]; generalize 2 ^ N.s - _ = t; rw [← hc, ← hu, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]; grind, binomN, Finset.mul_sum, Finset.mul_sum]
  refine sum_range_congr _ fun q _ => ?_
  rw [Nat.mul_pow (N.vn i), chF_eq]; simp only [Rat.natCast_mul]; keep; lin
theorem div_mono {x y s : ℕ} (h : x ≤ y) : (x : ℚ) / (2 ^ s : ℕ) ≤ y / (2 ^ s : ℕ) := by gcongr
end ShannonKEM.ReedSolomon
