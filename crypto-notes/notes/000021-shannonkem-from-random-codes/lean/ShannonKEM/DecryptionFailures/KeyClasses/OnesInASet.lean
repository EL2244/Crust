import ShannonKEM.DecryptionFailures.KeyClasses.Counts
import ShannonKEM.Background.TermOfSum
import ShannonKEM.Specification.Sampler.FirstPassingDraw
/-! The main result, `hits`, shows that for a uniform vector of weight `j ≤ t`, the number of its
ones in a set of at most `c * (Nat.card κ - t)` positions is stochastically dominated by the binomial
distribution with `j` trials and success probability `c`. The file also shows that for `l`
vectors of weight `t`, the multiplicities of the positions sum to `l * t`, so that the vectors
have their ones in at most that many positions. -/
noncomputable section
namespace ShannonKEM.Overlaps
open Classical Counting Basic
variable {κ ι Ω : Type} {t o l : ℕ} {y c : ℚ}
attribute [local irreducible] avg
/-- The multiplicities of the positions add up to the number of ones in all the vectors. -/
theorem sum_mu [Fintype κ] [Fintype ι] (a : ι → κ → Bit) (ha : ∀ i, wt (a i) = t) : (∑ x, (mu a x : ℚ)) = Nat.card ι * t := by
  simp only [wt] at ha
  simp only [mu, cn_eq]; rw [Finset.sum_comm]; simp only [← cn_eq, ha]; rw [sum_const_eq_mul_card, Rat.mul_comm]
/-- So the vectors occupy at most that many positions. -/
theorem held_le [Fintype κ] [Fintype ι] (a : ι → κ → Bit) (ha : ∀ i, wt (a i) = t) : (cn fun x => ∃ i, a i x = 1) ≤ Nat.card ι * t := Rat.natCast_le_natCast.1 (by
  rw [Rat.natCast_mul, ← sum_mu a ha, cn_eq]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases q : ∃ i, a i x = 1
  · obtain ⟨i, q⟩ := q; rw [mu, cn_eq]; exact Rat.le_trans (ind_le fun _ => q) (Finset.single_le_sum (f := fun i => ind (a i x = 1)) (fun _ _ => ind_nonneg _) (Finset.mem_univ i))
  · rw [ind_neg q]; exact Rat.natCast_nonneg)
/-- The number of ones that a uniform vector of weight `j` has in the set `S` is dominated by a
binomial variable: each new one falls in `S` with probability at most `c`. -/
theorem hits [Fintype κ] (S : κ → Prop) (c0 : 0 ≤ c) (c1 : 0 ≤ 1 - c) (hc : cn S ≤ c * (Nat.card κ - t)) (ht : t ≤ Nat.card κ) (j : ℕ) (hj : j ≤ t) : ∀ φ : ℕ → ℚ, (∀ i, φ i ≤ φ (i + 1)) →
    (avg fun f : OfWeight κ j => φ (cn fun x => f.1 x = 1 ∧ S x)) ≤ Bn c (1 - c) j φ := by
  induction j with
  | zero => exact fun φ _ => Rat.le_trans (start fun f => φ (cn fun x => f x = 1 ∧ S x)) (le_of_eq (congrArg φ (cn_none fun _ q => absurd q.1 (show (0 : Bit) ≠ 1 by decide))))
  | succ j ih =>
    intro φ h
    have k := ih (by omega) (fun i => c * φ (i + 1) + (1 - c) * φ i) fun i => add_le_add (mul_le_mul_of_nonneg_left (h _) c0) (mul_le_mul_of_nonneg_left (h _) c1)
    rw [Bn_lin, Bn_mul] at k
    refine Rat.le_trans (step (Φ := fun f => φ (cn fun x => f x = 1 ∧ S x)) (Ψ := fun f => c * φ ((cn fun x => f x = 1 ∧ S x) + 1) + (1 - c) * φ (cn fun x => f x = 1 ∧ S x)) (by omega) fun f => ?_) k
    generalize e : (cn fun x => f.1 x = 1 ∧ S x) = n
    have d0 := (Rat.le_iff_sub_nonneg _ _).1 (h n)
    refine Rat.le_trans (Finset.sum_le_sum (g := fun x => φ n * (1 - ind (f.1 x = 1)) + (φ (n + 1) - φ n) * ind (S x)) fun x _ => ?_) ?_
    · rcases F01 (f.1 x) with q | q
      · have := sum_set (fun x z => ind (z = (1 : Bit) ∧ S x)) f.1 x 1
        rw [q, ind_neg (p := (0 : Bit) = 1 ∧ S x) fun z => absurd z.1 (by decide), ← cn_eq, ← cn_eq, Rat.add_zero, e] at this
        rw [ind_pos q, ind_neg (p := f.1 x = 1) (by rw [q]; decide)]
        by_cases z : S x
        · rw [ind_pos (And.intro rfl z), ← Nat.cast_succ, Rat.natCast_inj] at this; rw [this, ind_pos z]; keep; lin
        · rw [ind_neg (p := _ ∧ _) fun u => z u.2, Rat.add_zero, Rat.natCast_inj] at this; rw [this, ind_neg z]; keep; lin
      · rw [ind_neg (p := f.1 x = 0) (by rw [q]; decide), ind_pos q, Rat.zero_mul, Rat.sub_self, Rat.mul_zero, Rat.zero_add]; exact Rat.mul_nonneg d0 (ind_nonneg _)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, (wt_iff f.1).1 f.2, ← cn_eq, ← cast_card_eq_sum]
    have a := mul_le_mul_of_nonneg_left hc d0; have b := mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 (Nat.le_of_succ_le hj)) (Rat.mul_nonneg d0 c0)
    keep a b; lin
end ShannonKEM.Overlaps
