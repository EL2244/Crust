import ShannonKEM.DecryptionFailures.NotNearest.NumberOfSymbols
import ShannonKEM.DecryptionFailures.NotNearest.Coefficient
import ShannonKEM.Background.GroupedSums
/-! This file bounds the probability that, in a linear code with independent inner blocks, the
codeword of some nonzero polynomial has a total metric no larger than that of the zero codeword. The
main result, `words`, assumes that the metric of the zero symbol is at most `m` and that the
distribution of its difference from the metric of each other symbol obeys a given bound, and it
takes a union bound over the nonzero polynomials, grouped by the number of blocks in which their
codewords are nonzero. The term for one polynomial comes from `walks`, which uses the recursively
defined `pk` to bound the lower tail of a sum of independent variables over a set of blocks. -/
noncomputable section
namespace ShannonKEM.ReedSolomon.Up
open Classical Counting ShannonKEM.NoiseLaw ShannonKEM.Tables ShannonKEM.Tables.Metrics
variable {Ξ : Type} {n m h c nd n2 L0 e k : ℕ} {d : ℕ → ℕ} [Fintype Ξ] [Nonempty Ξ]
/-- The differences of metrics in the blocks `W`, each shifted by `m`, form a random walk. `pk`
bounds the probability that it ends at or below 0. -/
theorem walks (W : Fin n → Prop) [DecidablePred W] (X : Fin n → Ξ → ℕ) (cd : ∀ i, W i → Cdf (X i) (2 ^ c) d nd (n2 + m)) :
    (Pr fun ξ : Fin n → Ξ => (∑ i, if W i then X i (ξ i) else 0) ≤ cn W * m) ≤ pk d c m nd n2 L0 (cn W) L0 := by
  have := chain W X (fun k y => pk d c m nd n2 L0 k (L0 + (cn W - k) * m - y)) fun k i y o => by
    generalize cn W = w
    have le : (w - k) * m ≤ (w - (k + 1)) * m + m := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have ok := pk_ok (d := d) (c := c) (M := m) (nd := nd) (n2 := n2) (L0 := L0) k
    simp only [pk]
    generalize hj : L0 + (w - (k + 1)) * m - y = j
    split
    · have b := Rat.mul_le_mul_of_nonneg_right (abel (cd i o) (m + j) _ ok.1 (by omega)) (by positivity : (0 : ℚ) ≤ (1 / 2) ^ c)
      rw [Rat.mul_assoc, Rat.mul_comm (2 ^ c), NoiseLaw.half, Rat.mul_one] at b
      refine le_m1 (Rat.le_trans ?_ (Rat.add_le_add_left.2 b)) (avg_le_const fun _ => ok.2 _)
      rw [← avg_const (α := Ξ) (pk d c m nd n2 L0 k 0), ← avg_add]
      refine avg_le fun ξ => ?_
      generalize X i ξ = x
      unfold sh; split
      · rw [Rat.add_zero]; exact ok.1.2 _ _ (by omega)
      · exact Rat.le_trans (ok.1.2 _ (m + j - x) (by omega)) (Rat.le_trans (le_of_eq (Rat.zero_add _).symm) (Rat.add_le_add_right.2 (ok.1.1 0)))
    · exact avg_le_const fun _ => ok.2 _
  rw [Nat.sub_self, Nat.zero_mul] at this
  refine Rat.le_trans (avg_le fun ξ => ?_) this
  simp only [pk, sh_ind]
  exact ind_le fun q => by rw [Nat.sub_zero]; omega
/-- The union bound over all other polynomials, by the number `y` of their nonzero symbols. This is
the paper's δ''. -/
theorem words {w : (Fin k → Symbol h) → Fin n → Symbol h} (lin : Lin e w) (s : Ξ → Symbol h → ℕ) (top : ∀ ξ, s ξ 0 ≤ m) (cd : ∀ a, a ≠ 0 → Cdf (fun ξ => m - s ξ 0 + s ξ a) (2 ^ c) d nd (n2 + m)) :
    (Pr fun ξ : Fin n → Ξ => ¬ Nearest w (fun i => s (ξ i)) fun _ => 0) ≤ ∑ y ∈ Finset.range (n + 1), (Nat.choose n y * cf h e y : ℕ) * pk d c m nd n2 L0 y L0 := by
  have w0 (i) : w (fun _ => 0) i = 0 := (lin.add (fun _ => 0) (fun _ => 0) i).trans (funext fun _ => (by decide : ∀ a : Bit, a + a = 0) _)
  refine Rat.le_trans ?_ (grouped (fun x => x ≠ fun _ => 0) (fun x i => w x i ≠ 0) (cf h e) (fun y => (pk_ok y).1.1 _) fun V => ?_)
  · refine Rat.le_trans (avg_le (g := fun ξ => ∑ x, ind (x ≠ fun _ => 0) * ind ((∑ i, if w x i ≠ 0 then m - s (ξ i) 0 + s (ξ i) (w x i) else 0) ≤ (cn fun i => w x i ≠ 0) * m)) fun ξ => ?_)
      (Rat.le_trans (le_of_eq (avg_sum _)) (Finset.sum_le_sum fun x _ => Rat.le_trans (le_of_eq (avg_mul _ _)) (mul_le_mul_of_nonneg_left (walks _ (fun i ξ => m - s ξ 0 + s ξ (w x i)) fun i => cd _) (ind_nonneg _))))
    have nn (p q : Prop) := Rat.mul_nonneg (ind_nonneg p) (ind_nonneg q)
    by_cases q : Nearest w (fun i => s (ξ i)) fun _ => 0
    · rw [ind_neg (not_not_intro q)]; exact Finset.sum_nonneg fun _ _ => nn _ _
    · obtain ⟨x, a, b⟩ : ∃ x, (x ≠ fun _ => 0) ∧
          ∑ i, s (ξ i) (w x i) ≤ ∑ i, s (ξ i) (w (fun _ => 0) i) := by simpa [Nearest] using q
      refine Rat.le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => nn _ _) (Finset.mem_univ x))
      have t := tot_le (a := fun i => if w x i ≠ 0 then m - s (ξ i) 0 + s (ξ i) (w x i) else 0) (b := fun i => s (ξ i) (w (fun _ => 0) i)) (c := fun i => s (ξ i) (w x i))
        (d := fun i => if w x i ≠ 0 then m else 0) fun i => by
          have := top (ξ i); rw [w0]; split
          · omega
          · rename_i o; rw [show w x i = 0 from Classical.not_not.1 o]; omega
      rw [tot_if] at t
      rw [ind_pos q, ind_pos a, ind_pos (by omega), Rat.mul_one]
  · unfold cf
    cases o : (cn V).ble e
    · refine Nat.le_trans (Rat.natCast_le_natCast.1 ?_) (lin.few V)
      rw [cn_eq, cn_eq]; exact Finset.sum_le_sum fun x _ => ind_le fun q i r => Classical.not_not.1 fun t => r ((q.2 i).1 t)
    · exact Nat.le_of_eq (Rat.natCast_inj.1 (by rw [cn_eq]; exact Fintype.sum_eq_zero _ fun x => ind_neg fun q => q.1 (lin.far x (cn_congr q.2 ▸ Nat.le_of_ble_eq_true o))))
end ShannonKEM.ReedSolomon.Up
