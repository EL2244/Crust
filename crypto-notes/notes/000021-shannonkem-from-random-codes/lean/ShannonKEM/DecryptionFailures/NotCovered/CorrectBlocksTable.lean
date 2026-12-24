import ShannonKEM.DecryptionFailures.NotCovered.OverBudget
import ShannonKEM.Background.GroupedSums
/-! This file bounds the factor contributed by the inner blocks kept at their best symbol, using a
table of natural numbers packed into one integer. The main result, `pairs_ok`, shows under
monotonicity conditions on `N.yn` and `N.vn` that the product of `pairs` and `box` represents a
table whose entries are upper bounds on this factor, a weighted double sum of values of `both`,
scaled by `(2 ^ N.s) ^ (n + 2)`. -/
noncomputable section
namespace ShannonKEM.ReedSolomon
open Classical Counting NoiseLaw NoiseLaw.Packed ShannonKEM.Tables.Metrics
variable {N : Nums} {b n D S U : ℕ}
/-- The table `box` has an entry of at least 1 at each point of the rectangle from (0, 0) to (i, n). -/
theorem box_ok (hb : 0 < b) : ∀ i, ∃ x, NoiseLaw.Has b ⟨(box b n D i).x, i + 1⟩ x ∧ ∀ P Q, P ≤ i → Q ≤ n → 1 ≤ x (P * D + Q)
  | 0 => ⟨_, NoiseLaw.Has.one (k := ⟨b, 1, n, 0, 0⟩) hb, fun P Q p q => by rw [un, ite_eq_left (by rw [Nat.le_zero.1 p]; dsimp only; omega)]⟩
  | i + 1 => by
    obtain ⟨x, h, k⟩ := box_ok hb i
    refine ⟨_, ((NoiseLaw.Has.one (k := ⟨b, 1, n, 0, 0⟩) hb).add (h.shl D)).mono rfl (Nat.le_of_eq (Nat.add_comm ..)), fun P Q p q => ?_⟩
    cases P with
    | zero => dsimp only; rw [un, ite_eq_left (by omega)]; omega
    | succ P => dsimp only; rw [Nat.succ_mul P, ite_eq_right (by omega), show P * D + D + Q - D = P * D + Q by omega]; exact Nat.le_trans (k P Q (by omega) q) (Nat.le_add_left ..)
/-- Multiplying the trinomial by the box sums its coefficients over quadrants. So the entries of the
product bound the tail probabilities Θ. -/
theorem tri_ok {α β : ℕ} {a a' : ℚ} (hb : 0 < b) (h : β ≤ α ∧ α ≤ S) (ea : a * S = α) (eb : a' * S = β) : ∀ m, ∃ x, NoiseLaw.Has b ⟨tri b D S α β m * (box b n D n).x, S ^ m * (n + 1)⟩ x ∧
    ∀ P Q, m ≤ P → m ≤ Q → both a a' m (P - n) (Q - n) * (S : ℚ) ^ m ≤ x (P * D + Q)
  | 0 => by
    obtain ⟨x, h, k⟩ := box_ok (n := n) (D := D) hb n
    refine ⟨x, h.mono (Nat.one_mul _) (Nat.le_of_eq (Nat.one_mul _).symm), fun P Q _ _ => ?_⟩
    rw [both, pow_zero, Rat.mul_one]; split
    · exact Rat.natCast_le_natCast.2 (k P Q (by omega) (by omega))
    · exact Rat.natCast_nonneg
  | m + 1 => by
    obtain ⟨x, u, k⟩ := tri_ok hb h ea eb m
    refine ⟨_, (((u.mul (S - α)).add ((u.mul (α - β)).shl D)).add ((u.mul β).shl (D + 1))).mono ?_ (Nat.le_of_eq ?_), fun P Q p q => ?_⟩
    · simp only [tri, V.mul, V.add, V.shl, Nat.pow_succ, Nat.shiftLeft_eq]; generalize (_ : ℕ) ^ m = y; grind
    · simp only [V.mul, V.add, V.shl, ← Nat.add_mul, Nat.pow_succ]; rw [show S - α + (α - β) + β = S by omega]; grind
    · obtain ⟨P, rfl⟩ : ∃ y, P = y + 1 := ⟨P - 1, by omega⟩
      obtain ⟨Q, rfl⟩ : ∃ y, Q = y + 1 := ⟨Q - 1, by omega⟩
      have k1 := mul_le_mul_of_nonneg_left (k (P + 1) (Q + 1) (by omega) (by omega)) (Rat.natCast_nonneg (a := S - α))
      have k2 := mul_le_mul_of_nonneg_left (k P (Q + 1) (by omega) (by omega)) (Rat.natCast_nonneg (a := α - β))
      have k3 := mul_le_mul_of_nonneg_left (k P Q (by omega) (by omega)) (Rat.natCast_nonneg (a := β))
      have e : (P + 1) * D = P * D + D := Nat.succ_mul ..
      rw [ite_eq_right (by omega), ite_eq_right (by omega), show (P + 1) * D + (Q + 1) - D = P * D + (Q + 1) by omega, show (P + 1) * D + (Q + 1) - (D + 1) = P * D + Q by omega, both,
        show P + 1 - n - 1 = P - n by omega, show Q + 1 - n - 1 = Q - n by omega, Rat.natCast_add, Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul, pow_succ]
      refine Rat.le_trans (le_of_eq ?_) (add_le_add (add_le_add k1 k2) k3)
      rw [Nat.cast_sub h.1, Nat.cast_sub h.2, ← ea, ← eb]; keep; lin
/-- In the packed table `X * U`, whose entries are at most `c`, the entry at `ix p q` is at least `φ
p q`. -/
def Up (b U : ℕ) (ix : ℕ → ℕ → ℕ) (X c : ℕ) (φ : ℕ → ℕ → ℚ) : Prop := ∃ x, NoiseLaw.Has b ⟨X * U, c⟩ x ∧ ∀ p q, φ p q ≤ x (ix p q)
/-- Such bounds add up, with weights of at most `S`. -/
theorem Up.sum {ix} {ω X : ℕ → ℕ} {c : ℕ} {φ : ℕ → ℕ → ℕ → ℚ} : ∀ K, (∀ i, i < K → ω i ≤ S ∧ Up b U ix (X i) c (φ i)) → Up b U ix (ns (fun i => ω i * X i) K) (K * (S * c)) fun p q => ∑ i ∈ Finset.range K, ω i * φ i p q
  | 0, _ => ⟨_, NoiseLaw.Has.nil.mono (Nat.zero_mul _) (Nat.zero_le _), fun _ _ => Rat.le_refl⟩
  | K + 1, h => by
    obtain ⟨x, u, k⟩ := Up.sum K fun i q => h i (by omega)
    obtain ⟨w, y, u', k'⟩ := h K (by omega)
    refine ⟨_, (u.add (u'.mul (ω K))).mono ((Nat.add_mul ..).trans (congrArg _ (Nat.mul_assoc ..))) ?_, fun p q => ?_⟩
    · show _ + _ ≤ (K + 1) * _; rw [Nat.succ_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ w) _
    · dsimp only; rw [Finset.sum_range_succ, Rat.natCast_add, Rat.natCast_mul]; exact add_le_add (k p q) (mul_le_mul_of_nonneg_left (k' p q) Rat.natCast_nonneg)
theorem yn_le (j k : ℕ) : N.yn j k ≤ 2 ^ N.s := by
  cases k with
  | zero => exact Nat.le_refl _
  | succ k => show cond _ _ _ ≤ _; cases k.blt N.cuts.length; exact Nat.zero_le _; exact Nat.sub_le ..
/-- `N.yn` is the numerator of `N.y`. -/
theorem yn_eq (j k : ℕ) : N.y j k * (2 ^ N.s : ℕ) = N.yn j k := by
  cases k with
  | zero => exact Rat.one_mul _
  | succ k =>
    show (if k < N.cuts.length then m1 (j * N.w k) else 0) * _ = ((cond (k.blt N.cuts.length) (2 ^ N.s - (2 ^ N.s - j * (N.cuts.getD k (0, 0, 0)).2.1)) 0 : ℕ) : ℚ)
    have p : (0 : ℚ) < (2 ^ N.s : ℕ) := Rat.natCast_pos.2 (Nat.two_pow_pos _)
    have e : j * N.w k * (2 ^ N.s : ℕ) = (j * (N.cuts.getD k (0, 0, 0)).2.1 : ℕ) := by rw [Rat.mul_assoc, Nums.w, sc_mul, Rat.natCast_mul]
    split
    · rw [Nat.blt_eq.mpr ‹_›, Bool.cond_true, m1, min_mul_of_nonneg _ _ p.le, e, one_mul,
        Nat.sub_sub_eq_min, Nat.cast_min, min_comm]
    · rw [show k.blt N.cuts.length = false from Bool.eq_false_iff.2 fun q => ‹¬ _› (Nat.blt_eq.mp q), Rat.zero_mul]; rfl
/-- The entries of `pairs` times `box` bound the double sums over the thresholds in the paper's W_j,
after scaling. -/
theorem pairs_ok {j : ℕ} (hb : 0 < b) (hy : ∀ k, N.yn j (k + 1) ≤ N.yn j k) (hv : ∀ k k', k' ≤ k → k ≤ N.cuts.length → N.vn k' ≤ N.vn k) :
    Up b (box b n D n).x (fun p q => (p + n) * D + (q + n)) (pairs N b D j n) ((N.cuts.length + 1) * (2 ^ N.s * ((N.cuts.length + 1) * (2 ^ N.s * ((2 ^ N.s) ^ n * (n + 1)))))) fun p q => (∑ k ∈ Finset.range (N.cuts.length + 1), ∑ k' ∈ Finset.range (N.cuts.length + 1), (N.y j k - N.y j (k + 1)) * (N.y j k' - N.y j (k' + 1)) * both (N.v k) (N.v (min k k')) n p q) * ((2 ^ N.s : ℕ) : ℚ) ^ (n + 2) := by
  have e : pairs N b D j n = ns (fun k => (N.yn j k - N.yn j (k + 1)) * ns (fun k' => N.om j k k' * tri b D (2 ^ N.s) (N.vn k) (N.vn k') n) (k + 1)) (N.cuts.length + 1) :=
    congrArg (ns · _) (funext fun k => by simp only [force_eq]; cases N.yn j k - N.yn j (k + 1); exact (Nat.zero_mul _).symm; rfl)
  have top : N.vn N.cuts.length = 2 ^ N.s := by rw [Nums.vn, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_refl _)]; rfl
  obtain ⟨x, u, w⟩ := Up.sum (S := 2 ^ N.s) (b := b) (U := (box b n D n).x) (ix := fun p q => (p + n) * D + (q + n)) (ω := fun k => N.yn j k - N.yn j (k + 1)) (c := (N.cuts.length + 1) * (2 ^ N.s * ((2 ^ N.s) ^ n * (n + 1))))
    (φ := fun k p q => ∑ k' ∈ Finset.range (k + 1), N.om j k k' * (both (N.v k) (N.v k') n p q * ((2 ^ N.s : ℕ) : ℚ) ^ n)) (N.cuts.length + 1) fun k q => ⟨Nat.le_trans (Nat.sub_le ..) (yn_le ..), by
      obtain ⟨x, u, w⟩ := Up.sum (S := 2 ^ N.s) (b := b) (U := (box b n D n).x) (ix := fun p q => (p + n) * D + (q + n)) (ω := N.om j k) (X := fun k' => tri b D (2 ^ N.s) (N.vn k) (N.vn k') n) (c := (2 ^ N.s) ^ n * (n + 1))
        (φ := fun k' p q => both (N.v k) (N.v k') n p q * ((2 ^ N.s : ℕ) : ℚ) ^ n) (k + 1) fun k' q' => ⟨by unfold Nums.om; cases k'.blt k; exact yn_le ..; exact Nat.le_trans (Nat.sub_le ..) (yn_le ..), by
          obtain ⟨x, u, w⟩ := tri_ok (n := n) (D := D) hb ⟨hv k k' (by omega) (by omega), top ▸ hv _ k (by omega) (Nat.le_refl _)⟩ (sc_mul _ N.s) (sc_mul _ N.s) n
          exact ⟨x, u, fun p q => by have := w (p + n) (q + n) (by omega) (by omega); rwa [Nat.add_sub_cancel, Nat.add_sub_cancel] at this⟩⟩
      exact ⟨x, u.mono rfl (Nat.mul_le_mul_right _ q), w⟩⟩
  refine ⟨x, e ▸ u, fun p q => Rat.le_trans (le_of_eq ?_) (w p q)⟩
  dsimp only
  rw [Rat.mul_comm, Finset.mul_sum]
  refine sum_range_congr _ fun k o => ?_
  obtain ⟨d, o⟩ := Nat.le.dest (Nat.le_of_lt o)
  have z : N.y j (k + d) = 0 := by rw [o]; exact ite_eq_right (Nat.lt_irrefl _)
  rw [← o, Finset.sum_range_add, Finset.sum_range_succ, sum_range_congr (f := fun i => _ * both _ (N.v (min k (k + i))) n p q) (g := fun i => (N.y j (k + i) - N.y j (k + (i + 1))) * ((N.y j k - N.y j (k + 1)) * both (N.v k) (N.v k) n p q)) d fun i _ => by
    rw [Nat.min_eq_left (Nat.le_add_right ..), Rat.mul_comm (N.y j k - _), Rat.mul_assoc]; rfl, tele fun i => N.y j (k + i), z, Rat.mul_add, Rat.mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine sum_range_congr _ fun i w => ?_
    rw [Nums.om, Nat.blt_eq.mpr w, Bool.cond_true, Nat.cast_sub (hy _), Nat.cast_sub (hy _), Nat.min_eq_right (Nat.le_of_lt w), pow_succ, pow_succ]; simp only [← yn_eq]; keep; lin
  · rw [Nums.om, show k.blt k = false from Bool.eq_false_iff.2 fun q => Nat.lt_irrefl _ (Nat.blt_eq.mp q), Bool.cond_false, Nat.cast_sub (hy _), pow_succ, pow_succ, Nat.add_zero]; simp only [← yn_eq]; keep; lin
end ShannonKEM.ReedSolomon
