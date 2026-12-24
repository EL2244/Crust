import ShannonKEM.DecryptionFailures.NoiseWeight.Coarse.Conditions
/-! This file defines the sum `S j G` of a function over the vectors of weight `j`, and relates the
sums for neighbouring weights by adding or removing one error (`S_up` and `S_down`). For a function
of the noise weight whose second differences are suitably bounded above, `place` bounds its value
after one more error. -/
noncomputable section
namespace ShannonKEM.NoiseLaw
open Classical Counting Basic
variable {κ : Type} [Fintype κ] {j l o : ℕ} {G G' : (κ → Bit) → ℚ}
/-- The number of ones. -/
def wt (f : κ → Bit) : ℕ := cn fun x => f x = 1
/-- The sum of `G` over the vectors of weight `j`. -/
def S (j : ℕ) (G : (κ → Bit) → ℚ) : ℚ := ∑ f, ind (wt f = j) * G f
/-- The vector `f` with position `x` flipped. -/
def tog (f : κ → Bit) (x : κ) : κ → Bit := Function.update f x (f x + 1)
theorem tog_tog (f : κ → Bit) (x : κ) : tog (tog f x) x = f := funext fun y => by
  by_cases q : y = x <;> simp only [tog, Function.update_apply, q, ite_true, ite_false, add_assoc, CharTwo.add_self_eq_zero, add_zero]
/-- Flipping position `x` flips the noise bit of each vector that has a one there. -/
theorem dot_tog (a f : κ → Bit) (x : κ) : a ⬝ᵥ tog f x = (a ⬝ᵥ f) + a x :=
  (by decide : ∀ u v c d : Bit, u + c * d = v + c * (d + 1) → u = v + c) _ _ _ _ (sum_set (fun y z => a y * z) f x (f x + 1))
theorem cn_pos {p : κ → Prop} {x : κ} (h : p x) : 0 < cn p :=
  Finite.card_pos_iff.2 ⟨x, h⟩
theorem wt_zero {f : κ → Bit} (h : wt f = 0) (x : κ) : f x = 0 := ne1 fun q => Nat.ne_of_gt (cn_pos (p := fun x => f x = 1) q) h
theorem S_le (h : ∀ f, wt f = j → G f ≤ G' f) : S j G ≤ S j G' := Finset.sum_le_sum fun f _ => by
  by_cases q : wt f = j
  · exact mul_le_mul_of_nonneg_left (h f q) (ind_nonneg _)
  · rw [ind_neg q, Rat.zero_mul, Rat.zero_mul]
theorem S_congr (h : ∀ f, wt f = j → G f = G' f) : S j G = S j G' := Rat.le_antisymm (S_le fun f q => le_of_eq (h f q)) (S_le fun f q => le_of_eq (h f q).symm)
theorem S_mul (c : ℚ) (G : (κ → Bit) → ℚ) : (S j fun f => c * G f) = c * S j G := by
  rw [S, S, Finset.mul_sum]; exact Fintype.sum_congr _ _ fun f => by ring
theorem S_add (G G' : (κ → Bit) → ℚ) : (S j fun f => G f + G' f) = S j G + S j G' := by rw [S, S, S, ← Finset.sum_add_distrib]; exact Fintype.sum_congr _ _ fun f => Rat.mul_add ..
/-- Only the zero vector has weight 0. -/
theorem S_zero (G : (κ → Bit) → ℚ) : S 0 G = G fun _ => 0 :=
  (Fintype.sum_eq_single (fun _ => 0) fun f q => by rw [ind_neg fun z => q (funext (wt_zero z)), Rat.zero_mul]).trans (by
    rw [ind_pos (Rat.natCast_inj.1 (by rw [wt, cn_eq]; exact Fintype.sum_eq_zero _ fun _ => ind_neg (show (0 : Bit) ≠ 1 by decide))), Rat.one_mul])
/-- A vector of weight `j + 1` with a marked one is the same as a vector of weight `j` with a marked
zero. -/
theorem pairs (G : (κ → Bit) → κ → ℚ) : (S (j + 1) fun f => ∑ x, ind (f x = 1) * G f x) = S j fun f => ∑ x, ind (f x = 0) * G (tog f x) x := by
  simp only [S, Finset.mul_sum]
  refine Finset.sum_comm.trans (Eq.trans (Fintype.sum_congr _ _ fun x => ?_) Finset.sum_comm.symm)
  refine ((Function.Involutive.bijective (f := fun f => tog f x) fun f => tog_tog f x).sum_comp _).symm.trans (Fintype.sum_congr _ _ fun f => ?_)
  rw [show tog f x x = f x + 1 from Function.update_self ..]
  rcases F01 (f x) with q | q
  · have := sum_set (fun _ z => ind (z = (1 : Bit))) f x (f x + 1)
    rw [← cn_eq, ← cn_eq, ind_neg (by rw [q]; decide), ind_pos (by rw [q]; rfl), Rat.add_zero, ← Nat.cast_succ, Rat.natCast_inj] at this
    rw [show wt (tog f x) = wt f + 1 from this, ind_congr Nat.add_right_cancel_iff, ind_pos q, ind_pos (p := f x + 1 = 1) (by rw [q]; rfl)]
  · rw [ind_neg (p := f x + 1 = 1) (by rw [q]; decide), ind_neg (p := f x = 0) (by rw [q]; decide)]; simp only [Rat.zero_mul, Rat.mul_zero]
theorem ind01 (a : Bit) : ind (a = 0) = 1 - ind (a = 1) := by rw [← ind_not]; exact ind_congr (by revert a; decide)
/-- Adding an error in all possible ways reaches each vector of weight `j + 1` exactly `j + 1`
times. -/
theorem S_up (G : (κ → Bit) → ℚ) : (j + 1) * S (j + 1) G = S j fun f => ∑ x, ind (f x = 0) * G (tog f x) := by
  rw [← pairs fun f _ => G f, ← S_mul]
  exact S_congr fun f q => by rw [← Finset.sum_mul, ← cn_eq, ← Nat.cast_add_one, ← q]; rfl
/-- Removing an error in all possible ways reaches each vector of weight `j` once for each of its
zeros. -/
theorem S_down (G : (κ → Bit) → ℚ) : (S (j + 1) fun f => ∑ x, ind (f x = 1) * G (tog f x)) = (Nat.card κ - j) * S j G := by
  rw [pairs fun f x => G (tog f x), ← S_mul]
  exact S_congr fun f q => by simp only [tog_tog, ind01]; rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← cast_card_eq_sum, ← cn_eq, ← q]; rfl
/-- The number of common ones. If an error flips the noise bits `c`, so many of the bits `σ` go from
1 to 0. -/
def both (c σ : Fin l → Bit) : ℕ := cn fun i => c i = 1 ∧ σ i = 1
/-- How the weight changes when the bits `c` of `σ` are flipped: `p` bits go from 0 to 1, and `ρ`
stay 1. -/
theorem parts (σ c : Fin l → Bit) : ∃ p ρ, wt σ = both c σ + ρ ∧ (wt fun i => σ i + c i) = p + ρ ∧ wt c = both c σ + p ∧ wt σ + p ≤ l :=
  ⟨cn fun i => ¬ σ i = 1 ∧ c i = 1, cn fun i => ¬ c i = 1 ∧ σ i = 1, cn_split _ fun i => c i = 1,
    (cn_split (fun i => σ i + c i = 1) fun i => c i = 1).trans (congr (congrArg _ (cn_congr fun i => by generalize σ i = u; generalize c i = v; revert u v; decide))
      (cn_congr fun i => by generalize σ i = u; generalize c i = v; revert u v; decide)),
    (cn_split _ fun i => σ i = 1).trans (congrArg (· + _) (cn_congr fun _ => And.comm)),
    Nat.le_trans (Nat.le_of_eq ((cn_split _ fun i => σ i = 1).trans (congr (congrArg _ (cn_congr fun i => by generalize σ i = u; generalize c i = v; revert u v; decide))
      (cn_congr fun i => by generalize σ i = u; generalize c i = v; revert u v; decide))).symm) (cn_le fun i => σ i = 1 ∨ c i = 1)⟩
/-- The multiplicities of the positions add up to `l o`. -/
theorem sum_mu {u : Table (Fin l) κ} (h : ∀ i, (cn fun x => u i x = 1) = o) : (∑ x, (mu u x : ℚ)) = l * o := by
  simp only [mu, cn_eq]; rw [Finset.sum_comm]; simp only [← cn_eq, h]; rw [sum_const_eq_mul_card, Nat.card_fin, Rat.mul_comm]
/-- Over all positions, each noise bit that is 1 is flipped `o` times. -/
theorem sum_both {u : Table (Fin l) κ} (h : ∀ i, (cn fun x => u i x = 1) = o) (σ : Fin l → Bit) : (∑ x, (both (fun i => u i x) σ : ℚ)) = o * wt σ := by
  simp only [both, cn_eq, ind_and]; rw [Finset.sum_comm]; simp only [← Finset.sum_mul, ← cn_eq, h]; rw [← Finset.mul_sum, ← cn_eq]; rfl
/-- A discrete Taylor bound for a sequence whose second differences are at most `d + z i`, where `z`
at most doubles in each step. -/
theorem bend (s z : ℕ → ℚ) (d : ℚ) (n : ℕ) (h : ∀ i, i + 2 ≤ n → s (i + 2) + s i ≤ 2 * s (i + 1) + d + z i) (hz : ∀ i, i < n → z (i + 1) ≤ 2 * z i) : ∀ m, m ≤ n →
    z m ≤ 2 ^ m * z 0 ∧ (m < n → s (m + 1) - s m ≤ s 1 - s 0 + m * d + (2 ^ m - 1) * z 0) ∧ s m ≤ s 0 + m * (s 1 - s 0) + d / 2 * (m * (m - 1)) + (2 ^ m - 1 - m) * z 0
  | 0, _ => by simp only [pow_zero, Rat.natCast_ofNat, Nat.zero_add]; exact ⟨by keep; lin, fun _ => by keep; lin, by keep; lin⟩
  | m + 1, q => by
    obtain ⟨a, b, c⟩ := bend s z d n h hz m (by omega)
    have b := b q
    have f := hz m q
    rw [pow_succ, Nat.cast_succ]
    generalize (2 : ℚ) ^ m = Y at *
    exact ⟨by keep a f; lin, fun r => by have e := h m r; show s (m + 2) - _ ≤ _; keep a b e; lin, by keep b c; lin⟩
/-- A bound on `W n` for a position where `m = k + p` secret vectors have a one, of which `p` have
noise bit 0 and `k` have noise bit 1. An error in this position changes the weight of the noise from
`w` to `n = w + p - k`. -/
theorem place {W v g y : ℕ → ℚ} {δ η : ℚ} {w n : ℕ} (h1 : ∀ w, w + 2 ≤ l → W (w + 2) + W w ≤ 2 * W (w + 1) + δ + y w ∧ W (w + 2) + W w ≤ 2 * W (w + 1) + δ + y (w + 2))
    (h2 : ∀ w, w < l → W (w + 1) ≤ v w ∧ W w + g (w + 1) ≤ v (w + 1) ∧ y (w + 1) ≤ 2 * y w ∧ y w ≤ 2 * y (w + 1)) (y0 : 0 ≤ y w) (h3 : g w + η + 2 * W w ≤ 2 * v w + δ + y w) (h4 : η ≤ 2 * δ + 3 * y w) :
    ∀ p k m : ℕ, n + k = w + p → m = k + p → k ≤ w → w + p ≤ l → W n ≤ W w + m * (v w - W w) - k * g w + (2 ^ m - 1 - m) * y w + δ / 2 * (m * (m - 1)) - η * (k * (m - k))
  | 0, 0, m, a, b, _, _ => by rw [show n = w from a, b]; simp only [Nat.add_zero, pow_zero, Rat.natCast_ofNat]; keep; lin
  | p + 1, 0, m, a, b, _, d => by
    have e : W (w + m) ≤ W w + m * (W (w + 1) - W w) + δ / 2 * (m * (m - 1)) + (2 ^ m - 1 - m) * y w :=
      (bend (fun i => W (w + i)) (fun i => y (w + i)) δ (l - w) (fun i q => (h1 (w + i) (by omega)).1) (fun i q => (h2 (w + i) (by omega)).2.2.1) m (by omega)).2.2
    have f := mul_le_mul_of_nonneg_left (h2 w (by omega)).1 (Rat.natCast_nonneg (a := m))
    rw [show n = w + m by omega, Rat.natCast_ofNat]; generalize (2 : ℚ) ^ m = Y at *; keep e f; lin
  | 0, k + 1, m, a, b, c, d => by
    have e : W (w - m) ≤ W w + m * (W (w - 1) - W w) + δ / 2 * (m * (m - 1)) + (2 ^ m - 1 - m) * y w :=
      (bend (fun i => W (w - i)) (fun i => y (w - i)) δ w (fun i q => by
        have := (h1 (w - (i + 2)) (by omega)).2
        rwa [show w - (i + 2) + 2 = w - i by omega, show w - (i + 2) + 1 = w - (i + 1) by omega, Rat.add_comm] at this) (fun i q => by
        have := (h2 (w - (i + 1)) (by omega)).2.2.2
        rwa [show w - (i + 1) + 1 = w - i by omega] at this) m (by omega)).2.2
    have f := mul_le_mul_of_nonneg_left (h2 (w - 1) (by omega)).2.1 (Rat.natCast_nonneg (a := m))
    rw [show w - 1 + 1 = w by omega] at f
    rw [show n = w - m by omega, show k + 1 = m from b.symm]; generalize (2 : ℚ) ^ m = Y at *; keep e f; lin
  | p + 1, k + 1, m, a, b, c, d => by
    have e := place (n := n) h1 h2 y0 h3 h4 p k (k + p) (by omega) rfl (by omega) (by omega)
    have f := mul_le_mul_of_nonneg_left (two_le (d := 0) Rat.le_refl (by decide) (k + p)).1 y0
    have f' := mul_le_mul_of_nonneg_left h4 (Rat.natCast_nonneg (a := k + p))
    rw [show m = k + p + 1 + 1 by omega, pow_succ, pow_succ, Nat.cast_succ, Nat.cast_succ, Nat.cast_succ]
    generalize (2 : ℚ) ^ (k + p) = Y at *; generalize ((k + p : ℕ) : ℚ) = M at *; keep e f f' h3; lin
end ShannonKEM.NoiseLaw
