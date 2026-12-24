import PinRowChecker

/-! A faster form of Row.blk for the kernel: terms that round to 1 are recognised by their exponents. -/
namespace SampledLists.Row
variable (r : Row)
lemma up_one {x y p q k : ℕ} (h : x < 2 ^ k) (hk : k ≤ 400) (e : p + k ≤ q) : up x y p q ≤ 1 := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp [up]
  rw [up, show p - q = 0 by omega, pow_zero, mul_one, Nat.div_eq_of_lt
    (h.trans_le ((Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.le_mul_of_pos_left _ hy)))]
def termF (s1 σ u : ℕ) : ℕ := fc (r.a.sub u) fun x => fc (s1.sub (x.sub r.κ)) fun d => fc (r.κ.add (s1.sub d)) fun y =>
  fc (x.sub y) fun z => fc ((((te r.CN y).add (te r.FU y)).add (te r.FU z)).add (r.L.mul d)) fun P =>
    Bool.rec (Bool.rec (r.term σ u) 1 (Nat.ble (P.add 192) ((te r.FL x).add (r.lτ.add r.S)))) 1
      (Nat.ble ((P.add (te r.NU u)).add 256) ((te r.FL x).add (((r.L.mul r.η).mul (σ.add u)).add r.S)))
lemma term_le (σ u) : r.term σ u ≤ r.termF (2 * σ + 1) σ u := by
  have t : ∀ T i, tm T i < 2 ^ 64 := fun T i => Nat.mod_lt _ (by positivity)
  have t3 : ∀ a b c d e f, tm a b * tm c d * tm e f < 2 ^ 192 := fun _ _ _ _ _ _ =>
    (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (t _ _) (t _ _)) (t _ _)).trans_eq (by norm_num)
  have m : 2 * σ + 1 - (2 * σ + 1 - (r.a - u - r.κ)) = r.mm σ u := by unfold mm; omega
  have d : 2 * σ + 1 - (r.a - u - r.κ) = 2 * σ + 1 - r.mm σ u := by unfold mm; omega
  simp only [termF, fc_eq, Nat.sub_eq, Nat.add_eq, Nat.mul_eq]
  rw [m, d]
  cases h : Nat.ble _ (_ + (_ * _ + _))
  · cases h' : Nat.ble _ _
    · exact le_rfl
    · simp only [term, fc_eq]
      exact (min_le_left _ _).trans (up_one (k := 192) (by rw [mul_one]; exact t3 ..) (by omega) (Nat.le_of_ble_eq_true h'))
  · simp only [term, fc_eq]
    exact (min_le_right _ _).trans (up_one (k := 256) ((Nat.mul_lt_mul'' (t3 ..) (t _ _)).trans_eq (by norm_num)) (by omega)
      (by have := Nat.le_of_ble_eq_true h; omega))
def sumF (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec 0 (fun i s => s.add (f i)) n
def blkF (b : ℕ) : Bool := Nat.ble
  (sumF (fun i => fc (r.g * b + i) fun σ => fc (2 * σ + 1) fun s1 => sumF (r.termF s1 σ) (r.t0 - σ)) r.g) (tv r.RH b)
theorem blk_of {b} (h : r.blkF b = true) : r.blk b = true := by
  have e : sumF = sumN := rfl
  simp only [blkF, blk, e, sumN_eq, fc_eq, Nat.ble_eq] at h ⊢
  exact le_trans (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => r.term_le _ _) h
end SampledLists.Row
