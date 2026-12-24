import ShannonKEM.DecryptionFailures.NoiseWeight.Taylor.Expansion
/-! This file bounds the distribution of the noise weight in one component, for every key that
passes the overlap test and whose total overlap lies in a given range. The main result, `noise`,
shows that a bound derived by the rules `Bd` for the Taylor expansion gives, for all such keys, an
upper bound on the probability that a sender's vector, uniform among those of weight `t`, produces
noise of weight `v`. -/
noncomputable section
namespace ShannonKEM.Slots.Taylor
open Classical Counting Basic NoiseLaw Scheme
variable {κ : Type} [Fintype κ] {l ta t v Q a z : ℕ} {K : OverlapBounds} {V : List (Fin l)} {ψ : (Fin l → Bit) → ℚ} {W W' : ℕ → ℚ} {u : Table (Fin l) κ} {r : ℚ}
/-- The number of ordered pairs of different indices with the property `p`. -/
theorem twos (p : Fin l → Prop) : (∑ i, ∑ k, ind (p i) * ind (p k) * ind (i ≠ k)) = 2 * Nat.choose (cn p) 2 := by
  have x := cast_choose_succ (cn p) 0
  have y := cast_choose_succ (cn p) 1
  have e (a b c : ℚ) : a * b * (1 - c) = a * (b - b * c) := by keep; lin
  rw [Fintype.sum_congr _ (fun i => ind (p i) * (cn p - 1)) fun i => ?_, ← Finset.sum_mul, ← cn_eq]
  · simp only [Nat.choose_zero_right, Rat.natCast_ofNat, Nat.reduceAdd] at x y; keep x y; lin
  have s : (∑ k, ind (p k) * ind (i = k)) = ind (p i) := (Fintype.sum_eq_single i fun k q => by rw [ind_neg (p := i = k) (Ne.symm q), Rat.mul_zero]).trans
    (by show ind (p i) * ind (i = i) = _; rw [ind_pos (p := i = i) rfl, Rat.mul_one])
  simp only [ne_eq, ind_not, e, ← Finset.mul_sum, Finset.sum_sub_distrib, s, ← cn_eq]
  by_cases q : p i
  · rw [ind_pos q]
  · rw [ind_neg q, Rat.zero_mul, Rat.zero_mul]
/-- `Rule` bounds the correction for a real key. The bound for each position is linear in four
counts, and the range of total overlap and the overlap test limit their sums over all positions. -/
theorem rule (hu : ∀ i, (cn fun x => u i x = 1) = t) (hQ : K.B1 ≤ Nat.card κ + l * t + Q) (hb : InRange K a z u) (n : V.Nodup) (h : Up ψ W V.length 5) (h' : Up (fun σ => -1 * ψ σ) W' V.length 5)
    (ok : Rule l Q K.B2 K.B3 a z V.length W W' r) : d V (E (fun x i => u i x) (Nat.card κ) t ψ) ≤ r := by
  obtain ⟨a0, a1, a2, a3, ⟨p1, p2, p3⟩, ⟨r1, r2⟩, ok⟩ := ok
  obtain ⟨test, b1, b2⟩ := hb
  obtain ⟨h5, top, ho, hc⟩ := passesOverlapTest_iff_passes.1 test
  have e : E (fun x i => u i x) (Nat.card κ) t ψ = fun σ => ∑ x, Ex (fun i => u i x) ψ σ := funext fun σ => by
    simp only [Ex, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← cn_eq, hu, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_const_eq_mul_card, Nat.card_fin, E, A, Y]
    ring
  have pt (x) : d V (Ex (fun i => u i x) ψ) ≤ a0 * (onesAt u x * (onesAt u x - 1) / 2 : ℕ) + a1 * (2 ^ onesAt u x - 1 - mu u x) +
      a2 * ((cn fun i => i ∈ V ∧ u i x = 1 : ℕ) * ind (2 ≤ onesAt u x)) + a3 / 2 * (2 * Nat.choose (cn fun i => i ∈ V ∧ u i x = 1) 2) := by
    have c1 := (onesAt_eq u x).trans (cn_split (fun i => u i x = 1) (· ∈ V))
    have c2 := cn_split (· ∈ V) fun i => u i x = 1
    have c3 := cn_split (¬ · ∈ V) fun i => u i x = 1
    have c4 := cn_le (· ∈ V)
    rw [cn_congr fun _ => And.comm, cn_not, Nat.card_fin] at c3
    rw [cn_congr fun _ => And.comm] at c2
    rw [cn_mem V n] at c2 c3 c4
    have c5 := h5 x
    refine Rat.le_trans (place n rfl rfl (by omega) h h') ?_
    have ⟨y1, y2⟩ := (by decide +kernel : ∀ m, m < 6 → m * (m - 1) / 2 = Nat.choose m 2 ∧ (2 : ℚ) ^ m - 1 - m = Slots.bend m) _ (Nat.lt_succ_of_le c5)
    rw [y1, ← onesAt_eq_mu, y2, c1, Nat.add_comm]
    rw [c1] at c5
    generalize (cn fun i => i ∈ V ∧ u i x = 1) = k at *; generalize (cn fun i => ¬ i ∈ V ∧ u i x = 1) = p at *
    by_cases q : 2 ≤ p + k
    · have := ok p k (by omega) (by omega) q (by omega)
      rw [ind_pos q]; generalize spot _ _ _ _ = y at *; keep this; lin
    · rw [ind_neg q]
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : p = 0 ∧ k = 0 ∨ p = 1 ∧ k = 0 ∨ p = 0 ∧ k = 1 := by omega
      all_goals simp [spot, far, Nat.choose, Slots.bend]
      all_goals keep; lin
  have s2 : (∑ x, ((cn fun i => i ∈ V ∧ u i x = 1 : ℕ) : ℚ) * ind (2 ≤ onesAt u x)) ≤ K.B2 * V.length := by
    rw [← cn_mem V n]
    simp only [cn_eq, Finset.sum_mul, Finset.mul_sum, ind_and, Rat.mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.mul_sum, Rat.mul_comm (K.B2 : ℚ)]
    simp only [← ind_and, ← cn_eq]
    exact mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 (ho i)) (ind_nonneg _)
  have s3 : (∑ x, (2 : ℚ) * Nat.choose (cn fun i => i ∈ V ∧ u i x = 1) 2) ≤ 2 * Nat.choose V.length 2 * K.B3 := by
    rw [← cn_mem V n]
    simp only [← twos, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Fintype.sum_congr _ (fun x => ind (i ∈ V) * ind (k ∈ V) * ind (i ≠ k) * ind (u i x = 1 ∧ u k x = 1)) fun x => by simp only [ind_and]; keep; lin, ← Finset.mul_sum, ← cn_eq]
    by_cases q : i ≠ k
    · exact mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 (hc i k q)) (Rat.mul_nonneg (Rat.mul_nonneg (ind_nonneg _) (ind_nonneg _)) (ind_nonneg _))
    · rw [ind_neg q, Rat.mul_zero, Rat.zero_mul, Rat.zero_mul]
  have s1 := Rat.le_trans top (Rat.natCast_le_natCast.2 hQ)
  rw [Rat.natCast_add, Rat.natCast_add, Rat.natCast_mul] at s1
  rw [e, d_sum]
  refine Rat.le_trans (Finset.sum_le_sum fun i _ => pt i) ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum _ _ a0, ← Finset.mul_sum _ _ a1, ← Finset.mul_sum _ _ a2, ← Finset.mul_sum _ _ (a3 / 2), Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_mu hu, ← cast_card_eq_sum, ← totalOverlap]
  have t1 := mul_le_mul_of_nonneg_left s1 p1
  have t2 := mul_le_mul_of_nonneg_left s2 p2
  have t3 := mul_le_mul_of_nonneg_left s3 p3
  have t0 : a0 * totalOverlap u ≤ a0 * a ∨ a0 * totalOverlap u ≤ a0 * z := (Rat.le_total (a := a0) (b := 0)).imp (fun q => by have := mul_le_mul_of_nonneg_left b1 (show 0 ≤ -a0 by keep q; lin); keep this; lin) (mul_le_mul_of_nonneg_left b2 ·)
  generalize a0 * totalOverlap u = x0 at *; generalize (∑ x, (2 : ℚ) ^ onesAt u x) = x1 at *
  generalize (∑ x, ((cn fun i => i ∈ V ∧ u i x = 1 : ℕ) : ℚ) * ind (2 ≤ onesAt u x)) = x2 at *; generalize (∑ x, (2 : ℚ) * Nat.choose (cn fun i => i ∈ V ∧ u i x = 1) 2) = x3 at *
  keep r1 r2 t0 t1 t2 t3; rcases t0 with t0 | t0 <;> lin
/-- Every bound that `Bd` derives holds for the differences of the corresponding remainder of the
expansion. -/
theorem sound (hu : ∀ i, (cn fun x => u i x = 1) = ta) (hQ : K.B1 ≤ Nat.card κ + l * ta + Q) (hb : InRange K a z u) {j s m w} (h : Bd (Nat.card κ) l ta t v Q K.B2 K.B3 a z j s m w) :
    ∀ V : List (Fin l), V.Nodup → V.length = m → sgn s * d V (ρ (Nat.card κ) ta (fun x i => u i x) (fun σ => ind (NoiseLaw.wt σ = v)) (t + 2 - j) t) ≤ w := by
  induction h with
  | @start j _ _ _ p q => intro V _ _; rw [show t + 2 - j = t + 1 - j + 1 by omega, vanish _ _ _ _ _ _ (by omega), d_mul, Rat.zero_mul, Rat.mul_zero]; exact q
  | void p => intro V n e; have := cn_le (· ∈ V); rw [cn_mem V n] at this; omega
  | @step i s _ w w' r W p _ _ ok e h1 h2 =>
    intro V n y
    subst y
    rw [show t + 2 - (i + 1) = t - i + 1 by omega] at h1
    have i0 := Rat.natCast_nonneg (a := t - i)
    have x2 := mul_le_mul_of_nonneg_left (h2 V n rfl) (Rat.mul_nonneg i0 (show (0 : ℚ) ≤ (t - i : ℕ) + 1 by keep i0; lin))
    rw [show t + 2 - i = t - i + 2 by omega] at x2
    rw [Nat.add_sub_add_right, expand]
    generalize ρ (κ := κ) _ _ _ _ (t - i + 1) t = f at h1 ⊢
    have x1 := rule (ψ := fun σ => sgn s * f σ) hu hQ hb n (fun k q X b c => (d_mul ..).symm ▸ h1 s k q X b c) (fun k q X b c => by
      rw [d_mul, d_mul, ← Rat.mul_assoc, show -1 * sgn s = sgn (!s) by cases s <;> decide +kernel]; exact h1 _ k q X b c) ok
    rw [show E (fun x i => u i x) (Nat.card κ) ta (fun σ => sgn s * f σ) = fun σ => sgn s * E (fun x i => u i x) (Nat.card κ) ta f σ from funext fun σ => by simp only [E, A, Y_mul]; keep; lin, d_mul] at x1
    simp only [am, d_add, d_mul]
    rw [d_q _ _ _ V n, Nat.sub_sub_self p, Nat.choose_symm p]
    rw [← Nat.cast_sub p] at e
    generalize d V (E (κ := κ) _ _ _ _) = x at *; generalize d V (ρ (κ := κ) _ _ _ _ _ _) = y at *
    keep e x1 x2; lin
/-- The last of these bounds, with no differences taken, bounds the probability of the noise weight
`v`. -/
theorem noise : Noise := fun n l ta t v Q a z K w ht hQ h κ _ hκ u hu hb => by
  subst hκ
  have x := sound hu hQ hb h [] .nil rfl
  have := word_ne ht
  rw [Nat.sub_self, words ta u fun w => ind (w = v), d, show S (κ := κ) t _ = _ from (sum_word _).symm, sum_avg] at x
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← card_ch]
  refine Rat.le_trans (le_of_eq ?_) x
  rw [show (avg fun f : OfWeight κ t => val u (fun w => ind (w = v)) (fun _ => 0) f.1) = Pr fun f : OfWeight κ t => noiseWeight u f.1 = v from
    avg_congr fun f => congrArg (fun w => ind (w = v)) (cn_congr fun i => iff_of_eq (congrArg (· = 1) (zero_add _))), show sgn true = 1 from rfl]
  generalize Pr _ = y; keep; lin
end ShannonKEM.Slots.Taylor
