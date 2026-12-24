import ShannonKEM.DecryptionFailures.KeyClasses.ProductsOverPositions
import ShannonKEM.DecryptionFailures.KeyClasses.SharedPositions
import ShannonKEM.Background.ComputableBinomials
/-! This file bounds the upper tail of the sum of `g (ν x)` over all positions `x`, where `g` is
nondecreasing and `ν x` is the multiplicity of `x` among `l` independent uniform vectors of weight
`t`. Taking one vector at a time, it shows that the mean of the product over all positions of a
nonnegative nondecreasing function of the multiplicity is at most its value for independent binomial
multiplicities. Markov's inequality then gives the main result, `heavy`: under the numerical
condition `Heavy`, the sum exceeds `Q` with probability at most `ε`. -/
noncomputable section
namespace ShannonKEM.Slots
open Classical Counting Basic Overlaps
variable {κ : Type} [Fintype κ] {t l Q : ℕ} {p y z ε : ℚ}
attribute [local irreducible] avg
/-- One vector of weight `j` does no more than independent bits of the same density. -/
theorem word1 {j : ℕ} (hj : j < Nat.card κ) {a b : κ → ℚ} (h : ∀ x, 0 ≤ a x ∧ a x ≤ b x) :
    (avg fun f : OfWeight κ j => ∏ x, if f.1 x = 1 then b x else a x) ≤
      ∏ x, (a x + j / Nat.card κ * (b x - a x)) := by
  induction j generalizing a with
  | zero => simpa using start fun f : κ → Bit => ∏ x, if f x = 1 then b x else a x
  | succ j ih =>
    have room : (j : ℚ) + 1 ≤ Nat.card κ := mod_cast hj.le
    have free : (0 : ℚ) < Nat.card κ - j := by linarith
    -- The last one falls on each free position with probability `z`.
    obtain ⟨z, hz⟩ : ∃ z, z = ((Nat.card κ : ℚ) - j)⁻¹ := ⟨_, rfl⟩
    have z0 : 0 ≤ z := hz ▸ inv_nonneg.2 free.le
    have z1 : z ≤ 1 := hz ▸ inv_le_one_of_one_le₀ (by linarith)
    refine (step (Φ := fun f => ∏ x, if f x = 1 then b x else a x)
      (Ψ := fun f => ∏ x, if f x = 1 then b x else a x + z * (b x - a x)) (by omega) fun f => ?_).trans
      ((ih (by omega) fun x => ?_).trans_eq (Finset.prod_congr rfl fun x _ => ?_))
    · obtain ⟨c, hc⟩ : ∃ c : κ → ℚ, ∀ x, c x = if f.1 x = 1 then b x else a x := ⟨_, fun _ => rfl⟩
      have one (x) : (ind (f.1 x = 0) * ∏ y, if Function.update f.1 x 1 y = 1 then b y else a y) =
          (1 - ind (f.1 x = 1)) * ∏ y, c y + (b x - c x) * ∏ y ∈ Finset.univ.erase x, c y := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
          ← Finset.mul_prod_erase _ c (Finset.mem_univ x),
          Finset.prod_congr (s₁ := Finset.univ.erase x) (g := c) rfl fun y hy => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hy), hc], hc x]
        rcases F01 (f.1 x) with q | q <;> simp [ind, q, sub_mul]
      have between (x) : 0 ≤ c x ∧ c x ≤ b x := by
        rw [hc]; split_ifs
        exacts [⟨(h x).1.trans (h x).2, le_rfl⟩, h x]
      have moved (x) : (if f.1 x = 1 then b x else a x + z * (b x - a x)) = c x + z * (b x - c x) := by
        rw [hc]; split_ifs <;> simp
      simp only [one, moved]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (first_order_le_prod between z0 _) free.le)
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, (wt_iff f.1).1 f.2,
        ← cast_card_eq_sum, mul_add, hz, mul_inv_cancel_left₀ free.ne']
    · have gap := sub_nonneg.2 (h x).2
      exact ⟨add_nonneg (h x).1 (mul_nonneg z0 gap), by linarith [mul_le_of_le_one_left gap z1]⟩
    · have : (0 : ℚ) < Nat.card κ := mod_cast Nat.zero_lt_of_lt hj
      rw [hz, Nat.cast_succ]
      field_simp
      ring
/-- For `l` vectors, the mean of a product of nondecreasing functions of the multiplicities is at
most its value for independent binomial multiplicities. -/
theorem wordsl (q : t < Nat.card κ) (e : t / Nat.card κ = p) (p0 : 0 ≤ p) (p1 : 0 ≤ 1 - p) (l : ℕ)
    (φ : ℕ → ℚ) (h : ∀ v, 0 ≤ φ v ∧ φ v ≤ φ (v + 1)) :
    (avg fun e : Fin l → OfWeight κ t => ∏ x, φ (Scheme.onesAt (fun i => (e i).1) x)) ≤
      Bn p (1 - p) l φ ^ Nat.card κ := by
  induction l generalizing φ with
  | zero => rw [avg_nil _ Fin.elim0]; simp [Scheme.onesAt, Bn]
  | succ l ih =>
    have k := ih (fun i => p * φ (i + 1) + (1 - p) * φ i) fun i =>
      ⟨add_nonneg (mul_nonneg p0 (h _).1) (mul_nonneg p1 (h _).1),
        add_le_add (mul_le_mul_of_nonneg_left (h _).2 p0) (mul_le_mul_of_nonneg_left (h _).2 p1)⟩
    rw [Bn_lin, Bn_mul] at k
    rw [avg_cons]
    refine (avg_le fun g => ?_).trans k
    refine (avg_congr fun f => Finset.prod_congr rfl fun x _ => ?_).trans_le
      ((word1 q fun x => h (Scheme.onesAt (fun i => (g i).1) x)).trans_eq
        (Finset.prod_congr rfl fun x _ => by rw [e]; ring))
    rw [← apply_ite φ]
    exact congrArg φ (Fin.card_filter_univ_succ _)
/-- The mean of `z ^ g i`, for `i` with the binomial distribution Bin(`l`, `t / n`), is at most `y`,
and `(y ^ n - 1) / (z ^ (Q + 1) - 1)` is at most `ε`. -/
def Heavy (n l t : ℕ) (g : ℕ → ℕ) (Q : ℕ) (z y ε : ℚ) : Prop := t < n ∧ 1 ≤ z ∧ 1 < z ^ (Q + 1) ∧
  ∑ i ∈ Finset.range (l + 1), z ^ g i * (Tables.Metrics.chF l i * ((t / n) ^ i * (1 - t / n) ^ (l - i))) ≤ y ∧ y ^ n ≤ 1 + ε * (z ^ (Q + 1) - 1)
instance {n g} : Decidable (Heavy n l t g Q z y ε) := by unfold Heavy; infer_instance
/-- The sum of `g` of the multiplicities exceeds `Q` with probability at most `ε`. This is Markov's
inequality for `z` to the power of that sum. -/
theorem heavy {g : ℕ → ℕ} (m : ∀ v, g v ≤ g (v + 1)) (h : Heavy (Nat.card κ) l t g Q z y ε) :
    (Pr fun e : Fin l → OfWeight κ t => ¬ (∑ x, (g (Scheme.onesAt (fun i => (e i).1) x) : ℚ)) ≤ Q) ≤ ε := by
  obtain ⟨q, z1, z2, a, b⟩ := h
  have := word_ne (κ := κ) (Nat.le_of_lt q)
  obtain ⟨p0, p1, -⟩ := frac (x := t) (Nat.sub_pos_of_lt q)
  rw [show t + (Nat.card κ - t) = Nat.card κ by omega] at p0 p1
  have z0 (v) : 0 ≤ z ^ v := pow_nonneg (by keep z1; lin) _
  have k := wordsl q rfl p0 p1 l (fun v => z ^ g v) fun v => ⟨z0 _, pow_le_pow_right₀ z1 (m v)⟩
  have u := Bn_le p0 p1 l (f := fun _ => 0) (g := fun v => z ^ g v) fun _ _ => z0 _
  rw [Bn_const, Rat.mul_zero] at u
  simp only [Tables.Metrics.chF_eq] at a
  replace k := Rat.le_trans k (Rat.le_trans (pow_le_pow_left₀ u (Rat.le_trans (le_of_eq ((Bn_congr l fun j o => (ite_eq_left (Nat.lt_succ_of_le o)).symm).trans (Bn_head _ _))) a) _) b)
  simp only [Finset.prod_pow_eq_pow_sum] at k
  have w := markov (c := z ^ (Q + 1) - 1)
    (f := fun e : Fin l → OfWeight κ t => z ^ (∑ x, g (Scheme.onesAt (fun i => (e i).1) x)) - 1)
    (E := fun e => ¬ (∑ x, (g (Scheme.onesAt (fun i => (e i).1) x) : ℚ)) ≤ Q)
    (fun e => sub_nonneg.2 (one_le_pow₀ z1))
    fun e o => sub_le_sub_right (pow_le_pow_right₀ z1 (Nat.lt_of_not_le (mod_cast o))) 1
  rw [avg_sub, avg_const] at w
  generalize z ^ (Q + 1) = v at *
  refine Rat.le_of_mul_le_mul_left (c := v - 1) (Rat.le_trans w ?_) (by keep z2; lin)
  generalize avg _ = s at k ⊢; keep k; lin
end ShannonKEM.Slots
