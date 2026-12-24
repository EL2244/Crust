import ParityThreshold.Parity
import ParityThreshold.Subcube.EqualWeights

/-! # Checks that the definitions and hypotheses mean what they should -/

namespace ParityThreshold

open Complexity Finset Real

/-- The example of the introduction: 28 gates in four layers find the parity of 999 bits. -/
theorem parity_of_999_bits : InSizeDepth (smallWeights 1999) (parity 999) 28 4 :=
  counting_circuit 999 4 10 (by norm_num) ⟨5, rfl⟩ (by norm_num)

/-- The parity of two bits is their exclusive or. -/
theorem parity_two : ∀ x, parity 2 x = (x 0 ^^ x 1) := by decide

/-- One gate cannot compute it. -/
theorem xor_is_not_threshold : ¬IsThreshold (parity 2) :=
  fun h => h.ne_parity (fun _ => false) (S := .univ) (by simp) fun _ _ => rfl

/-- Theorem 1.1 leaves no circuit out: every threshold circuit for parity has depth exactly `d`, for some `d ≥ 2`. -/
theorem every_parity_circuit_has_depth {n : ℕ} (hn : 2 ≤ n) (C : Circuit (Fin n) Unit) (hC : C.Over .threshold)
    (computes : ∀ x, C.eval x () = parity n x) : ∃ d, 2 ≤ d ∧ HasDepth C d := by
  obtain ⟨d, depth⟩ := exists_hasDepth (C := C) (x := Cube.flipAt ⟨0, by omega⟩ fun _ => false) (y := fun _ => false)
    (by simp [computes, parity_flipAt])
  exact ⟨d, two_le_depth ((inSizeDepth_of_paths hC depth.2).congr fun x => (computes x).symm) hn, depth⟩

/-- The hypotheses of Theorem 1.1 can be met at every depth, and with few gates: the counting circuit, made deeper if
necessary, has depth exactly `d` and at most `(d - 1) q` gates. -/
theorem exists_exact_depth {n d q : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) (even : Even q) (digits : n < q ^ (d - 1)) :
    ∃ C : Circuit (Fin n) Unit,
      C.Over .threshold ∧ HasDepth C d ∧ (∀ x, C.eval x () = parity n x) ∧ C.size ≤ (d - 1) * q := by
  obtain ⟨C, hC, size, levels, eval⟩ := (counting_circuit n d q hd even digits).mono_gates smallWeights.threshold
  obtain ⟨e, two, depth⟩ := every_parity_circuit_has_depth hn C hC fun x => by rw [eval]
  have pad (t : ℕ) : ∃ C' : Circuit (Fin n) Unit, C'.Over .threshold ∧ HasDepth C' (e + t) ∧ C'.eval = C.eval ∧
      C'.size = C.size + t := by
    induction t with
    | zero => exact ⟨C, hC, depth, rfl, rfl⟩
    | succ t ih =>
      obtain ⟨C', hC', depth, eval, size⟩ := ih
      obtain ⟨C'', hC'', depth, eval', size'⟩ := depth.deeper hC'
      exact ⟨C'', hC'', depth, eval'.trans eval, by omega⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (depth.1.le levels)
  obtain ⟨C', hC', depth, same, size'⟩ := pad t
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := Nat.exists_eq_add_one.2 (Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.zero_pow (by omega)] at digits; omega)
  rw [Nat.add_sub_cancel] at size
  exact ⟨C', hC', depth, fun x => by rw [same, eval], by rw [Nat.mul_succ]; omega⟩

/-- In depth one, small weights on the wires add up to small weights on the bits. -/
theorem exists_small_weights {ι : Type} [Fintype ι] {W s : ℕ} {f : (ι → Bool) → Bool} (hW : 0 < W)
    (h : InSizeDepth (smallWeights W) f s 1) :
    ∃ (w : ι → ℤ) (θ : ℤ), ∑ i, |w i| ≤ W ∧ ∀ x, f x = true ↔ θ ≤ ∑ i, if x i then w i else 0 := by
  classical
  let Wire (f : (ι → Bool) → Bool) := ∃ (w : ι → ℤ) (c : ℤ), ∑ i, |w i| ≤ 1 ∧
    ∀ x, (if f x then 1 else 0) = c + ∑ i, if x i then w i else 0
  let Small (f : (ι → Bool) → Bool) := ∃ (w : ι → ℤ) (θ : ℤ), ∑ i, |w i| ≤ W ∧
    ∀ x, f x = true ↔ θ ≤ ∑ i, if x i then w i else 0
  have small {f} : Wire f → Small f := fun ⟨w, c, hw, eq⟩ =>
    ⟨w, 1 - c, by omega, fun x => by have := eq x; cases h : f x <;> simp [h] at this ⊢ <;> omega⟩
  have input (i : ι) : Wire fun x => x i :=
    ⟨Pi.single i 1, 0, by simp [Pi.single_apply, abs_ite],
      fun x => by rw [Fintype.sum_eq_single i fun j h => by simp [h]]; simp⟩
  have const (b : Bool) : Wire fun _ => b := ⟨0, if b then 1 else 0, by simp, by simp⟩
  refine (h.induction (P := fun h f => (h = 0 → Wire f) ∧ (h = 1 → Small f))
    (fun _ i => ⟨fun _ => input i, fun _ => small (input i)⟩)
    (fun _ b => ⟨fun _ => const b, fun _ => small (const b)⟩) ?_).2 rfl
  rintro h _ u ⟨k, w, θ, hw, rfl⟩ ih
  refine ⟨nofun, fun e => ?_⟩
  choose v c hv eq using fun a => (ih a).1 (Nat.succ.inj e)
  refine ⟨fun i => ∑ a, w a * v a i, θ - ∑ a, w a * c a, le_trans ?_ hw, fun x => ?_⟩
  · refine (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _).trans (sum_comm.trans_le (sum_le_sum fun a _ => ?_))
    simp only [abs_mul, ← mul_sum]
    exact mul_le_of_le_one_right (abs_nonneg _) (hv a)
  · have term (a : Fin k) : (if u a x then w a else 0) = w a * c a + ∑ i, if x i then w a * v a i else 0 := by
      have := congrArg (w a * ·) (eq a x)
      simpa [mul_add, mul_sum] using this
    refine decide_eq_true_iff.trans ?_
    rw [List.sum_ofFn, sum_congr rfl fun a _ => term a, sum_add_distrib, sum_comm, sub_le_iff_le_add']
    simp only [sum_ite_irrel, sum_const_zero]

/-- Small weights are a restriction: one threshold gate compares two binary numbers of `n` digits, but only with weights that
total at least `2ⁿ - 1`. -/
theorem comparison_needs_large_weights {n : ℕ} (f : (Fin n ⊕ Fin n → Bool) → Bool)
    (hf : ∀ x, f x = true ↔ weightedSum (2 ^ ·.val) (x ∘ .inr) ≤ weightedSum (2 ^ ·.val) (x ∘ .inl)) :
    IsThreshold f ∧ ∀ W s, 0 < W → InSizeDepth (smallWeights W) f s 1 → 2 ^ n ≤ W + 1 := by
  refine ⟨⟨Sum.elim (2 ^ ·.val) (-2 ^ ·.val), 0, fun x => ?_⟩, fun W s hW h => ?_⟩
  · have neg (p : Prop) [Decidable p] (a : ℝ) : (if p then -a else 0) = -if p then a else 0 := by split_ifs <;> simp
    simp [hf, weightedSum, neg]
  obtain ⟨w, θ, small, hw⟩ := exists_small_weights hW h
  -- Each digit outweighs all the lower digits together.
  have digit (i : Fin n) : ∑ j with j < i, (w (.inl j) - w (.inr j)) < w (.inl i) - w (.inr i) := by
    have lower : weightedSum (fun j : Fin n => 2 ^ j.val) (fun j => decide (j < i)) <
        weightedSum (fun j : Fin n => 2 ^ j.val) (fun j => decide (j = i)) := by
      have : ∑ j : Fin n with j < i, 2 ^ j.val < 2 ^ i.val :=
        (Nat.geomSum_lt le_rfl (s := (univ.filter (· < i)).map Fin.valEmbedding) (by simp)).trans_eq' (by simp)
      simp only [weightedSum, decide_eq_true_iff, sum_ite_eq', mem_univ, ite_true]
      rw [← sum_filter]
      exact_mod_cast this
    have yes := (hw (Sum.elim (fun j => decide (j = i)) fun j => decide (j < i))).1 ((hf _).2 lower.le)
    have no := mt (hw (Sum.elim (fun j => decide (j < i)) fun j => decide (j = i))).2 fun h => lower.not_ge ((hf _).1 h)
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, decide_eq_true_iff, sum_ite_eq', mem_univ, ite_true] at yes no
    rw [sum_sub_distrib, sum_filter, sum_filter]
    omega
  have grow (k : ℕ) (hk : k ≤ n) : 2 ^ k ≤ 1 + ∑ j : Fin n with j.val < k, (w (.inl j) - w (.inr j)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := digit ⟨k, hk⟩
      have split : (univ.filter fun j : Fin n => j.val < k + 1) = insert ⟨k, hk⟩ (univ.filter fun j : Fin n => j.val < k) := by
        ext j; simp [Fin.ext_iff]; omega
      rw [split, sum_insert (by simp), pow_succ]
      have := ih (by omega)
      simp only [Fin.lt_def] at *
      omega
  have := grow n le_rfl
  rw [filter_true_of_mem fun j _ => j.2] at this
  rw [Fintype.sum_sum_type, ← sum_add_distrib] at small
  have total := sum_le_sum fun j (_ : j ∈ univ) => (le_abs_self _).trans (abs_sub (w (.inl j)) (w (.inr j)))
  zify
  omega

/-- The constants are large, but the bound bites: in depth three, the parity of `2¹⁰⁰` bits needs more than `10⁸` gates. -/
theorem many_gates_in_depth_three {n : ℕ} (hn : n = 2 ^ 100) : ¬InSizeDepth .threshold (parity n) (10 ^ 8) 3 := by
  intro h
  have bound := size_lower_bound h (by omega) (by norm_num) (by norm_num)
  simp only [hn, Nat.cast_pow, Nat.cast_ofNat] at bound
  rw [logb_two_two_pow, Nat.ceil_natCast, Nat.cast_ofNat] at bound
  exact absurd bound (not_lt.2 (by numerical))

/-- The hypotheses of Theorem 1.2 can be met: 32 gates on 320 million bits leave 100 bits free. -/
theorem hundred_free_bits {n : ℕ} (hn : 320000000 ≤ n) (f : Fin 32 → (Fin n → Bool) → Bool) (hf : ∀ g, IsThreshold (f g)) :
    ∃ a S, S.card = 100 ∧ ∀ g, ∀ x ∈ subcube a S, f g x = f g a :=
  common_subcube n 32 100 (by norm_num)
    (by rw [show (32 * (32 : ℕ) : ℝ) = 2 ^ 10 by norm_num, logb_two_two_pow]; norm_num) hn f hf

/-- With `2²⁰` gates on `65536 · 10⁹` bits it leaves 625 bits free, where `n / (m² + 1)` is less than 60. -/
theorem many_gates_leave_free_bits {n m : ℕ} (hm : m = 2 ^ 20) (hn : 65536 * 10 ^ 9 ≤ n)
    (f : Fin m → (Fin n → Bool) → Bool) (hf : ∀ g, IsThreshold (f g)) :
    ∃ a S, S.card = 625 ∧ ∀ g, ∀ x ∈ subcube a S, f g x = f g a :=
  common_subcube n m 625 (by omega)
    (by rw [show (32 * m : ℝ) = 2 ^ 25 by norm_num [hm], logb_two_two_pow]; norm_num)
    (le_trans (by norm_num [hm]) hn) f hf

end ParityThreshold
