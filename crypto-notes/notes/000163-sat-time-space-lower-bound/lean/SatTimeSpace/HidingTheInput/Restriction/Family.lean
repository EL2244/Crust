import Mathlib
/-!
# The family of the main proof

The machines of the proof have to compute h(i). So that they need no field arithmetic, h(i) is here
the leading bits of the value at `i` of a polynomial modulo a number `M`. Fixing these bits confines
the value to a window of `len` residues. This family is not quite S-wise independent, but confining
one more value has probability at most 4 len / M, in place of len / M.

The reason is that some polynomial vanishes at the earlier points and is small but not 0 at the new
one. Adding its multiples moves the new value round the residues in small steps.
-/
namespace SatTimeSpace.HiddenBits
open Finset

variable {S M len : ℕ}

/-- The value at `i` of the polynomial with the coefficients `a`. -/
def value (a : Fin S → ZMod M) (i : ℕ) : ZMod M := ∑ k, a k * (i : ZMod M) ^ (k : ℕ)

theorem value_add_smul (a b : Fin S → ZMod M) (t i : ℕ) :
    value (a + t • b) i = value a i + t * value b i := by
  simp [value, add_mul, sum_add_distrib, mul_sum, mul_assoc]

/-- Up to its sign, the product of the x - j for `j` in `A` vanishes on `A`, and its value at another
point below `X` is a positive number of at most X^|A|. -/
theorem exists_vanishing {X i : ℕ} {A : Finset ℕ} (new : i ∉ A) (small : ∀ j ∈ insert i A, j < X)
    (few : #A < S) :
    ∃ (b : Fin S → ZMod M) (d : ℕ), 0 < d ∧ d ≤ X ^ #A ∧ value b i = d ∧ ∀ j ∈ A, value b j = 0 := by
  let factor (j : ℕ) : Polynomial (ZMod M) :=
    if j < i then .X - .C (j : ZMod M) else -(.X - .C (j : ZMod M))
  have degree : (∏ j ∈ A, factor j).natDegree < S := by
    refine ((Polynomial.natDegree_prod_le _ _).trans
      (sum_le_card_nsmul _ _ 1 fun j _ => ?_)).trans_lt (by simpa using few)
    simpa only [factor, apply_ite Polynomial.natDegree, Polynomial.natDegree_neg, ite_self] using
      Polynomial.natDegree_X_sub_C_le _
  have values : ∀ n : ℕ, value (fun k : Fin S => (∏ j ∈ A, factor j).coeff k) n =
      ∏ j ∈ A, (factor j).eval (n : ZMod M) := fun n => by
    rw [← Polynomial.eval_prod, Polynomial.eval_eq_sum_range' degree, Finset.sum_range]; rfl
  refine ⟨_, ∏ j ∈ A, j.dist i,
    prod_pos fun j mem => Nat.dist_pos_of_ne (ne_of_mem_of_not_mem mem new),
    prod_le_pow_card _ _ _ fun j mem => ?_, (values i).trans ?_,
    fun j mem => (values j).trans (prod_eq_zero mem ?_)⟩
  · have := small j (mem_insert_of_mem mem)
    have := small i (mem_insert_self _ _)
    unfold Nat.dist
    omega
  · rw [Nat.cast_prod]
    refine prod_congr rfl fun j _ => ?_
    rcases lt_or_ge j i with h | h
    · simp [factor, h, Nat.dist_eq_sub_of_le h.le, Nat.cast_sub h.le]
    · simp [factor, h.not_gt, Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]
  · by_cases h : j < i <;> simp [factor, h]

/-- In `M` steps of size `d`, one goes round the residues at most d + 1 times, and each time makes at
most len / d + 1 steps inside a given window. -/
theorem steps_in_window {u d : ℕ} (c : ℕ) (start : u < M) (positive : 0 < d) (small : d ≤ len) :
    #{t ∈ range M | (u + t * d) % M / len = c} ≤ 4 * len := by
  refine (card_le_card_of_injOn (t := range (d + 1) ×ˢ range (len / d + 1))
    (fun t => ((u + t * d) / M, (u + t * d) % M % len / d)) ?_ ?_).trans ?_
  · intro t mem
    have : t < M := mem_range.1 (mem_filter.1 mem).1
    exact mem_product.2 ⟨mem_range.2 (Nat.div_lt_of_lt_mul (by nlinarith)),
      mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mod_lt _ (by omega)).le))⟩
  · -- The round, the window and the step in it determine u + t d up to less than `d`.
    have digits : ∀ n, ∃ rest < d,
        n = M * (n / M) + len * (n % M / len) + d * (n % M % len / d) + rest :=
      fun n => ⟨n % M % len % d, Nat.mod_lt _ positive, by simp only [add_assoc, Nat.div_add_mod]⟩
    intro t mem t' mem' same
    obtain ⟨round, step⟩ := Prod.mk.inj same
    obtain ⟨rest, lt, sum⟩ := digits (u + t * d)
    obtain ⟨rest', lt', sum'⟩ := digits (u + t' * d)
    rw [round, step, (mem_filter.1 mem).2] at sum
    rw [(mem_filter.1 mem').2] at sum'
    have : t < t' + 1 := Nat.lt_of_mul_lt_mul_right (a := d) (by rw [add_mul]; omega)
    have : t' < t + 1 := Nat.lt_of_mul_lt_mul_right (a := d) (by rw [add_mul]; omega)
    omega
  · rw [card_product, card_range, card_range]
    nlinarith [Nat.mul_div_le len d, Nat.div_le_self len d]

/-- Averaging. If adding `b` preserves `A`, and at most `B` of any `M` successive sums lie in `W`,
then at most a fraction B / M of `A` lies in `W`. -/
theorem card_inter_mul_le {G : Type} [AddGroup G] [Fintype G] (A W : G → Prop) [DecidablePred A]
    [DecidablePred W] (b : G) {B : ℕ} (preserved : ∀ a (t : ℕ), A (a + t • b) ↔ A a)
    (rare : ∀ a, #{t ∈ range M | W (a + t • b)} ≤ B) :
    #{a | W a ∧ A a} * M ≤ #{a | A a} * B := by
  have often (t : ℕ) : #{a ∈ ({a | A a} : Finset G) | W (a + t • b)} = #{a | W a ∧ A a} :=
    card_equiv (Equiv.addRight (t • b)) fun a => by simp [preserved, and_comm]
  rw [mul_comm, ← card_range M]
  exact card_mul_le_card_mul (fun t a => W (a + t • b)) (fun t _ => (often t).ge) fun a _ => rare a

/-- **Values at distinct points lie in given windows with probability at most (4 len / M)^|A|.** -/
theorem card_in_windows [NeZero M] {X : ℕ} (wide : X ^ S ≤ len) (window : ℕ → ℕ) (A : Finset ℕ)
    (small : ∀ i ∈ A, i < X) (few : #A ≤ S) :
    #{a : Fin S → ZMod M | ∀ i ∈ A, (value a i).val / len = window i} * M ^ #A ≤
      M ^ S * (4 * len) ^ #A := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert i A new ih =>
    rw [card_insert_of_notMem new] at few ⊢
    obtain ⟨b, d, positive, short, moves, vanishes⟩ := exists_vanishing (M := M) new small few
    have short := short.trans <| (Nat.pow_le_pow_right
      (Nat.zero_lt_of_lt (small i (mem_insert_self _ _))) (show #A ≤ S by omega)).trans wide
    have oneMore := card_inter_mul_le (M := M)
      (fun a : Fin S → ZMod M => ∀ j ∈ A, (value a j).val / len = window j)
      (fun a => (value a i).val / len = window i) b (B := 4 * len)
      (fun a t => forall₂_congr fun j mem => by
        rw [value_add_smul, vanishes j mem, mul_zero, add_zero])
      fun a => by
        have walk : ∀ t : ℕ, (value (a + t • b) i).val = ((value a i).val + t * d) % M := fun t => by
          rw [← ZMod.val_natCast, value_add_smul, moves]; simp
        simpa only [walk] using steps_in_window (window i) (value a i).val_lt positive short
    simp only [forall_mem_insert]
    rw [pow_succ', ← mul_assoc]
    calc _ ≤ _ * (4 * len) * M ^ #A := Nat.mul_le_mul_right _ oneMore
      _ = _ * M ^ #A * (4 * len) := mul_right_comm ..
      _ ≤ M ^ S * (4 * len) ^ #A * (4 * len) :=
        Nat.mul_le_mul_right _ (ih (fun j mem => small j (mem_insert_of_mem mem)) (by omega))
      _ = _ := by ring

/-- The value is computed by Horner's rule. -/
theorem horner [NeZero M] (a : Fin S → ZMod M) (i : ℕ) :
    (List.ofFn fun k => (a k).val).foldr (fun a acc => (a + i * acc) % M) 0 = (value a i).val := by
  induction S with
  | zero => simp [value]
  | succ S ih =>
    rw [List.ofFn_succ, List.foldr_cons, ih fun k => a k.succ, ← ZMod.val_natCast]
    congr 1
    simp [value, Fin.sum_univ_succ, mul_sum, pow_succ', mul_left_comm]

end SatTimeSpace.HiddenBits
