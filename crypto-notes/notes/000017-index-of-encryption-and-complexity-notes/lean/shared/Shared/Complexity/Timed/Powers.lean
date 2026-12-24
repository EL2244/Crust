import Shared.Complexity.Timed.Rules
import Shared.Complexity.PolyTime.Binary.Nat
import Shared.LinearAlgebra.Exponents

/-! Running times of the form `n ^ a`, for a real number `a`. -/

namespace Complexity

open Shared

variable {α : Type} {f g : ℕ → ℕ} {a b : ℝ}

theorem _root_.Shared.ExponentAtMost.bigO (hf : ExponentAtMost f a) (h : a < b) : BigO f fun n => ⌈(n : ℝ) ^ b⌉₊ :=
  let ⟨c, le⟩ := hf.exists_le h
  (BigO.rfl.add (.const c)).mono_left le

theorem _root_.Shared.ExponentAtMost.of_bigO (hg : ExponentAtMost g a) (ha : 0 ≤ a) (h : BigO f g) : ExponentAtMost f a :=
  let ⟨c, le⟩ := h
  ((hg.const_mul c).add_const ha c).of_le le

theorem exponentAtMost_ceil_rpow (ha : 0 < a) : ExponentAtMost (fun n => ⌈(n : ℝ) ^ a⌉₊) a :=
  (ExponentAtMost.id.ceil_rpow zero_le_one ha).mono (mul_one a).le

/-- A number in binary has a code of logarithmic size. -/
theorem bigO_size_binary : BigO (fun n : ℕ => (enc (Binary.mk n)).size) (Nat.log 2) := by
  have bits (l : List Bool) : (enc l).size ≤ 4 * l.length + 1 := by
    induction l with
    | nil => exact le_rfl
    | cons b l ih =>
      have : (enc b).size ≤ 3 := by cases b <;> decide
      rw [size_enc_cons, List.length_cons]
      omega
  refine ⟨5, fun n => (bits ((List.range (n.log2 + 1)).map n.testBit)).trans ?_⟩
  rw [List.length_map, List.length_range, Nat.log2_eq_log_two]
  omega

theorem _root_.Shared.ExponentAtMost.size_binary (hf : ExponentAtMost f a) :
    ExponentAtMost (fun n => (enc (Binary.mk (f n))).size) 0 :=
  hf.log.of_bigO le_rfl (bigO_size_binary.comp f)

/-- Between two powers of `n` lies a function that is easy to compute, whatever the real exponents may be. -/
theorem exists_monotone_between_powers (ha : 0 ≤ a) (h : a < b) : ∃ t : ℕ → ℕ, Monotone t ∧
    (BTime enc fun n : Binary ℕ => t n.val) ∧ (∀ n : ℕ, ⌈(n : ℝ) ^ a⌉₊ + 2 ≤ t n) ∧ ExponentAtMost t b := by
  obtain ⟨p, q, pos, above, below⟩ : ∃ p q : ℕ, 0 < q ∧ q * a ≤ p ∧ p * (1 / q : ℝ) ≤ b := by
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt (sub_pos.2 h)
    have pos : (0 : ℝ) < q + 1 := by positivity
    refine ⟨⌈(q + 1) * a⌉₊, q + 1, q.succ_pos, by simpa using Nat.le_ceil _, ?_⟩
    rw [div_lt_iff₀ pos] at hq
    rw [Nat.cast_succ, mul_one_div, div_le_iff₀ pos]
    linarith [Nat.ceil_lt_add_one (mul_nonneg pos.le ha)]
  refine ⟨fun n => (2 ^ (Nat.log 2 n / q + 1)) ^ p + 2, fun m n le => ?_, by polytime, fun n => ?_, ?_⟩
  · exact Nat.add_le_add_right (Nat.pow_le_pow_left
      (Nat.pow_le_pow_right Nat.two_pos (Nat.succ_le_succ (Nat.div_le_div_right (Nat.log_mono_right le)))) p) 2
  · have root : n ≤ (2 ^ (Nat.log 2 n / q + 1)) ^ q := by
      rw [← pow_mul, mul_comm]
      exact (Nat.lt_pow_succ_log_self Nat.one_lt_two n).le.trans (Nat.pow_le_pow_right Nat.two_pos (Nat.lt_mul_div_succ _ pos))
    have one := Nat.one_le_two_pow (n := Nat.log 2 n / q + 1)
    refine Nat.add_le_add_right (Nat.ceil_le.2 ?_) 2
    generalize 2 ^ (Nat.log 2 n / q + 1) = R at root one
    calc (n : ℝ) ^ a ≤ ((R : ℝ) ^ (q : ℝ)) ^ a :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) (by rw [Real.rpow_natCast]; exact_mod_cast root) ha
      _ ≤ (R : ℝ) ^ (p : ℝ) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg R)]; exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 one) above
      _ = _ := by rw [Real.rpow_natCast, Nat.cast_pow]
  · exact ((((ExponentAtMost.two_pow_log_div pos).mul_small (.const 2)).pow p).mono below).add_const (by linarith) 2

theorem exists_between_powers (ha : 0 ≤ a) (h : a < b) : ∃ t : ℕ → ℕ,
    (BTime enc fun n : Binary ℕ => t n.val) ∧ (∀ n : ℕ, ⌈(n : ℝ) ^ a⌉₊ + 2 ≤ t n) ∧ ExponentAtMost t b :=
  (exists_monotone_between_powers ha h).imp fun _ => And.right

/-- Whatever takes polynomial time from the length of the input in binary takes linear time from the input. -/
theorem PTree.inTime_of_length {g : ℕ → Tree} (h : PTree enc fun n : Binary ℕ => g n.val) (i : α → List Bool) :
    InTime i (fun a => (g (i a).length).word) fun a => (i a).length := by
  obtain ⟨k, quick⟩ := h.inTime
  have small : BigO (fun n : ℕ => (enc (Binary.mk n)).size ^ k) fun n => n := by
    simpa using (ExponentAtMost.id.size_binary.pow_small k).bigO zero_lt_one
  exact ((InTime.length (i := i)).comp (quick.pull fun a => ⟨(i a).length⟩)).mono
    (BigO.rfl.add (small.comp fun a => (i a).length))

theorem PolyTime.inTime {f : List Bool → List Bool} (h : PolyTime f) :
    ∃ k : ℕ, InTime (fun x => x) f fun x => x.length ^ k :=
  let ⟨M, k, out⟩ := polyTime_iff_outputs.1 h
  ⟨k, M, 3 ^ k, fun x => (out x).mono (add_two_pow_le ..)⟩

end Complexity
