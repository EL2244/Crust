import RamLinearTime.Definitions
import RamLinearTime.Programming.ConstTime
import Shared.Complexity.WordRAM.Fast.Machine

/-! # Numbers that fit into a word

A number fits into a word of `O(log n)` bits if it is polynomial in `n`. Such numbers are closed under the operations of the word RAM,
so the tactic `const_time` also proves polynomial bounds. -/

namespace RamLinearTime

open Complexity.WordRAM

variable {α : Type}

/-- The numbers that are at most a polynomial in `n`. -/
def polynomial (n : α → ℕ) : ConstTime α where
  Num f := ∃ k, ∀ a, f a ≤ (n a + 2) ^ k
  const c := ⟨c, fun _ => (Nat.lt_pow_self (by omega)).le⟩
  op o := by
    rintro f g ⟨k, hf⟩ ⟨l, hg⟩
    refine ⟨(k + l + 2) + (k + l + 2), fun a => ?_⟩
    have room : (n a + 2) ^ (k + l) + 2 ≤ (n a + 2) ^ (k + l + 2) :=
      Nat.lt_of_le_of_lt (Nat.pow_lt_pow_succ (by omega)) (Nat.pow_lt_pow_succ (by omega))
    rw [pow_add]
    exact (o.eval_le ((hf a).trans (Nat.pow_le_pow_right (by omega) (by omega)))
      ((hg a).trans (Nat.pow_le_pow_right (by omega) (by omega)))).trans (Nat.mul_le_mul room room)

variable {n f g : α → ℕ}

theorem polynomial_self (n : α → ℕ) : (polynomial n).Num n := ⟨1, by simp⟩

theorem polynomial_of_le (g : α → ℕ) (le : ∀ a, f a ≤ g a) (h : (polynomial n).Num g := by const_time) : (polynomial n).Num f :=
  h.imp fun _ h a => (le a).trans (h a)

theorem exists_lt_pow (two : ∀ a, 2 ≤ n a) (f : α → ℕ) (h : (polynomial n).Num f := by const_time) : ∃ k, ∀ a, f a < n a ^ k := by
  obtain ⟨k, h⟩ := h
  refine ⟨2 * k + 1, fun a => (h a).trans_lt (Nat.lt_of_le_of_lt ?_ (Nat.pow_lt_pow_succ (two a)))⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith [two a]) k

theorem log2_le_of_le_two_pow {a w : ℕ} (le : a ≤ 2 ^ w) : a.log2 ≤ w := by
  grw [Nat.log2_eq_log_two, le, Nat.log_pow Nat.one_lt_two]

/-- A number that is polynomial in `n` has `O(log n)` bits. -/
theorem log2_le_of_le_pow {f n k : ℕ} (le : f ≤ (n + 2) ^ k) : f.log2 ≤ 2 * k * (n.log2 + 1) := by
  have room : n + 2 ≤ 2 ^ (2 * (n.log2 + 1)) := Nat.lt_of_le_of_lt Nat.lt_log2_self (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
  exact log2_le_of_le_two_pow (by grw [le, room, ← pow_mul, Nat.mul_right_comm])

theorem Input.scale_eq (x : Input) : scale x.entries = x.length :=
  le_antisymm (scale_le_iff.2 ⟨le_rfl, fun a mem => (x.small a mem).le⟩) (length_le_scale _)

theorem scale_le_of_mem_strings {W m : ℕ} {y : List ℕ} (h : y ∈ strings W m) : scale y ≤ W + m :=
  scale_le_iff.2 ⟨h.1 ▸ Nat.le_add_left .., fun a mem => (h.2 a mem).le.trans (Nat.le_add_right ..)⟩

theorem forall_mem_strings_one {W : ℕ} {P : List ℕ → Prop} : (∀ y ∈ strings W 1, P y) ↔ ∀ u < W, P [u] := by
  refine ⟨fun h u lt => h _ ⟨rfl, by simpa using lt⟩, fun h y ⟨length, small⟩ => ?_⟩
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 length
  exact h u (small u (by simp))

theorem scale_append_le (x y : List ℕ) : scale (x ++ y) ≤ scale x + scale y := by
  have hx := scale_le_iff.1 (le_refl (scale x))
  have hy := scale_le_iff.1 (le_refl (scale y))
  exact scale_le_iff.2 (by grind)

theorem scale_cons_le (a : ℕ) (x : List ℕ) : scale (a :: x) ≤ a + 1 + scale x :=
  (scale_append_le [a] x).trans (Nat.add_le_add_right (scale_le_iff.2 (by simp)) _)

theorem polynomial_scale_append {x y : α → List ℕ} (hx : (polynomial n).Num fun a => scale (x a))
    (hy : (polynomial n).Num fun a => scale (y a)) : (polynomial n).Num fun a => scale (x a ++ y a) :=
  polynomial_of_le _ fun a => scale_append_le (x a) (y a)

theorem polynomial_scale_cons {x : α → List ℕ} (hf : (polynomial n).Num f) (hx : (polynomial n).Num fun a => scale (x a)) :
    (polynomial n).Num fun a => scale (f a :: x a) :=
  polynomial_of_le _ fun a => scale_cons_le (f a) (x a)

/-- A machine has polynomially many words. -/
theorem polynomial_words {x : α → Input} (h : (polynomial n).Num fun a => (x a).length) (M : Machine) :
    (polynomial n).Num fun a => 2 ^ M.wordLength (x a).entries := by
  refine polynomial_of_le (fun a => ((x a).length * 2) ^ (M.factor + 1)) fun a => ?_
  rw [Machine.wordLength, Input.scale_eq, pow_mul', pow_succ 2]
  gcongr
  exact Nat.log2_self_le (Nat.ne_zero_of_lt (x a).two_le)

end RamLinearTime
