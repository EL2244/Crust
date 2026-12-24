import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime
import LatticeNode.RangeRows
/-! The design's field: the smaller Pasta prime is prime (a Pratt certificate), and 5 is not a square modulo it. -/
namespace LatticeNode

/-- Lucas's test, given the factorization of n - 1 as a list of primes with exponents. -/
theorem pratt (n a : Nat) (l : List (Nat × Nat)) (hl : ∀ x ∈ l, x.1.Prime)
    (hp : (l.map fun x => x.1 ^ x.2).prod = n - 1) (h1 : (a : ZMod n) ^ (n - 1) = 1)
    (h : ∀ x ∈ l, (a : ZMod n) ^ ((n - 1) / x.1) ≠ 1) : n.Prime := by
  refine lucas_primality n a h1 fun q hq hd => ?_
  rw [← hp] at hd
  obtain ⟨_, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).1 hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
  rw [(Nat.prime_dvd_prime_iff_eq hq (hl x hx)).1 (hq.dvd_of_dvd_pow hqr)]
  exact h x hx

theorem prime_6942563 : Nat.Prime 6942563 := by
  refine pratt _ 2 [(2, 1), (11, 1), (17, 1), (19, 1), (977, 1)] ?_ (by norm_num) (by reduce_mod_char) ?_ <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide +kernel)

theorem prime_41655379 : Nat.Prime 41655379 := by
  refine pratt _ 2 [(2, 1), (3, 1), (6942563, 1)] ?_ (by norm_num) (by reduce_mod_char) ?_ <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  · exact ⟨by norm_num, by norm_num, prime_6942563⟩
  · refine ⟨?_, ?_, ?_⟩ <;> (reduce_mod_char; decide +kernel)

theorem prime_22160661629 : Nat.Prime 22160661629 := by
  refine pratt _ 3 [(2, 2), (7, 1), (19, 1), (41655379, 1)] ?_ (by norm_num) (by reduce_mod_char) ?_ <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  · exact ⟨by norm_num, by norm_num, by norm_num, prime_41655379⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide +kernel)

theorem prime_1197907 : Nat.Prime 1197907 := by
  refine pratt _ 3 [(2, 1), (3, 1), (53, 1), (3767, 1)] ?_ (by norm_num) (by reduce_mod_char) ?_ <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide +kernel)

theorem prime_325086459374267 : Nat.Prime 325086459374267 := by
  refine pratt _ 2 [(2, 1), (509, 1), (413527, 1), (772231, 1)] ?_ (by norm_num) (by reduce_mod_char) ?_ <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide +kernel)

theorem prime_8999194758858563409123804352480028797519453 : Nat.Prime 8999194758858563409123804352480028797519453 := by
  refine pratt _ 2 [(2, 2), (3, 4), (11, 1), (2531, 1), (115603, 1), (1197907, 1), (22160661629, 1), (325086459374267, 1)] ?_ (by norm_num) (by reduce_mod_char) ?_ <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_1197907, prime_22160661629, prime_325086459374267⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide +kernel)

theorem prime_417677162933 : Nat.Prime 417677162933 := by
  refine pratt _ 2 [(2, 2), (59, 1), (1973, 1), (897019, 1)] ?_ (by norm_num) (by reduce_mod_char) ?_ <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide +kernel)

theorem prime_539204044132271846773 : Nat.Prime 539204044132271846773 := by
  refine pratt _ 5 [(2, 2), (3, 5), (89, 1), (14923, 1), (417677162933, 1)] ?_ (by norm_num) (by reduce_mod_char) ?_ <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_417677162933⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide +kernel)

theorem prime_p : Nat.Prime 28948022309329048855892746252171976963363056481941560715954676764349967630337 := by
  refine pratt _ 5 [(2, 32), (3, 1), (463, 1), (539204044132271846773, 1), (8999194758858563409123804352480028797519453, 1)] ?_ (by norm_num) (by reduce_mod_char) ?_ <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  · exact ⟨by norm_num, by norm_num, by norm_num, prime_539204044132271846773, prime_8999194758858563409123804352480028797519453⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (reduce_mod_char; decide +kernel)

theorem fieldP_prime : fieldP.Prime := prime_p
instance : Fact fieldP.Prime := ⟨fieldP_prime⟩
/-- the field of the circuits -/
abbrev Fp := ZMod fieldP

theorem five_nonsquare : ¬ IsSquare (5 : Fp) := by
  rw [ZMod.euler_criterion _ (by decide +kernel)]
  have h : (5 : ZMod 28948022309329048855892746252171976963363056481941560715954676764349967630337) ^
      ((28948022309329048855892746252171976963363056481941560715954676764349967630337 - 1) / 2) ≠ 1 := by
    reduce_mod_char; decide +kernel
  exact h

theorem fp_cast (a b : Nat) (ha : a < 2^253) (hb : b < 2^253) (h : (a : Fp) = b) : a = b :=
  Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff a b fieldP).1 h)
    (by unfold fieldP; omega) (by unfold fieldP; omega)

end LatticeNode
#print axioms LatticeNode.fieldP_prime
#print axioms LatticeNode.five_nonsquare
