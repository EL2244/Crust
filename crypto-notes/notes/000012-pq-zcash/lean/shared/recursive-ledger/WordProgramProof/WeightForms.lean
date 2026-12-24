import WordProgramProof.CommitmentFront
/-! Closed forms of the weights, in the shape that the verifier computes them. -/
open Finset Classical
namespace TowerProofs.SlotPrograms
variable {K : Type} [Field K]
theorem cs_eq (sg : List K) (k c) : cs sg k c = c ^ 2 ^ (k % 2 ^ sg.length) * ∏ l ∈ range sg.length, if k.testBit l then sg.getD l 0 ^ 2 ^ (k % 2 ^ sg.length - k % 2 ^ (l + 1)) else 1 := by
  induction sg using List.reverseRecOn with
  | nil => simp [cs, Nat.mod_one]
  | append_singleton s y ih =>
    have m : ∀ l ∈ range s.length, k % 2 ^ (l + 1) ≤ k % 2 ^ s.length := fun l m => by
      rw [← Nat.mod_mod_of_dvd k (pow_dvd_pow 2 (mem_range.1 m))]; exact Nat.mod_le _ _
    rw [cs_snoc, ih, List.length_append, List.length_singleton, prod_range_succ, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, Nat.sub_self, Nat.mod_pow_succ, ← Nat.toNat_testBit, eq_comm,
      prod_congr rfl fun l x => by rw [List.getD_append _ _ _ _ (mem_range.1 x), Nat.sub_add_comm (m l x)]]
    cases k.testBit s.length
    · simp
    · simp only [if_true, Bool.toNat_true, mul_one, mul_pow, ← prod_pow, ite_pow, one_pow, ← pow_mul, ← pow_add, List.getD_cons_zero, pow_zero, pow_one]; ring
theorem eqT_app (a b : List K) (i) (h : i < 2 ^ (a.length + b.length)) : eqT (a ++ b) i = eqT a (i % 2 ^ a.length) * eqT b (i / 2 ^ a.length) := by
  induction a generalizing i with
  | nil => simp [eqT, Nat.mod_one]
  | cons x a ih =>
    simp only [List.cons_append, eqT, List.length_cons, pow_succ', Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, mul_assoc, ← Nat.div_div_eq_div_mul]
    rw [ih _ (Nat.div_lt_of_lt_mul (by rwa [List.length_cons, Nat.add_right_comm, pow_succ'] at h))]
/-- weight of kind k after the rounds on bits -/
def Prog.kap (P : Prog) (g : ℕ → ℕ → K) (r : List K) (k : ℕ) : K := ∑ l ∈ range 64, eqT r l * P.kern g k l
theorem Prog.mu_eq (P : Prog) (e g) {r : List K} (h : r.length = 6) (x : K) (j) : mle (r ++ [x]) (P.lamK e g j) =
    ∑ c ∈ range 512, e c * ((P.row c).map fun t => if t.1 / 2 = j then P.kap g r t.2 * (if t.1 % 2 = 0 then 1 - x else x) else 0).sum := by
  rw [mle_eq, ip, List.length_append, h]
  simp only [lamK, mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  simp only [mul_left_comm _ (e c), ← mul_sum, ← List.sum_map_mul_left, sum_ls]
  refine congrArg _ (List.map_congr_left fun t _ => congrArg _ ?_)
  rw [show 2 ^ (6 + [x].length) = 64 + 64 from rfl, sum_range_add, ← sum_add_distrib, kap, sum_mul, ← sum_const_zero (s := range 64), ← sum_ite_irrel]; simp only [sum_const_zero]
  refine sum_congr rfl fun l m => ?_
  have m := mem_range.1 m
  rw [eqT_app _ _ _ (by rw [h]; show _ < 128; omega), eqT_app _ _ _ (by rw [h]; show _ < 128; omega), h, show 2 ^ 6 = 64 from rfl, Nat.mod_eq_of_lt m, show (64 + l) % 64 = l by omega, show l / 64 = 0 by omega, show (64 + l) / 64 = 1 by omega]
  simp only [eqT, Nat.reduceMod, Nat.reduceDiv, one_ne_zero, if_true, if_false]; split_ifs <;> first | omega | ring
theorem pw_cons (x : K) (r : List K) : pw (x :: r) = r.prod :: r.prod * (x + x ^ 2) :: pw r := by
  induction r using List.reverseRecOn with
  | nil => simp [pw]
  | append_singleton s y ih => rw [← List.cons_append, pw_snoc, ih, pw_snoc]; simp [mul_comm y, mul_right_comm]
variable [CharP K 2]
theorem eqT_fr (n) : ∀ (r : List K) i, eqT r i ^ 2 ^ n = eqT (r.map (· ^ 2 ^ n)) i
  | [], i => by simp [eqT]
  | x :: r, i => by simp only [eqT, List.map_cons, mul_pow, eqT_fr n r]; split <;> simp [sub_pow_char_pow]
theorem ls_fr (n) (l : List K) : l.sum ^ 2 ^ n = (l.map (· ^ 2 ^ n)).sum := by induction l <;> simp [add_pow_char_pow, *]
end TowerProofs.SlotPrograms
