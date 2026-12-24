import RowVerifier.RowOracleProtocol
open Finset Classical
namespace TowerProofs.SlotPrograms
open IP
variable {K Msg Cell : Type} [Field K] [CharP K 2]
theorem fi_add (k) (x y : K) : fi k (x + y) = fi k x + fi k y := add_pow_char_pow ..
theorem fi_sum {ι} (k) (s : Finset ι) (f : ι → K) : fi k (∑ i ∈ s, f i) = ∑ i ∈ s, fi k (f i) := sum_pow_char_pow ..
omit [CharP K 2] in
theorem fi_one (k) : fi k (1 : K) = 1 := one_pow _
omit [CharP K 2] in
theorem fi_prod {ι} (k) (s : Finset ι) (f : ι → K) : fi k (∏ i ∈ s, f i) = ∏ i ∈ s, fi k (f i) := (prod_pow ..).symm
omit [CharP K 2] in
theorem fi_pow {j k} (h : j ≤ k) (l : k ≤ 128) (x : K) : fi k (x ^ 2 ^ j) = fi (k - j) x := by rw [fi, fi, ← pow_mul, ← pow_add]; congr 2; omega
theorem mle_eqT : ∀ (x y : List K), x.length = y.length → mle x (eqT y) = ∏ j ∈ range x.length, (x.getD j 0 + y.getD j 0 + 1)
  | [], [], _ => by simp [mle, eqT]
  | r :: x, t :: y, h => by
    have := mle_lin x (eqT y) 0 (r + t + 1) 0
    rw [mle_eqT x y (by simpa using h), zero_mul, add_zero] at this
    rw [List.length_cons, prod_range_succ', mul_comm]; simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [← this, mle, folds_cons, mle]; congr 1; funext i
    simp only [fold, eqT, Nat.mul_mod_right, Nat.mul_add_mod, if_true, Nat.mul_div_cancel_left _ two_pos, show (2 * i + 1) / 2 = i by omega, Nat.one_mod, one_ne_zero, if_false]
    linear_combination ((r * t - r - t) * eqT y i) * CharTwo.two_eq_zero (R := K)
variable (fr : ∀ x : K, x ^ 2 ^ 128 = x)
include fr
omit [CharP K 2] in
theorem fi_fi {a b} (h : a + b ≤ 128) (x : K) : fi a (fi b x) = fi (a + b) x := by
  rw [fi, fi, fi, ← pow_mul, ← pow_add, show 128 - b + (128 - a) = 128 + (128 - (a + b)) by omega, pow_add, pow_mul, fr]
theorem fi_tw {n} {t : K} (h : t ^ 2 ^ n = t + 1) (a) : ∀ j, a + j * n ≤ 128 → fi (a + j * n) t = fi a t + if j % 2 = 1 then 1 else 0
  | 0, _ => by simp
  | j + 1, l => by
    rw [Nat.succ_mul, ← add_assoc] at l ⊢
    have := fi_pow (j := n) (by omega) l t
    rw [h, fi_add, fi_one, Nat.add_sub_cancel, fi_tw h a j (by omega)] at this
    rcases Nat.mod_two_eq_zero_or_one j with m | m
    · rw [if_pos (by omega)]; rw [if_neg (by omega)] at this; linear_combination this - CharTwo.two_eq_zero (R := K)
    · rw [if_neg (by omega)]; rw [if_pos m] at this; linear_combination this
theorem fac_eq {F : Fr K Msg Cell} {c : Co K} (t : F.τ.length = 7) (r : c.r.length = 7) (s : c.sg.length = 7) (h : ∀ b < 7, F.τ.getD ((b + 3) % 7) 0 ^ 2 ^ 2 ^ b = F.τ.getD ((b + 3) % 7) 0 + 1) (z : List K) {k} (l : k < 128) :
    fi k (cs c.sg k (ck F.τ c.r k)) * ∏ b ∈ range 7, (if k.testBit b then fi (k % 2 ^ b) (z.getD (6 - b) 0) else 1) = ∏ b ∈ range 7, F.fac c z k b := by
  have e : ck F.τ c.r k = ∏ b ∈ range 7, (1 + fi k (F.τ.getD ((b + 3) % 7) 0) * (1 + c.r.getD ((b + 3) % 7) 0)) := by
    generalize F.τ = τ at t; generalize c.r = ρ at r
    match τ, ρ, t, r with
    | [_, _, _, _, _, _, _], [_, _, _, _, _, _, _], _, _ => simp only [ck, prod_range_succ, List.zipWith, List.prod_cons, List.prod_nil, prod_range_zero, Nat.reduceAdd, Nat.reduceMod, List.getD_cons_succ, List.getD_cons_zero]; ac_rfl
  rw [cs_eq, s, Nat.mod_eq_of_lt (show k < 2 ^ 7 from l), fi_mul, fi_pow le_rfl l.le, Nat.sub_self, show ∀ x : K, fi 0 x = x from fr, fi_prod, e, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun b m => ?_
  have d := Nat.mod_add_div' k (2 ^ b)
  have w := fi_tw fr (h b (mem_range.1 m)) (k % 2 ^ b) (k / 2 ^ b) (by omega)
  have p := @Nat.mod_pow_succ k 2 b
  have q := Nat.mod_le k (2 ^ (b + 1))
  rw [d] at w; rw [Fr.fac, w, Nat.testBit_eq_decide_div_mod_eq]
  by_cases x : k / 2 ^ b % 2 = 1
  · rw [x] at p; simp only [x, decide_true, if_true]
    rw [fi_pow (by omega) l.le, fi_mul, fi_fi fr (by omega), show k - (k - k % 2 ^ (b + 1)) = k % 2 ^ b + 2 ^ b by omega]; ring
  · simp only [x, decide_false, Bool.false_eq_true, if_false, fi_one]; ring
variable [Fintype K] [Fintype Cell] {ε : ℝ} {ch : Cell → Option K} {dK : Msg → ℕ → K} {len : ℕ}
omit fr [Fintype Cell] in
theorem stepP (a b : ℕ → K) (n rs s) (m : Msg) (i : s ≠ ip (n + 1) (folds rs a) (folds rs b)) : (pr fun r => ¬ stP dK rs s m r ≠ ip n (folds (rs ++ [r]) a) (folds (rs ++ [r]) b)) ≤ (2 : ℕ) / Fintype.card K := by
  simp only [not_not, folds_snoc, stP]
  refine Deg.pr (((Deg.const _).add ((Deg.id.mulc _).le one_le_two)).add ((Deg.pow 2).mulc _)) (Deg.sum _ fun x _ => (fold_deg _ x).mul (fold_deg _ x)) fun z => i ?_
  have := congrArg₂ (· + ·) (congrFun z 0) (congrFun z 1)
  simp only [ip, fold_zero, fold_one] at this
  simp only [ip, sum_pow, sum_add_distrib]
  linear_combination this + (- dK m 0 - dK m 1) * CharTwo.two_eq_zero (R := K)
theorem swi (h : Draw ε ((1 : ℕ) / Fintype.card K) ch) : ∀ n (rs : List K) s (g : ℕ → K), rs.length + n = 7 → s ≠ ∑ k ∈ range 128, g k →
    Safe ε (fun o => rs <+: o.1 ∧ o.2 ≠ ∑ k ∈ range 128, fi (k % 2 ^ n) (g k) * ∏ b ∈ range n, if k.testBit b then fi (k % 2 ^ b) (o.1.getD (6 - b) 0) else 1) (rounds ch len (stI dK) n rs s)
  | 0, rs, s, g, _, i => ⟨List.prefix_rfl, by simpa [Nat.mod_one, show ∀ x : K, fi 0 x = x from fr] using i⟩
  | n + 1, rs, s, g, l, i => fun m => by
    have t : ∀ x, ∑ k ∈ range 128, (if k.testBit n then x * fi (2 ^ n) (g k) else g k) = ∑ k ∈ range 128, g k + (∑ k ∈ range 128, if k.testBit n then g k else 0) + x * fi (2 ^ n) (∑ k ∈ range 128, if k.testBit n then g k else 0) := fun x => by
      rw [fi_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by split <;> simp [CharTwo.add_self_eq_zero, fi]
    refine safe_chal h (fun x => stI dK rs s m x = ∑ k ∈ range 128, if k.testBit n then x * fi (2 ^ n) (g k) else g k) ?_ fun x e => (swi h n _ _ _ (by simp; omega) e).mono fun o y => ⟨(List.prefix_append ..).trans y.1, ?_⟩
    · simp only [t, stI, show 6 - rs.length = n by omega]
      generalize (∑ k ∈ range 128, if k.testBit n then g k else 0) = y, dK m _ = v
      refine Deg.pr (Deg.lin _ _) (Deg.lin _ _) fun z => i ?_
      have z0 := congrFun z 0; have z1 := congrFun z 1
      have : v + y = 0 := pow_eq_zero_iff (n := 2 ^ (128 - 2 ^ n)) (by positivity) |>.1 ((fi_add ..).trans (by linear_combination z1 - z0 + fi (2 ^ n) y * CharTwo.two_eq_zero (R := K)))
      linear_combination z0 + this - v * CharTwo.two_eq_zero (R := K)
    · obtain ⟨⟨u, w⟩, y⟩ := y
      have v : o.1.getD (6 - n) 0 = x := by rw [← w, List.append_assoc, List.getD_append_right _ _ _ _ (by omega), show 6 - n - rs.length = 0 by omega]; rfl
      refine fun z => y (z.trans (sum_congr rfl fun k b => ?_))
      have q := Nat.mod_le k (2 ^ (n + 1)); have b := mem_range.1 b
      rw [prod_range_succ, v]; rw [Nat.mod_pow_succ, ← Nat.toNat_testBit] at q ⊢
      cases x : k.testBit n <;> simp only [x, Bool.toNat_true, Bool.toNat_false, mul_one, mul_zero, add_zero, if_true, Bool.false_eq_true, if_false] at q ⊢
      rw [fi_mul, fi_fi fr (by omega)]; ring
end TowerProofs.SlotPrograms
