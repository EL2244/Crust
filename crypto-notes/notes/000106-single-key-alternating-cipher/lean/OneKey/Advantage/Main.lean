import OneKey.Statements
import OneKey.Advantage.AnyKey
import OneKey.Advantage.Codebook

/-!
# One key suffices

Theorem 1.1, first for any keyed permutations between the rounds and then for key additions. If the queries to the cipher far
outnumber the others, we give away the whole codebook and use the bound for one round fewer.
-/

namespace OneKey
open Equiv Finset

section
variable {K X : Type} [Fintype X] [DecidableEq X] {r n qe qp : ℕ} {key : Law K} {δ x : ℝ}

/-- With the whole codebook in the distinguisher's hands, `r + 1` rounds are as good as `r`. -/
theorem AlmostUniform.Adv_le_of_codebook {φ : K → Fin (r + 1 + 1) → Perm X} (h : AlmostUniform key φ δ)
    (hX : Fintype.card X = 2 ^ n) (hr : 1 ≤ r) (hn : 1 ≤ n) (hp : 1 ≤ qp) (hx : Dominates x r qp qp) :
    Adv key (fun k => sequential (φ k)) qe qp ≤ 3 * (loss (r + 1) n ^ (r + 1) * x * δ) := by
  have pos := h.pos hX
  have one : 1 ≤ x := (Nat.one_le_cast.2 hp).trans hx.rounds
  have first : δ ≤ loss (r + 1) n ^ (r + 1) * δ :=
    le_mul_of_one_le_left pos.le (one_le_pow₀ (le_trans (by norm_num) (le_loss (by omega) hn)))
  have second := le_mul_of_one_le_left (pos.le.trans first) one
  refine Adv_le_of_lt_one fun lt => ?_
  have small : loss (r + 1) n ^ (r + 1) * δ ≤ 1 := by linarith
  refine (h.Adv_le_of_lists (ε := loss (r + 1) n ^ (r + 1) * x * δ + δ) hX (by omega) hn small (by linarith)
    fun m _ few enough ψ hψ => ?_).trans (by linarith)
  have shorter (F : Perm X) (ok : ∀ i, Multiplicity (fun j => absorb F (ψ j) i) (n * n)) :
      Adv (unif (Fin m)) (fun j => sequential (absorb F (ψ j))) qp qp ≤ loss (r + 1) n ^ (r + 1) * x * δ := by
    have uniform : AlmostUniform (unif (Fin m)) (fun j => absorb F (ψ j)) ((n * n : ℕ) * (5 / 4 * δ)) := fun i v u => by
      rw [pr_unif, Fintype.card_fin, div_eq_mul_inv]
      exact mul_le_mul (Nat.cast_le.2 (ok i v u)) enough (by positivity) (by positivity)
    have spare : 20 * ((r + 1) * n) ^ 2 * ((64 * r * n) ^ 3) ^ r ≤ ((64 * (r + 1) * n) ^ 3) ^ (r + 1) := by
      rw [pow_succ' _ r]
      refine Nat.mul_le_mul ?_ (by gcongr; omega)
      rw [mul_assoc 64, mul_pow 64]
      exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right (by positivity) (by norm_num))
    have cast : 20 * ((r + 1) * n : ℝ) ^ 2 * loss r n ^ r ≤ loss (r + 1) n ^ (r + 1) := by
      rw [loss, loss]
      exact_mod_cast spare
    calc _ ≤ _ := uniform.Adv_le_of_dominates hX hr hn hp hp hx
      _ = 20 * ((r + 1) * n : ℝ) ^ 2 * loss r n ^ r * x * δ := by push_cast; ring
      _ ≤ _ := by gcongr
  refine (Adv_le_codebook _ ψ).trans ((Law.ex_le_add_pr _ (by linarith) (fun _ => Adv_le_one)
    fun F ok => shorter F (not_not.1 ok)).trans (add_le_add le_rfl ?_))
  refine (pr_absorb_crowded (by simpa [hX] using few) hn hn hψ).trans
    (h.negligible hX (h.large hX (by omega) hn small).1.1 ?_)
  rw [Fintype.card_prod, hX]
  exact Nat.le_mul_of_pos_left _ hn

/-- **Theorem 10.5**, which is Theorem 1.1 for any keyed permutations. -/
theorem AlmostUniform.Adv_le {φ : K → Fin (r + 1) → Perm X} (h : AlmostUniform key φ δ) (hX : Fintype.card X = 2 ^ n)
    (hr : 1 ≤ r) (hn : 1 ≤ n) (he : 1 ≤ qe) (hp : 1 ≤ qp) :
    Adv key (fun k => sequential (φ k)) qe qp ≤ (256 * r * n) ^ (3 * r) * δ * qp * qe ^ (1 / r : ℝ) := by
  have pos := h.pos hX
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = qp * qe ^ (1 / r : ℝ) := ⟨_, rfl⟩
  have power : qe * qp ^ r = x ^ r := by
    rw [hx, mul_pow, one_div, Real.rpow_inv_natCast_pow qe.cast_nonneg (by omega), mul_comm]
  have rounds : qp ≤ x := hx ▸ le_mul_of_one_le_right qp.cast_nonneg (Real.one_le_rpow (Nat.one_le_cast.2 he) (by positivity))
  have xpos : 0 < x := (Nat.cast_pos.2 hp).trans_le rounds
  have constant : 16 * (r + 1) ^ 2 ≤ 64 ^ r := by
    clear * - hr
    induction r, hr using Nat.le_induction with
    | base => norm_num
    | succ r _ ih => rw [pow_succ 64]; nlinarith
  have nonneg : 0 ≤ loss r n ^ r * x * δ := by rw [loss]; positivity
  rw [show (256 * r * n : ℝ) ^ (3 * r) * δ * qp * qe ^ (1 / r : ℝ) = 64 ^ r * (loss r n ^ r * x * δ) by
    rw [pow_mul, show (256 * r * n : ℝ) ^ 3 = 64 * loss r n by rw [loss]; ring, mul_pow, hx]; ring]
  obtain few | many := le_or_gt (qe : ℝ) x
  · exact (h.Adv_le_of_dominates hX hr hn he hp ⟨few, rounds, power.le⟩).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast constant) nonneg)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have shorter : (qp : ℝ) ^ (r + 1) < x ^ r := lt_of_mul_lt_mul_left
    ((mul_lt_mul_of_pos_right many (by positivity)).trans_eq (power.trans (pow_succ' x r))) xpos.le
  have two : 1 ≤ r := Nat.pos_of_ne_zero (by rintro rfl; simp at shorter; omega)
  exact (h.Adv_le_of_codebook hX two hn hp ⟨rounds, rounds, pow_succ' (qp : ℝ) r ▸ shorter.le⟩).trans
    (mul_le_mul_of_nonneg_right (le_trans (by norm_num) (le_self_pow₀ (by norm_num) (by omega))) nonneg)

end

/-- **Theorem 1.1.** -/
theorem one_key_suffices : OneKeySuffices := fun n r qe qp δ keys hn hr he hp rare => by
  have uniform : AlmostUniform keys (fun k i => Equiv.addLeft (k i)) δ := fun i v u =>
    (keys.pr_congr fun k => eq_sub_iff_add_eq.symm).trans_le (rare i (u - v))
  rw [funext keyAlternating_eq_sequential]
  exact uniform.Adv_le (by simp) hr hn he hp

theorem repeated_key_is_secure : RepeatedKeyIsSecure := fun n r q hn hr hq => by
  refine (one_key_suffices n r q q (1 / 2 ^ n) (repeatedKey n r) hn hr hq hq fun i a => ?_).trans_eq ?_
  · exact (pr_unif_eq a).le.trans (by simp)
  · rw [add_div, div_self (by positivity), Real.rpow_add (by positivity), Real.rpow_one]
    ring

end OneKey
