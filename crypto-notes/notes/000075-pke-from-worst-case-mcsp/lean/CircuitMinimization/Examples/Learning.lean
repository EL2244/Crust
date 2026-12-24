import CircuitMinimization.Definitions
import CircuitMinimization.Examples.Tools

/-! # Tests of the definitions: learning -/

namespace CircuitMinimization
open Complexity Cryptography BlockCiphers.Standard Finset Examples

/-- A new point is seldom missing from q examples, whatever their distribution. -/
theorem new_point_is_seldom_unseen {X : Type} [Fintype X] (D : Law X) (q : ℕ) :
    q * (D.ex fun new => (D.iid (Fin q)).pr fun x => ∀ r, x r ≠ new) ≤ Fintype.card X := by
  rw [Law.ex_eq_sum, mul_sum, ← card_univ, card_eq_sum_ones, Nat.cast_sum]
  refine sum_le_sum fun new _ => ?_
  rw [Law.pr_iid_forall D (· ≠ new), Law.pr_not, Fintype.card_fin]
  have low := D.pr_nonneg (· = new)
  have high := sub_nonneg.2 (D.pr_le_one (· = new))
  generalize D.pr (· = new) = p at *
  calc q * (p * (1 - p) ^ q) ≤ (1 + p) ^ q * (1 - p) ^ q := by
        rw [← mul_assoc]; gcongr; linarith [one_add_mul_le_pow (a := p) (by linarith) q]
    _ ≤ _ := by rw [← mul_pow, Nat.cast_one]; exact pow_le_one₀ (by positivity) (by nlinarith)

/-- **Memorizing is a learner** for all functions, of size a little over 2^n. It answers 0 if it has seen the point with that label. -/
theorem learnable_by_memorizing (n s : ℕ) : Learnable n s (4 * 2 ^ n * (2 * n + 3)) := by
  have fewer : 4 * 2 ^ n ≤ 4 * 2 ^ n * (2 * n + 3) := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨0, fun _ p => ∏ r, (1 + if p.1 (Fin.castLE fewer r) = (p.2, 0) then 1 else 0), fun _ => ?size,
    fun f D _ => Law.ex_le_const _ fun _ => ?_⟩
  case size =>
    refine (HasCirc.prod_unary univ (fun _ b => 1 + b) fun r _ =>
      HasCirc.eqTest (IsProj.hasCirc (s := 0) (by fun_prop)) (IsProj.hasCirc (s := 0) (by fun_prop))).mono ?_
    exact Nat.mul_le_mul (by simp) (by simp only [len_prod, len_fun, len_F2, Fintype.card_fin]; omega)
  refine le_trans (Law.pr_mono _ (E' := fun p => ∀ r, p.1 (Fin.castLE fewer r) ≠ p.2)
    fun p wrong r seen => wrong ?recalls) ?rare
  case recalls =>
    rcases F2.eq_zero_or_one (f p.2) with label | label <;> rw [label]
    · exact prod_eq_zero (mem_univ r) (by simp only [seen, label, ite_true]; decide)
    · exact prod_eq_one fun i _ => by grind
  case rare =>
    have seldom := new_point_is_seldom_unseen D (4 * 2 ^ n)
    rw [Law.iid, ← Law.pi_map_comp (fun _ => D) (Fin.castLE_injective fewer), show Fintype.card (Str n) = 2 ^ n by simp] at seldom
    simp only [Law.pr_map, Nat.cast_mul, Nat.cast_ofNat] at seldom
    rw [Law.pr_prod']
    exact le_of_mul_le_mul_left (by linarith) (Nat.cast_pos.2 (Nat.two_pow_pos n))

/-- **A learner cannot cheat.** With fewer than n/2 examples it cannot even learn parities, because their values at the unit vectors are
independent. -/
theorem not_learnable_from_few_examples {n T : ℕ} (few : 2 * T < n) : ¬Learnable n n T := by
  rintro ⟨r, A, -, learns⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let unit (i : Fin n) : Str n := Pi.single i 1
  have small (c : Str n) : HasCirc (c ⬝ᵥ ·) n := (HasCirc.sum (s := 0) univ fun j _ => IsProj.hasCirc (by fun_prop)).mono (by simp)
  -- Some circuit of the family does well for a random parity.
  obtain ⟨j, good⟩ := (unif _).exists_le_ex fun j => (unif (Str n)).ex fun c => predictionError (A j) (c ⬝ᵥ ·) (law unit)
  rw [Law.ex_comm] at good
  replace good := good.trans (Law.ex_le_const _ fun c => learns _ _ (small c))
  -- But it can only guess, unless the new point is among the examples.
  have guesses (x : Fin T → Fin n) (new : Fin n) : 1 / 2 - 1 / 2 * (if ∃ i, new = x i then 1 else 0) ≤
      (unif (Str n)).pr fun c => A j (fun i => (unit (x i), c (x i)), unit new) ≠ c new := by
    split
    next => exact le_trans (by norm_num) (Law.pr_nonneg _ _)
    next unseen =>
      have other (i) : x i ≠ new := fun e => unseen ⟨i, e.symm⟩
      rw [fair_of_flips (unit new) fun c => ?_, mul_zero, sub_zero]
      have flip : ∀ a b : F2, a ≠ b + 1 ↔ ¬a ≠ b := by decide
      simpa only [Pi.add_apply, unit, Pi.single_eq_of_ne (other _), Pi.single_eq_same, add_zero] using flip _ _
  have mean (x : Fin T → Fin n) : 1 / 2 - 1 / 2 * (T / n) ≤ (unif (Fin n)).ex fun new =>
      (unif (Str n)).pr fun c => A j (fun i => (unit (x i), c (x i)), unit new) ≠ c new := by
    refine le_trans ?_ (Law.ex_mono _ (guesses x))
    rw [Law.ex_sub, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq]
    gcongr
    exact ((unif (Fin n)).pr_exists_le_card_mul_const fun i => (pr_unif_eq (x i)).le).trans (by simp [div_eq_mul_inv])
  have errs : 1 / 2 - 1 / 2 * (T / n) ≤ (1 / 4 : ℝ) := by
    refine ((unif (Fin T → Fin n)).const_le_ex mean).trans (le_of_eq_of_le ?_ good)
    simp only [predictionError, Law.iid, law, Law.pi_map, Law.pr_eq, Law.ex_prod, Law.ex_map, unit, dotProduct_single, mul_one,
      Law.ex_comm (unif (Str n)), ← unif_pi]
  have : (2 * T : ℝ) < n := by exact_mod_cast few
  have : (T / n : ℝ) < 1 / 2 := by rw [div_lt_iff₀ (Nat.cast_pos.2 (by omega))]; linarith
  linarith

end CircuitMinimization
