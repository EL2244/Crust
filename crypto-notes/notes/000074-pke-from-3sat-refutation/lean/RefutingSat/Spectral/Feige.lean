import RefutingSat.Forger.Models
import RefutingSat.Spectral.Parities

/-!
# Feige's test (Section 4.1, Lemmas 10.5 and 11.7)

If single literals and pairs of literals are balanced, and no clause has three false literals, then almost no clause has
exactly two true ones. So a solution of the formula nearly solves a system of linear equations.

For sparse formulas the paper certifies the balance by Grothendieck's inequality and semidefinite programming. We use
the spectral test there too, with a power `t` that grows with `n`.
-/

noncomputable section
namespace RefutingSat
open Complexity Cryptography Finset Spectral

variable {n m t N : ℕ}

/-- `x` violates the equation of the clause, which says that one or three of its literals are true. -/
abbrev Violates (x : Fin n → F2) (C : Clause 3 n) : Prop := ∑ l, x (C l).1 ≠ ∑ l, (C l).2 + 1

/-- Feige's identity, for three literals of which those with `u l = 1` are true. -/
theorem even_add_signs (u : Fin 3 → F2) :
    2 * (if ∑ l, u l = 0 then 1 else 0) + ∑ l, ∑ β : F2, bitSign (u l + β * u (l + 1)) =
      8 * if ∀ l, u l = 0 then (1 : ℝ) else 0 := by
  have integers : ∀ u : Fin 3 → F2, 2 * (if ∑ l, u l = 0 then 1 else 0) +
      ∑ l, ∑ β : F2, (if u l + β * u (l + 1) = 1 then -1 else 1) = 8 * if ∀ l, u l = 0 then (1 : ℤ) else 0 := by
    decide +kernel
  simpa [bitSign_zmod, apply_ite (Int.cast (R := ℝ))] using congrArg (Int.cast (R := ℝ)) (integers u)

open Classical in
/-- What the identity gives for a clause that is satisfied or is ignored. -/
theorem violates_le {x : Fin n → F2} {C : Clause 3 n} (sat : Distinct C → ¬Falsifies x C) :
    2 * (if Violates x C then 1 else 0) +
      ∑ p : Fin 3 × F2, bitSign (x (C p.1).1) * (signs p.1 p.2 C * bitSign (p.2 * x (C (p.1 + 1)).1)) ≤
        8 * if ¬Distinct C then (1 : ℝ) else 0 := by
  refine le_trans (le_of_eq ?_) ((even_add_signs fun l => x (C l).1 + (C l).2).le.trans ?_)
  · simp only [Fintype.sum_prod_type, sum_add_distrib, Violates, (by decide : ∀ a b : F2, a + b = 0 ↔ a ≠ b + 1)]
    congr 1
    refine sum_congr rfl fun l _ => sum_congr rfl fun β _ => ?_
    simp only [signs, mul_add, bitSign_add]
    ring
  · simp only [CharTwo.add_eq_zero]
    by_cases falsified : ∀ l, x (C l).1 = (C l).2
    · rw [ite_eq_left falsified, ite_eq_left fun distinct => sat distinct falsified]
    · rw [ite_eq_right falsified]
      split_ifs <;> norm_num

/-- **Feige's test.** Most formulas pass it, and then every solution violates few of the equations. -/
theorem exists_parity_test [NeZero n] {θ : ℝ} (many : n ≤ m) (few : m ≤ n ^ 3) (pos : 0 < t) (one : 1 ≤ θ)
    (root : 2000 * n ≤ θ ^ t) (room : (8 * n ^ 3) ^ (2 * t + 1) ≤ N) :
    ∃ Test : Formula 3 n m → Prop, Easy N 8 Test ∧ (unif _).pr (¬Test ·) ≤ 1 / 100 ∧
      ∀ Φ x, Test Φ → Solves x Φ → (#{i | Violates x (Φ i)} : ℝ) ≤ 4000 * t * √(θ * m * n) := by
  classical
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have m_pos : (0 : ℝ) < m := n_pos.trans_le (Nat.cast_le.2 many)
  have large : 8 * n ^ 3 ≤ N := (Nat.le_self_pow (by omega) _).trans room
  have cube_pos := Nat.pow_pos (n := 3) (NeZero.pos n)
  choose Balanced easy likely balanced using fun p : Fin 3 × F2 =>
    exists_balance_test many few pos (by linarith) root room p.1 p.2
  let repeats (Φ : Formula 3 n m) : ℕ := #{i | ¬Distinct (Φ i)}
  have count : Easy N 3 repeats := Easy.card (by simp; omega) fun i _ => (easy_clause large i).map (¬Distinct ·)
  refine ⟨fun Φ => (∀ p, Balanced p Φ) ∧ (repeats Φ : ℝ) ≤ 750 * (m / n), ?_, ?_, fun Φ x passes solves => ?_⟩
  · exact ((Easy.forall (by simp; omega) easy).map₂ count.mono fun P (r : ℕ) => P ∧ (r : ℝ) ≤ 750 * (m / n)).mono
  · have unbalanced := Law.pr_exists_le_card_mul_const _ likely
    have markov := (unif _).pr_gt_le (fun Φ => (repeats Φ).cast_nonneg) (c := 750 * (m / n)) (by positivity)
    have mean : ((unif _).ex fun Φ => (repeats Φ : ℝ)) / (750 * (m / n)) ≤ 1 / 250 := by
      rw [div_le_iff₀ (by positivity), Law.ex_card_filter _ _ fun i (Φ : Formula 3 n m) => ¬Distinct (Φ i)]
      refine (sum_le_card_nsmul _ _ _ fun i _ =>
        (pr_unif_comp (law_apply (K := fun _ => Clause 3 n) i) (¬Distinct ·)).trans_le pr_not_distinct_le).trans_eq ?_
      simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    refine (Law.pr_le_add _ fun Φ fails => ?_).trans ((add_le_add unbalanced (markov.trans mean)).trans (by norm_num))
    simpa only [not_and_or, not_forall, not_le] using fails
  · have total := sum_le_sum (s := univ) fun i _ => violates_le (solves i)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_boole, sum_boole] at total
    have six := card_nsmul_le_sum univ _ _ fun p _ => (abs_le.1 (balanced p Φ (passes.1 p) x (p.2 * x ·))).1
    rw [sum_comm, show (univ : Finset (Fin 3 × F2)).card = 6 by simp, nsmul_eq_mul] at six
    have rare : (m / n : ℝ) ≤ √(θ * m * n) := by
      have : (m : ℝ) ≤ n ^ 3 := by exact_mod_cast few
      refine Real.le_sqrt_of_sq_le ?_
      calc (m / n : ℝ) ^ 2 = 1 * m * (m / n ^ 2) := by field_simp
        _ ≤ θ * m * (n ^ 3 / n ^ 2) := by gcongr
        _ = _ := by field_simp
    have scale := le_mul_of_one_le_left (Real.sqrt_nonneg (θ * m * n)) (Nat.one_le_cast.2 pos)
    replace total := total.trans (mul_le_mul_of_nonneg_left passes.2 (by norm_num))
    push_cast at six
    linarith [Real.sqrt_nonneg (θ * m * n)]

end RefutingSat
