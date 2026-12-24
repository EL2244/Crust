import RefutingSat.Dense.Tests.RandomSystems
import RefutingSat.Dense.Tests.Selection

/-!
# Telling solvable systems from hopeless ones would refute (Section 10.6)

Suppose that a circuit accepts all solvable systems, and no system that is far from having a solution. Call a formula
unsatisfiable if it passes all the tests and this circuit rejects its system. That is never a mistake, by Feige's test.
And it happens for most formulas, since random equations are far from having a solution.
-/

noncomputable section
namespace RefutingSat.Dense
open Complexity Cryptography Finset

variable {J P I : Type} [Fintype J] [Nonempty J] [Fintype P] [Nonempty P] [Fintype I] {n m s Λ N d S : ℕ} [NeZero n]
  {H : (P → Layer (Fin n) J) → System (Fin n) I}

theorem card_places_ge : (n * Fintype.card J : ℝ) ≤ Fintype.card (P × Fin n × J) := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  exact_mod_cast Nat.le_mul_of_pos_left _ Fintype.card_pos

/-- Each assignment violates about half of the random equations. -/
theorem pr_near_solution_le (dense : 160 ≤ Fintype.card J) :
    ((unif (P → Layer (Fin n) J)).pr fun G => ∃ x, (violated G x : ℝ) ≤ Fintype.card (P × Fin n × J) / 4) ≤ 1 / 10 := by
  classical
  have many : (n * 160 : ℝ) ≤ Fintype.card (P × Fin n × J) :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast dense) n.cast_nonneg).trans card_places_ge
  refine (Law.pr_exists_le_card_mul_const _ (p := Real.exp (-20) ^ n) fun x => ?_).trans ?_
  · rw [← pr_unif_equiv (Equiv.curry _ _ _), unif_fun, ← Real.exp_nat_mul]
    have hoeffding := Law.hoeffding_count_lower (μ := fun _ : P × Fin n × J => unif (Fin n × Fin n × F2)) (S := univ)
      (E := fun r e => x r.2.1 + x e.1 + x e.2.1 ≠ e.2.2) (p := 1 / 2) (ε := 1 / 4) (fun r _ => by
        simp only [pr_unif_prod, ne_comm (a := _ + _), Law.pr_not, pr_unif_eq, Law.ex_const, ZMod.card]
        norm_num) (by norm_num)
    rw [card_univ] at hoeffding
    exact (Law.pr_mono _ fun G near => le_trans near (by linarith)).trans
      (hoeffding.trans (Real.exp_le_exp.2 (by linarith)))
  · have small : 2 * Real.exp (-20) ≤ 1 / 10 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith [Real.add_one_le_exp 20]
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rw [← mul_pow]
    exact (pow_le_of_le_one (by positivity) (by linarith) (NeZero.ne n)).trans small

theorem Certifiable.error_eq (h : Certifiable Λ N d H) (G : P → Layer (Fin n) J) (x : Fin n → F2) :
    (H G).error x = violated G x / Fintype.card (P × Fin n × J) := by
  rw [violated, ← pr_unif]
  simp only [System.error, h.equation, pr_law, pr_unif_prod]
  exact Law.ex_comm ..

/-- **The refuter.** If refutation is hard, then solvable systems are hard to tell from those far from a solution. -/
theorem Certifiable.hardToTell (h : Certifiable Λ N d H) {θ : ℝ} (dense : 160 ≤ Fintype.card J)
    (sparse : Fintype.card J ≤ n) (s_pos : 0 < s) (enough : Fintype.card P * Fintype.card J * (n * s) ≤ m)
    (few : m ≤ n ^ 3) (long : 10 * Fintype.card (P × Fin n × J) ≤ 2 ^ s) (one : 1 ≤ θ) (root : 2000 * n ≤ θ ^ 5)
    (rare : 20000 * √(θ * m * n) ≤ tolerance Λ * (n * Fintype.card J)) (room : (8 * n ^ 3) ^ 11 ≤ N)
    (hard : Hard 3 n m (S + budget N (d + 12))) : HardToTell Λ S H := by
  intro A circ accepts
  by_contra rejects
  have n_pos : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (NeZero.pos n)
  have places_pos : (0 : ℝ) < Fintype.card (P × Fin n × J) := Nat.cast_pos.2 Fintype.card_pos
  have base : 8 * n ^ 3 ≤ N := (Nat.le_self_pow (by omega) _).trans room
  have many : n ≤ m := ((Nat.le_mul_of_pos_right n s_pos).trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos Fintype.card_pos Fintype.card_pos))).trans enough
  obtain ⟨Feige, easy_feige, likely_feige, feige⟩ := exists_parity_test (t := 5) many few (by omega) one root room
  obtain ⟨Test, easy_test, likely_test, test⟩ := h.test
  obtain ⟨layers, Filled, cheap, easy_filled, likely_filled, typical, selected⟩ := exists_selection enough
    (Nat.mul_pos (NeZero.pos n) s_pos) (by omega) base sparse
    fun G => ¬Test G ∨ ∃ x, (violated G x : ℝ) ≤ Fintype.card (P × Fin n × J) / 4
  have passes : Easy N (d + 11) fun Φ => Feige Φ ∧ Filled Φ ∧ Test (layers Φ) :=
    easy_feige.mono.map₃ easy_filled.mono ((easy_test.mono (d := d + 8)).comp cheap.mono) (· ∧ · ∧ ·)
  refine (hard (fun Φ => truth ((Feige Φ ∧ Filled Φ ∧ Test (layers Φ)) ∧ A (layers Φ) ≠ 1)) ?_ ?_).not_ge ?_
  · refine (((passes.decide id).op (fun a b => a * truth (b ≠ 1)) (circ.comp cheap)).congr
      fun _ => truth_and _ _).mono ?_
    have := budget_mono (N := N) le_rfl (by omega : 6 ≤ d + 11)
    have large := sixteen_le_budget N (d + 11)
    have : _ ≤ budget N (d + 12) := mul_le_budget large le_rfl
    omega
  · -- The system of a satisfiable formula that passes the tests is solvable.
    intro Φ x solves accepted
    obtain ⟨⟨balanced, filled, tested⟩, rejected⟩ := truth_eq_one.1 accepted
    refine rejected (accepts _ ⟨test _ tested, x, ?_⟩)
    rw [h.error_eq, div_le_iff₀ places_pos]
    refine ((Nat.cast_le.2 (selected Φ x filled)).trans ((feige Φ x balanced solves).trans (by norm_num))).trans
      (rare.trans (mul_le_mul_of_nonneg_left card_places_ge (by unfold tolerance; positivity)))
  · have empty : (1 - 1 / n : ℝ) ^ (n * s) ≤ 1 / 2 ^ s := by
      rw [pow_mul, ← one_div_pow]
      exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.2 ((div_le_one (by linarith)).2 n_pos)) _)
        ((Real.one_sub_div_pow_le_exp_neg n_pos).trans Real.exp_neg_one_lt_half.le) s
    replace likely_filled : (unif _).pr (¬Filled ·) ≤ 1 / 10 := by
      refine likely_filled.trans ((mul_le_mul_of_nonneg_left empty places_pos.le).trans ?_)
      have : (10 * Fintype.card (P × Fin n × J) : ℝ) ≤ 2 ^ s := by exact_mod_cast long
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    replace typical := typical.trans ((Law.pr_or_le ..).trans (add_le_add likely_test (pr_near_solution_le dense)))
    have unlucky := (Law.pr_or_le ..).trans (add_le_add likely_feige ((Law.pr_or_le ..).trans
      (add_le_add likely_filled typical)))
    refine le_trans (by norm_num) ((sub_le_sub_left unlucky 1).trans ?_)
    rw [← Law.pr_not]
    refine Law.pr_mono _ fun Φ lucky => ?_
    simp only [not_or, not_not, not_exists, not_le] at lucky
    obtain ⟨balanced, filled, tested, far⟩ := lucky
    refine truth_eq_one.2 ⟨⟨balanced, filled, tested⟩, fun accepted => rejects ⟨_, accepted, fun x => ?_⟩⟩
    rw [h.error_eq, lt_div_iff₀ places_pos]
    linarith [far x]

end RefutingSat.Dense
