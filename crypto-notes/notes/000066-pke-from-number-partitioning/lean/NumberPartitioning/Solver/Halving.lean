import NumberPartitioning.Solver.Basic
import NumberPartitioning.Background.Arithmetic
import NumberPartitioning.Background.Polynomial
import Shared.Probability.Part

/-!
# Halving the coefficient bound (Lemma 5.4)

This is the method of Hoberg, Ramadas, Rothvoss and Yang. Run the solver on each row of a square list, and let `u j` be the
signed sum of the numbers in row `j` that received large coefficients. Run it once more on `u`, and substitute back. Wherever
this would give a large coefficient, subtracting the row's own relation makes it small again.

The solver chose `u` itself, and is promised to work only on uniform lists. So each row is first divided by a hidden random
number.
-/

noncomputable section
namespace NumberPartitioning
open Complexity Cryptography Finset

namespace Halving
variable {ι : Type} [Fintype ι] {q H : ℕ}

/-! ## The arithmetic -/

/-- The sign of a coefficient beyond `H`, and 0 for the others. -/
def large (x : Coeff (2 * H)) : Coeff 1 := ⟨if H < x.val then 1 else if x.val < -H then -1 else 0, by split_ifs <;> omega⟩

/-- A large coefficient is moved towards zero by `H`. -/
def lower (x : Coeff (2 * H)) : Coeff H :=
  ⟨x.val - H * (large x).val, by have := x.bounded; simp only [large]; split_ifs <;> omega⟩

/-- The result is, up to sign, a small `x` or `y`, or a difference of two numbers in `(H, 2H]`. -/
def substitute (y x : Coeff (2 * H)) : Coeff H :=
  ⟨y.val * (large x).val - (large y).val * x.val, by
    have := x.bounded; have := y.bounded; simp only [large]; split_ifs <;> omega⟩

/-- The signed sum of the numbers that have large coefficients. -/
def largePart (x : ι → Coeff (2 * H)) (a : ι → ZMod q) : ZMod q := combination (fun i => large (x i)) a

theorem combination_lower (x : ι → Coeff (2 * H)) (a : ι → ZMod q) :
    combination (fun i => lower (x i)) a = combination x a - H * largePart x a := by
  simp only [largePart, combination, lower, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by push_cast; ring

theorem combination_substitute (y : Coeff (2 * H)) (x : ι → Coeff (2 * H)) (a : ι → ZMod q) :
    combination (fun i => substitute y (x i)) a = y.val * largePart x a - (large y).val * combination x a := by
  simp only [largePart, combination, substitute, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by push_cast; ring

/-- The output, from relations `x` for the rows and `y` for their large parts `u`. A row whose large part vanishes gives a
relation all by itself. -/
def assemble (u : ι → ZMod q) (x : ι → ι → Coeff (2 * H)) (y : ι → Coeff (2 * H)) (p : ι × ι) : Coeff H :=
  if ∃ j, u j = 0 then (if u p.1 = 0 then lower (x p.1 p.2) else 0) else substitute (y p.1) (x p.1 p.2)

/-- The large parts of all rows. -/
def largeParts (a : ι × ι → ZMod q) (x : ι → ι → Coeff (2 * H)) (j : ι) : ZMod q := largePart (x j) fun i => a (j, i)

theorem isRelation_assemble {a : ι × ι → ZMod q} {x : ι → ι → Coeff (2 * H)} {y : ι → Coeff (2 * H)} [Fact q.Prime]
    (hH : 2 * H < q) (rows : ∀ j, IsRelation (fun i => a (j, i)) (x j))
    (last : (∀ j, largeParts a x j ≠ 0) → IsRelation (largeParts a x) y) : IsRelation a (assemble (largeParts a x) x y) := by
  have by_rows (z : ι × ι → Coeff H) : combination z a = ∑ j, combination (fun i => z (j, i)) fun i => a (j, i) :=
    Fintype.sum_prod_type _
  rw [IsRelation, by_rows]
  by_cases vanishes : ∃ j, largeParts a x j = 0
  · simp only [assemble, ite_eq_left vanishes]
    obtain ⟨j, zero⟩ := vanishes
    obtain ⟨i, nonzero⟩ := (rows j).1
    refine ⟨⟨(j, i), by simp only [ite_eq_left zero, lower, large]; split_ifs <;> omega⟩, sum_eq_zero fun j _ => ?_⟩
    by_cases zero : largeParts a x j = 0
    · simp only [ite_eq_left zero]
      rw [combination_lower, (rows j).2, ← largeParts, zero, mul_zero, sub_zero]
    · simp [zero, combination]
  · simp only [assemble, ite_eq_right vanishes]
    have row (j : ι) : (combination (fun i => substitute (y j) (x j i)) fun i => a (j, i)) =
        (y j).val * largeParts a x j := by
      rw [combination_substitute, (rows j).2, mul_zero, sub_zero, largeParts]
    obtain ⟨⟨j, nonzero⟩, total⟩ := last (not_exists.1 vanishes)
    refine ⟨?_, (sum_congr rfl fun j _ => row j).trans total⟩
    -- Row j contributes y j * u j, which is not zero modulo q.
    have unit : ((y j).val : ZMod q) ≠ 0 := fun zero => nonzero (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 zero) (by have := (y j).bounded; omega))
    obtain ⟨i, -, term⟩ := exists_ne_zero_of_sum_ne_zero ((row j).trans_ne (mul_ne_zero unit (not_exists.1 vanishes j)))
    exact ⟨(j, i), fun zero => term (by simp only at zero; simp [zero])⟩

/-! ## The solver -/

variable [Fact q.Prime] (S : Solver q ι (2 * H))

/-- The new solver, with the hidden numbers `r`. -/
def solver (r : ι → ZMod q) : Solver q (ι × ι) H := fun a =>
  (Law.pi fun j => S fun i => (r j)⁻¹ * a (j, i)).bind fun x => (S (largeParts a x)).map (assemble (largeParts a x) x)

/-- The probability that the last call, on the list `u`, is needed and fails. -/
def lastCallFails (u : ι → ZMod q) : ℝ := (S u).pr fun y => ¬((∀ j, u j ≠ 0) → IsRelation u y)

theorem combination_mul {K : ℕ} (c : ZMod q) (x : ι → Coeff K) (a : ι → ZMod q) :
    (combination x fun i => c * a i) = c * combination x a := by
  simp only [combination, mul_sum, mul_left_comm]

theorem law_rescale {κ : Type} [Finite κ] {c : κ → ZMod q} (units : ∀ j, c j ≠ 0) :
    (law fun (a : κ → ZMod q) j => c j * a j) = unif _ :=
  law_bijective (Function.Bijective.piMap fun j => mulLeft_bijective₀ (c j) (units j))

/-- The hidden numbers make the last list uniform, whatever the solver did before. -/
theorem ex_lastCallFails (u : ι → ZMod q) :
    ((unif (ι → ZMod q)).ex fun r => lastCallFails S fun j => r j * u j) ≤ failureRate S := by
  by_cases units : ∀ j, u j ≠ 0
  · simp only [mul_comm _ (u _)]
    rw [ex_unif_comp (law_rescale units) (lastCallFails S)]
    exact Law.ex_mono _ fun u => Law.pr_mono _ fun y fails relation => fails fun _ => relation
  · refine Law.ex_mono _ fun r => le_trans (Law.pr_eq_zero _ fun y fails => fails fun needed => ?_).le (Law.pr_nonneg _ _)
    exact (units fun j => right_ne_zero_of_mul (needed j)).elim

/-- In terms of the list `b` that the solver sees, either a row fails or the last call does. -/
theorem failureRate_solver_le (hH : 2 * H < q) {r : ι → ZMod q} (units : ∀ j, r j ≠ 0) :
    failureRate (solver S r) ≤ Fintype.card ι * failureRate S + (unif (ι × ι → ZMod q)).ex fun b =>
      (Law.pi fun j => S fun i => b (j, i)).ex fun x => lastCallFails S fun j => r j * largeParts b x j := by
  have some_row : ((unif (ι × ι → ZMod q)).ex fun b => (Law.pi fun j => S fun i => b (j, i)).pr fun x =>
      ∃ j, ¬IsRelation (fun i => b (j, i)) (x j)) ≤ Fintype.card ι * failureRate S := by
    refine (Law.ex_mono _ fun b => Law.pr_exists_le _ _).trans (le_of_eq ?_)
    rw [Law.ex_sum, ← card_univ, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun j _ => ?_
    rw [failureRate, ← ex_unif_comp (law_restrict (e := fun i : ι => (j, i)) (Prod.mk_right_injective j))]
    exact Law.ex_congr _ fun b => Law.pr_pi_apply (fun j => S fun i => b (j, i)) j fun x => ¬IsRelation (fun i => b (j, i)) x
  refine le_trans ?_ (add_le_add some_row le_rfl)
  rw [failureRate, ← ex_unif_comp (law_rescale (c := fun p : ι × ι => r p.1) fun p => units p.1), ← Law.ex_add]
  refine Law.ex_mono _ fun b => ?_
  classical
  simp only [solver, inv_mul_cancel_left₀ (units _), Law.pr_bind]
  rw [Law.pr_eq (Law.pi _), ← Law.ex_add]
  refine Law.ex_mono _ fun x => ?_
  split_ifs with row_fails
  · exact (Law.pr_le_one _ _).trans (le_add_of_nonneg_right (Law.pr_nonneg _ _))
  · have rows (j : ι) : IsRelation (fun i => r j * b (j, i)) (x j) :=
      (not_exists_not.1 row_fails j).imp_right fun zero => by rw [combination_mul, zero, mul_zero]
    have parts : (fun j => r j * largeParts b x j) = largeParts (fun p => r p.1 * b p) x :=
      funext fun j => (combination_mul _ _ _).symm
    rw [zero_add, parts]
    exact Law.pr_mono _ fun y => mt (isRelation_assemble hH rows)

/-- Some fixed hidden numbers are as good as random ones. -/
theorem exists_hidden (hH : 2 * H < q) :
    ∃ r, failureRate (solver S r) ≤ (Fintype.card ι + 1) * failureRate S + Fintype.card ι / q := by
  classical
  let last (r : ι → ZMod q) : ℝ := (unif (ι × ι → ZMod q)).ex fun b =>
    (Law.pi fun j => S fun i => b (j, i)).ex fun x => lastCallFails S fun j => r j * largeParts b x j
  have last_le : (unif (ι → ZMod q)).ex last ≤ failureRate S := (Law.ex_comm _ _ _).trans_le <|
    Law.ex_le_const _ fun b => (Law.ex_comm _ _ _).trans_le (Law.ex_le_const _ fun x => ex_lastCallFails S _)
  have some_zero : ((unif (ι → ZMod q)).pr fun r => ∃ j, r j = 0) ≤ Fintype.card ι * (1 / q) :=
    Law.pr_exists_le_card_mul_const _ fun j => by rw [pr_eq_of_unif (law_apply (K := fun _ : ι => ZMod q) j), ZMod.card]
  have each (r : ι → ZMod q) :
      failureRate (solver S r) ≤ (if ∃ j, r j = 0 then 1 else 0) + (Fintype.card ι * failureRate S + last r) := by
    split_ifs with zero
    · exact (failureRate_le_one _).trans (le_add_of_nonneg_right (add_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (failureRate_nonneg S)) (Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _)))
    · exact (failureRate_solver_le S hH (not_exists.1 zero)).trans (zero_add _).ge
  obtain ⟨r, best⟩ := (unif (ι → ZMod q)).exists_le_ex fun r => failureRate (solver S r)
  have mean := best.trans (Law.ex_mono _ each)
  rw [Law.ex_add, Law.ex_add, Law.ex_const, ← Law.pr_eq] at mean
  exact ⟨r, by rw [div_eq_mul_one_div]; linarith⟩

/-! ## Two rules for counting gates -/

theorem hasCirc_largeParts {X : Type} [Bits X] {a : X → ι × ι → ZMod q} {x : X → ι → ι → Coeff (2 * H)} {j : ι} {s : ℕ}
    (h : HasCirc (fun v => ∑ i, ((large (x v j i)).val : ZMod q) * a v (j, i)) s) :
    HasCirc (fun v => largeParts (a v) (x v) j) s := h

theorem hasCirc_assemble {X : Type} [Bits X] {u : X → ι → ZMod q} {x : X → ι → ι → Coeff (2 * H)} {y : X → ι → Coeff (2 * H)}
    {p : ι × ι} {s₁ s₂ s₃ s₄ : ℕ} (some_row : HasTest (fun v => ∃ j, u v j = 0) s₁)
    (this_row : HasTest (fun v => u v p.1 = 0) s₂) (lowered : HasCirc (fun v => lower (x v p.1 p.2)) s₃)
    (substituted : HasCirc (fun v => substitute (y v p.1) (x v p.1 p.2)) s₄) :
    HasCirc (fun v => assemble (u v) (x v) (y v) p) (s₁ + (s₂ + s₃ + 0 + 3 * len (Coeff H)) + s₄ + 3 * len (Coeff H)) :=
  hasCirc_ite some_row (hasCirc_ite this_row lowered (hasCirc_wiring (.const 0))) substituted

end Halving

/-- **Lemma 5.4.** For `K = 2H`, `M + 1` calls to an `(M, K, φ)`-SIS solver give an `(M², K / 2, (M + 1) φ + M / q)`-SIS
solver. The other gates are counted generously. -/
theorem halving : ∃ c : ℕ, ∀ (m q M H s : ℕ) [Fact q.Prime] (φ : ℝ), 2 ≤ m → q ≤ 2 ^ m → 1 ≤ M → H ≤ m → 2 * H < q →
    HasSolver q M (2 * H) φ s → HasSolver q (M * M) H ((M + 1) * φ + M / q) ((M + 1) * s + M ^ 4 * m ^ c) := by
  apply Exists.intro
  rintro m q M H s _ φ hm hq hM hH unit ⟨S, size, fails⟩
  obtain ⟨r, rate⟩ := Halving.exists_hidden S unit
  rw [Fintype.card_fin] at rate
  refine (hasSolver_iff (by rw [Fintype.card_prod, Fintype.card_fin])).2 ⟨Halving.solver S r, ?_,
    rate.trans (add_le_add (mul_le_mul_of_nonneg_left fails (by positivity)) le_rfl)⟩
  apply Shared.Quantum.HasQCirc.mono
  · apply hasQuantumCirc_twoRounds size
    · circuit []
    · circuit [Halving.hasCirc_largeParts, hasCirc_lookUp Halving.large]
    · circuit [Halving.hasCirc_assemble, Halving.hasCirc_largeParts, hasCirc_lookUp Halving.large,
        hasCirc_lookUp Halving.lower, hasCirc_lookUp₂ Halving.substitute]
  · rw [Fintype.card_fin]
    apply Nat.add_le_add_left
    simp only [Coeff.card_eq]
    polynomial [hH, len_zmod_le hq, Coeff.len_le 1, Coeff.len_le H, Coeff.len_le (2 * H)]

/-- After `log k` halvings the coefficients are 0 and ±1, and the list has length `N = M ^ k`. Both the number of calls and
`φ + 1 / q` have grown by a factor of at most `N`. -/
theorem repeated_halving : ∃ c : ℕ, ∀ (m q M j s : ℕ) [Fact q.Prime] (φ : ℝ),
    2 ≤ m → q ≤ 2 ^ m → 2 ≤ M → 2 ^ j ≤ m → 2 ^ j < q →
    HasSolver q M (2 ^ j) φ s → ∀ N, N = M ^ 2 ^ j → HasSolver q N 1 (N * (φ + 1 / q)) (N * (s + 4 * N * m ^ c)) := by
  obtain ⟨c, halve⟩ := halving
  refine ⟨c, fun m q M j s _ φ hm hq hM small unit solver N hN => ?_⟩
  have inverse : (0 : ℝ) ≤ 1 / q := by positivity
  have nonneg : 0 ≤ φ + 1 / q := add_nonneg solver.nonneg inverse
  -- After each halving the list has some length n + 1, and the number of calls is at most n.
  have invariant (i : ℕ) : ∀ H, 2 ^ i * H = 2 ^ j →
      ∃ n, 1 ≤ n ∧ n + 1 = M ^ 2 ^ i ∧ HasSolver q (n + 1) H (n * (φ + 1 / q) - 1 / q) (n * (s + 4 * (n + 1) * m ^ c)) := by
    induction i with
    | zero =>
      intro H eq
      obtain rfl : H = 2 ^ j := by omega
      obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
      have hn : 1 ≤ n := by omega
      exact ⟨n, hn, by simp, solver.mono (by linarith [le_mul_of_one_le_left nonneg (Nat.one_le_cast.2 hn)])
        ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ hn))⟩
    | succ i ih =>
      intro H eq
      rw [pow_succ, mul_assoc] at eq
      have bound : 2 * H ≤ 2 ^ j := eq ▸ Nat.le_mul_of_pos_left _ (Nat.two_pow_pos i)
      obtain ⟨n, hn, length, previous⟩ := ih (2 * H) eq
      have next := halve m q (n + 1) H _ _ hm hq (by omega) (by omega) (by omega) previous
      have square : (n + 1) * (n + 1) = n * (n + 2) + 1 := by ring
      rw [square] at next
      refine ⟨n * (n + 2), Nat.mul_pos hn (by omega), by rw [← square, length, ← pow_add, ← two_mul, pow_succ'],
        next.mono (le_of_eq (by push_cast; ring)) ?_⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
      generalize m ^ c = W
      exact Nat.le.intro (k := (3 * n ^ 4 + 20 * n ^ 3 + 44 * n ^ 2 + 36 * n + 8) * W) (by ring)
  obtain ⟨n, -, length, last⟩ := invariant j 1 (mul_one _)
  rw [hN, ← length]
  exact last.mono (by push_cast; linarith) (Nat.mul_le_mul_right _ n.le_succ)

end NumberPartitioning
