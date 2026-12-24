import WorstCaseLpn.Definitions
import WorstCaseLpn.Background.Reductions
import WorstCaseLpn.HardMatrix.Basic
import Shared.Cryptography.Spaces
import Shared.Probability.Duality.Weights

/-! # The game between a matrix and a circuit (Lemma 5.6)

One player picks a matrix and the other a small circuit. By the minimax theorem, either some distribution of matrices is hard for
all circuits, or some mixture of circuits has an edge on every matrix. Repeating such a mixture on the parts of a taller matrix
gives a worst-case distinguisher.

The paper's probabilistic circuits may draw from any mixture at no cost. Ours have only fair coins, so we use the form of the
minimax theorem in which the mixture is a list of polynomial length, and run all the circuits on the list. -/

noncomputable section
namespace WorstCaseLpn.Minimax
open Complexity Cryptography Finset

variable {N m m' k L parts S M : ℕ} {μ ε : ℝ}

/-! ## The game -/

/-- The payoff: how much more often `D` accepts noisy right sides for `A` than uniform ones. -/
def edge (μ : ℝ) (A : Tuples N m k) (D : Tuples N m k × Str m → F2) : ℝ :=
  ((unif (Str N)).ex fun x => (bernoulliBits (Fin m) μ).pr fun e => D (A, parities A x + e) = 1) -
    (unif (Str m)).pr fun y => D (A, y) = 1

section
variable (A : Tuples N m k) (D : Tuples N m k × Str m → F2)

theorem edge_negation : edge μ A (D · + 1) = -edge μ A D := by
  simp only [edge, F2.add_one_eq_one_iff, Law.pr_not, Law.ex_sub, Law.ex_const]
  ring

theorem edge_half : edge (1 / 2) A D = 0 := by
  rw [edge, bernoulli_half, Law.ex_congr _ fun x => pr_unif_comp (law_add_left (parities A x)) fun y => D (A, y) = 1,
    Law.ex_const, sub_self]

theorem edge_le_one : edge μ A D ≤ 1 :=
  (sub_le_self _ (Law.pr_nonneg _ _)).trans (Law.ex_le_const _ fun _ => Law.pr_le_one _ _)

end

theorem hard_or_edge [NeZero N] (pos : 0 < ε) (long : 8 * Real.log (Fintype.card (Tuples N m k)) ≤ L * ε ^ 2) :
    (∃ 𝒜 : Law (Tuples N m k), HardWith 𝒜 (bernoulliBits _ μ) S ε) ∨
      ∃ tests : Fin L → Tuples N m k × Str m → F2,
        (∀ l, HasCirc (tests l) (S + 1)) ∧ ∀ A, L * (ε - ε / 2) ≤ ∑ l, edge μ A (tests l) := by
  refine or_iff_not_imp_left.2 fun easy => minimax_sparse (a := -1) (b := 1) (HasCirc · (S + 1)) (edge μ) (by norm_num)
    (fun A D _ => ⟨by linarith [edge_le_one (μ := μ) A (D · + 1), edge_negation (μ := μ) A D], edge_le_one A D⟩)
    (fun 𝒜 => ?_) (half_pos pos) (by linarith)
  by_contra none
  have small (D) (hD : HasCirc D (S + 1)) : 𝒜.ex (edge μ · D) ≤ ε := le_of_not_ge fun large => none ⟨D, hD, large⟩
  refine easy ⟨𝒜, fun D hD => ?_⟩
  have negated := small _ (hD.op (· + ·) ((IsProj.const 1).hasCirc (s := 0)))
  simp only [edge_negation, Law.ex_neg] at negated
  have both : |𝒜.ex (edge μ · D)| ≤ ε := abs_le.2 ⟨by linarith, small D (hD.mono S.le_succ)⟩
  simp only [edge, Law.ex_sub] at both
  exact both

/-! ## Repeating the tests -/

variable (tests : Fin L → Tuples N m k × Str m → F2)

/-- Each test is run twice: on the given right sides, after a random change of the secret, and on uniform bits. The second answer
is negated. -/
def answers (A : Tuples N m k) (y : Str m) (coins : Str N × Str m) : Fin L ⊕ Fin L → F2 :=
  Sum.elim (fun l => tests l (A, parities A coins.1 + y)) fun l => tests l (A, coins.2) + 1

def score (A : Tuples N m k) (y : Str m) (coins : Str N × Str m) : ℕ := #{l | answers tests A y coins l = 1}

/-- The noise and the coins of one part. -/
def trial (N m : ℕ) (μ : ℝ) : Law (Str m × Str N × Str m) := (bernoulliBits (Fin m) μ).prod (unif _)

theorem mean_score (A : Tuples N m k) (x : Str N) :
    ((trial N m μ).ex fun q => score tests A (parities A x + q.1) q.2) = L + ∑ l, edge μ A (tests l) := by
  have given (D : Tuples N m k × Str m → F2) :
      ((trial N m μ).pr fun q => D (A, parities A q.2.1 + (parities A x + q.1)) = 1) =
        (unif (Str N)).ex fun x => (bernoulliBits (Fin m) μ).pr fun e => D (A, parities A x + e) = 1 := by
    have linear (x' : Str N) : parities A x' + parities A x = parities A (x' + x) := by
      funext i
      simp only [parities, Pi.add_apply, sum_add_distrib]
    simp only [trial, Law.pr_prod', ex_unif_pair, Law.ex_const, ← add_assoc, linear]
    exact ex_unif_comp (law_add_right x) fun x => (bernoulliBits (Fin m) μ).pr fun e => D (A, parities A x + e) = 1
  have uniform (D : Tuples N m k × Str m → F2) :
      ((trial N m μ).pr fun q => D (A, q.2.2) + 1 = 1) = 1 - (unif (Str m)).pr fun y => D (A, y) = 1 := by
    simp only [F2.add_one_eq_one_iff, Law.pr_not, trial, Law.pr_prod, pr_unif_prod, Law.ex_const]
  simp only [score, Law.ex_card_filter]
  simp only [Fintype.sum_sum_type, answers, Sum.elim_inl, Sum.elim_inr, given, uniform, edge, sum_sub_distrib, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

variable (part : Fin parts × Fin m ↪ Fin m') (threshold : ℝ)

/-- Accept if the total score of all the parts reaches the threshold. -/
def verdict (q : (Tuples N m' k × Str m') × (Fin parts → Str N × Str m)) : F2 :=
  if threshold ≤ (∑ p, score tests (fun i => q.1.1 (part (p, i))) (fun i => q.1.2 (part (p, i))) (q.2 p) : ℕ) then 1 else 0

def distinguisher : Test N m' k := fun input => law fun coins => verdict tests part threshold (input, coins)

/-- The scores of the parts are independent. -/
theorem acceptance_eq (A : Tuples N m' k) (x : Str N) :
    acceptance (distinguisher tests part threshold) A (rightSides μ A x) = ((trial N m μ).iid (Fin parts)).pr fun q =>
      threshold ≤ ∑ p,
        (score tests (fun i => A (part (p, i))) (parities (fun i => A (part (p, i))) x + (q p).1) (q p).2 : ℝ) := by
  have errors : ((bernoulliBits (Fin m') μ).map fun e p i => e (part (p, i))) =
      Law.pi fun _ : Fin parts => bernoulliBits (Fin m) μ :=
    congrArg (fun errors : Law (Fin parts × Fin m → F2) => errors.map Function.curry)
      ((Law.pi_map_comp (fun _ : Fin m' => bernoulliBit μ) part.injective).trans (Law.pi_uncurry _))
  rw [trial, Law.iid, Law.pi_prod, ← unif_pi, ← errors]
  simp only [acceptance, rightSides, distinguisher, verdict, Law.pr_bind, Law.ex_map, pr_law, Law.pr_map, Law.pr_prod,
    ite_eq_left_iff, zero_ne_one, imp_false, not_not, Nat.cast_sum]
  rfl

/-- By Hoeffding's inequality, an edge on every matrix makes the total score reliable. -/
theorem distinguishes (hε : 0 < ε) (hL : 0 < L) (many : 96 ≤ parts * ε ^ 2)
    (edges : ∀ A, L * (ε - ε / 2) ≤ ∑ l, edge μ A (tests l)) :
    IsWorstCaseDistinguisher μ (distinguisher tests part (parts * (L + L * ε / 4))) := by
  intro A
  let X (x : Str N) (p : Fin parts) (q : Str m × Str N × Str m) : ℝ :=
    score tests (fun i => A (part (p, i))) (parities (fun i => A (part (p, i))) x + q.1) q.2
  have range (x p q) : 0 ≤ X x p q ∧ X x p q ≤ (L + L : ℕ) :=
    ⟨Nat.cast_nonneg _, Nat.cast_le.2 ((card_le_univ _).trans (by simp))⟩
  have tail : Real.exp (-(2 * (parts * (L * ε / 4)) ^ 2 / ∑ _p : Fin parts, (((L + L : ℕ) : ℝ) - 0) ^ 2)) ≤ 1 / 4 := by
    have : (0 : ℝ) < parts := by by_contra h; nlinarith [sq_nonneg ε]
    have : (0 : ℝ) < L := by exact_mod_cast hL
    rw [show 2 * (parts * (L * ε / 4)) ^ 2 / ∑ _p : Fin parts, (((L + L : ℕ) : ℝ) - 0) ^ 2 = parts * ε ^ 2 / 32 by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sub_zero, Nat.cast_add, div_eq_iff (by positivity)]; ring,
      Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (parts * ε ^ 2 / 32)])
  refine ⟨?uniform, fun x => ?noisy⟩
  case uniform =>
    rw [show unif (Str m') = rightSides (1 / 2) A 0 by simp [rightSides, -one_div, bernoulli_half], acceptance_eq]
    refine le_trans (Law.pr_mono _ fun q high => ?_)
      ((Law.hoeffding_upper (fun _ => trial N m (1 / 2)) univ (X 0) (fun p _ q _ => range 0 p q) (by positivity)).trans tail)
    simp only [X, mean_score, edge_half, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  case noisy =>
    have mean : ∑ _p : Fin parts, (L + L * (ε - ε / 2)) ≤ ∑ p, (trial N m μ).ex (X x p) :=
      sum_le_sum fun p _ => (add_le_add le_rfl (edges _)).trans (mean_score tests _ x).ge
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at mean
    have rare : (((trial N m μ).iid (Fin parts)).pr fun q => ¬parts * (L + L * ε / 4) ≤ ∑ p, X x p (q p)) ≤ 1 / 4 :=
      le_trans (Law.pr_mono _ fun q low => by linarith [not_le.1 low])
        ((Law.hoeffding_lower (fun _ => trial N m μ) univ (X x) (fun p _ q _ => range x p q) (by positivity)).trans tail)
    rw [Law.pr_not] at rare
    rw [acceptance_eq]
    exact le_trans (by norm_num) (sub_le_comm.1 rare)

/-! ## Sizes -/

theorem distinguisher_is_small (small : ∀ l, HasCirc (tests l) S) (two : 2 ≤ M) (hN : N ≤ M) (hm : m ≤ M) (hk : k ≤ M)
    (hL : L ≤ M) (hparts : parts ≤ M) : HasRandomCirc (distinguisher tests part threshold) (M ^ 16 * (S + 1)) := by
  have position : len (Fin N) ≤ M := len_fin.trans_le ((Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans hN)
  have shift : HasCirc (fun z : Tuples N m k × Str N => parities z.1 z.2) (M ^ 6) := by
    refine (HasCirc.pi_const fun i => .sum univ fun j _ => .lookup (s := 0) (t := 0) (T := fun z : Tuples N m k × Str N => z.2)
      (a := fun z => z.1 i j) (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop))).mono ?_
    simp only [card_univ, Fintype.card_fin, len_F2]
    monomial_bound two
  have answer (l) :
      HasCirc (fun z : Tuples N m k × Str m × Str N × Str m => answers tests z.1 z.2.1 z.2.2 l) (S + (M ^ 6 + M)) := by
    rcases l with l | l
    · exact ((small l).comp ((IsProj.id.fst.hasCirc (s := 0)).prodMk
        ((shift.comp_proj (f := fun z : Tuples N m k × Str m × Str N × Str m => (z.1, z.2.2.1)) (by fun_prop)).add
          (IsProj.id.snd.fst.hasCirc (s := 0))))).mono (by simpa using hm)
    · exact (((small l).comp_proj (f := fun z : Tuples N m k × Str m × Str N × Str m => (z.1, z.2.2.2)) (by fun_prop)).op (· + ·)
        ((IsProj.const 1).hasCirc (s := 0))).mono (by omega)
  have count := hasCirc_count (fun i : Fin parts × (Fin L ⊕ Fin L) => (answer i.2).comp_proj
    (f := fun q : (Tuples N m' k × Str m') × (Fin parts → Str N × Str m) =>
      (fun j => q.1.1 (part (i.1, j)), fun j => q.1.2 (part (i.1, j)), q.2 i.1)) (by fun_prop)) le_rfl
    fun total => if threshold ≤ total then 1 else 0
  refine hasRandomCirc_of_coins (g := verdict tests part threshold) ((count.congr fun q => ?_).mono ?_) ?_
  · simp only [verdict, score, card_filter, Fintype.sum_prod_type]
  · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    monomial_bound two
  · simp only [len_fun, len_prod, len_F2, Fintype.card_fin]
    monomial_bound two

/-- **Lemma 5.6 at one length.** Either some distribution of matrices with `m` rows is hard, or there is a worst-case
distinguisher for `m'` rows. Here `M` is a bound on all the parameters. -/
theorem hard_or_distinguisher [NeZero N] {q : ℕ} (pos : 0 < q) (taller : 96 * q ^ 2 * m ≤ m') (two : 2 ≤ M) (hN : N ≤ M)
    (hm : m ≤ M) (hk : k ≤ M) (hq : q ≤ M) :
    (∃ 𝒜 : Law (Tuples N m k), HardWith 𝒜 (bernoulliBits _ μ) S (1 / q)) ∨
      ∃ D : Test N m' k, HasRandomCirc D ((M ^ 9) ^ 16 * (S + 2)) ∧ IsWorstCaseDistinguisher μ D := by
  have hε : (0 : ℝ) < 1 / q := by positivity
  have cancel : (q : ℝ) ^ 2 * (1 / q) ^ 2 = 1 := by field_simp
  have long : 8 * Real.log (Fintype.card (Tuples N m k)) ≤ (8 * (m * (k * N) + 1) * q ^ 2 : ℕ) * (1 / q : ℝ) ^ 2 := by
    have : m * (k * Real.log N) ≤ m * (k * N) := by gcongr; exact Real.log_le_self N.cast_nonneg
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_mul, mul_assoc, cancel]
    push_cast
    linarith
  obtain ⟨part⟩ : Nonempty (Fin (96 * q ^ 2) × Fin m ↪ Fin m') := Function.Embedding.nonempty_of_card_le (by simpa using taller)
  exact (hard_or_edge hε long).imp_right fun ⟨tests, small, edges⟩ =>
    ⟨_, distinguisher_is_small tests part _ small (by monomial_bound two) (by monomial_bound two) (by monomial_bound two)
        (by monomial_bound two) (by monomial_bound two) (by monomial_bound two),
      distinguishes tests part hε (by positivity) (by push_cast; linarith) edges⟩

end WorstCaseLpn.Minimax
