import NoisyXor.Generator.Tilting
import Shared.LinearAlgebra.Estimates

/-! # A die that settles (Lemma 6.1)

Set the favorite face aside and sort the others into two teams, each of probability at most 1/2. The teams play double or
nothing on the bit, and the favorite makes up the difference. With the bias `b = 1 - 2μ`, a tilt then multiplies the
probability of every other face by `1 + b` or by `1 - b`, with equal chances. So the sum of their square roots shrinks on
average. -/

noncomputable section
namespace NoisyXor
open Complexity Cryptography Finset

variable {W : Type} [Fintype W] [Nonempty W] {μ : ℝ}

/-- A face of largest probability. -/
def favoriteFace (p : Law W) : W := (Finite.exists_max p.mass).choose

theorem mass_le_favorite (p : Law W) (c : W) : p.mass c ≤ p.mass (favoriteFace p) := (Finite.exists_max p.mass).choose_spec c

/-- The probability that the toss is not the favorite, after `h` uniform true values. -/
def Bets.error (B : Bets W) (μ : ℝ) (h : ℕ) : ℝ :=
  (unif (Str h)).ex fun ξ => (B.die μ ξ).pr (· ≠ favoriteFace (B.die μ ξ))

/-- A potential that every tilt shrinks on average decays exponentially. -/
theorem Bets.ex_potential_le (B : Bets W) {Ψ : Law W → ℝ} {r : ℝ} (nonneg : 0 ≤ r)
    (shrinks : ∀ p, (Ψ (B.tilt μ p 0) + Ψ (B.tilt μ p 1)) / 2 ≤ r * Ψ p) (h : ℕ) :
    ((unif (Str h)).ex fun ξ => Ψ (B.die μ ξ)) ≤ r ^ h * Ψ (unif W) := by
  rw [unif_fun]
  induction h with
  | zero => simp [Bets.die_zero]
  | succ h ih =>
    rw [Law.iid, Law.pi_finSnoc]
    simp only [Law.ex_bind, Law.ex_map, Bets.die_succ, Fin.snoc_castSucc, Fin.snoc_last, ex_unif_F2]
    refine (Law.ex_mono _ fun ξ => shrinks _).trans ?_
    rw [Law.ex_const_mul, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih nonneg

namespace Die
variable [DecidableEq W]

/-! ## The bets -/

omit [Fintype W] [Nonempty W] in
/-- Put each face into the team that is lighter so far. Then the teams never differ by more than the heaviest face. -/
theorem exists_teams {p : W → ℝ} {M : ℝ} (hM : 0 ≤ M) (nonneg : ∀ c, 0 ≤ p c) (light : ∀ c, p c ≤ M) (s : Finset W) :
    ∃ A ⊆ s, |2 * ∑ c ∈ A, p c - ∑ c ∈ s, p c| ≤ M := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, subset_rfl, by simpa using hM⟩
  | insert c s new ih =>
    obtain ⟨A, sub, close⟩ := ih
    rw [abs_le] at close
    have := nonneg c
    have := light c
    rcases le_total (2 * ∑ c ∈ A, p c) (∑ c ∈ s, p c) with lighter | heavier
    · refine ⟨insert c A, insert_subset_insert c sub, ?_⟩
      rw [sum_insert new, sum_insert fun h => new (sub h), abs_le]
      constructor <;> linarith [close.1]
    · refine ⟨A, sub.trans (subset_insert c s), ?_⟩
      rw [sum_insert new, abs_le]
      constructor <;> linarith [close.2]

/-- The team `A` has won. Its probabilities double, and the favorite gets the rest. -/
def won (p : Law W) (A : Finset W) (half : ∑ c ∈ A, p.mass c ≤ 1 / 2) : Law W :=
  .ofMass (fun c => (if c ∈ A then 2 * p.mass c else 0) + if c = favoriteFace p then 1 - 2 * ∑ c ∈ A, p.mass c else 0)
    (fun c => by have := p.mass_nonneg c; split_ifs <;> linarith)
    (by rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum]; simp)

/-- There is a fair bet in which every face but the favorite plays double or nothing. -/
theorem exists_bet (p : Law W) : ∃ bet : F2 → Law W, (unif F2).bind bet = p ∧ ∀ c ≠ favoriteFace p,
    (bet 0).mass c = 2 * p.mass c ∧ (bet 1).mass c = 0 ∨ (bet 0).mass c = 0 ∧ (bet 1).mass c = 2 * p.mass c := by
  obtain ⟨A, sub, close⟩ := exists_teams (p.mass_nonneg _) p.mass_nonneg (mass_le_favorite p) (univ.erase (favoriteFace p))
  have all := (add_sum_erase univ p.mass (mem_univ (favoriteFace p))).trans p.sum_mass
  have both := sum_sdiff sub (f := p.mass)
  have aside : favoriteFace p ∉ A := fun h => (mem_erase.1 (sub h)).1 rfl
  rw [abs_le] at close
  have half₀ : ∑ c ∈ A, p.mass c ≤ 1 / 2 := by linarith [close.2]
  have half₁ : ∑ c ∈ univ.erase (favoriteFace p) \ A, p.mass c ≤ 1 / 2 := by linarith [close.1]
  refine ⟨fun a => if a = 0 then won p _ half₀ else won p _ half₁, Law.ext_mass fun c => ?_, fun c other => ?_⟩
  · rw [Law.mass_bind, ex_unif_F2, ite_eq_left rfl, ite_eq_right one_ne_zero]
    simp only [won, Law.mass_ofMass, mem_sdiff, mem_erase, mem_univ, and_true]
    rcases eq_or_ne c (favoriteFace p) with rfl | other
    · simp only [aside, ne_eq, not_true_eq_false, false_and, ite_false, ite_true]
      linarith
    · by_cases team : c ∈ A <;> simp [other, team]
  · by_cases team : c ∈ A <;> simp [won, Law.mass_ofMass, other, team]

/-- Double or nothing between two teams. -/
def teams (W : Type) [Fintype W] [Nonempty W] [DecidableEq W] : Bets W :=
  ⟨fun p => (exists_bet p).choose, fun p => (exists_bet p).choose_spec.1⟩

/-! ## The potential -/

/-- The sum of the square roots of the probabilities of all faces but the favorite. -/
def potential (p : Law W) : ℝ := ∑ c ∈ univ.erase (favoriteFace p), √(p.mass c)

/-- Leaving out another face in place of the favorite gives at least as much. -/
theorem potential_le (p : Law W) (c₀ : W) : potential p ≤ ∑ c ∈ univ.erase c₀, √(p.mass c) := by
  have total (c₀ : W) := add_sum_erase univ (fun c => √(p.mass c)) (mem_univ c₀)
  rw [potential]
  linarith [total c₀, total (favoriteFace p), Real.sqrt_le_sqrt (mass_le_favorite p c₀)]

theorem error_le_potential (p : Law W) : p.pr (· ≠ favoriteFace p) ≤ potential p := by
  rw [p.pr_congr (F := (· ∈ univ.erase (favoriteFace p))) (by simp), Law.pr_mem]
  exact sum_le_sum fun c _ => Real.le_sqrt_self_iff.2 (p.mass_le_one c)

theorem potential_unif_sq_le : potential (unif W) ^ 2 ≤ Fintype.card W := by
  have pos : (0 : ℝ) < Fintype.card W := Nat.cast_pos.2 Fintype.card_pos
  have all : potential (unif W) ≤ ∑ c : W, √((unif W).mass c) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Real.sqrt_nonneg _
  simp only [mass_unif, sum_const, card_univ, nsmul_eq_mul] at all
  refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => Real.sqrt_nonneg _) all 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp

/-- The mean of `√(1 + b)` and `√(1 - b)` is at most `1 - b ^ 2 / 8`. -/
theorem mean_sqrt_le (h0 : 0 ≤ μ) (h1 : μ ≤ 1) : (√(2 * (1 - μ)) + √(2 * μ)) / 2 ≤ 1 - (1 - 2 * μ) ^ 2 / 8 := by
  have cubic {b : ℝ} (lo : -1 ≤ b) (hi : b ≤ 1) : √(1 + b) ≤ 1 + b / 2 - b ^ 2 / 8 + b ^ 3 / 16 :=
    Real.sqrt_le_iff.2 ⟨by nlinarith [mul_nonneg (sq_nonneg b) (show 0 ≤ b + 1 by linarith)],
      by linarith [show 0 ≤ (b ^ 2) ^ 2 * ((b - 2) ^ 2 + 16) by positivity]⟩
  have up := cubic (b := 1 - 2 * μ) (by linarith) (by linarith)
  have down := cubic (b := -(1 - 2 * μ)) (by linarith) (by linarith)
  rw [show 1 + (1 - 2 * μ) = 2 * (1 - μ) by ring] at up
  rw [show 1 + -(1 - 2 * μ) = 2 * μ by ring] at down
  linarith

theorem potential_shrinks (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (p : Law W) :
    (potential ((teams W).tilt μ p 0) + potential ((teams W).tilt μ p 1)) / 2 ≤ (1 - (1 - 2 * μ) ^ 2 / 8) * potential p := by
  refine (div_le_div_of_nonneg_right
    (add_le_add (potential_le _ (favoriteFace p)) (potential_le _ (favoriteFace p))) zero_le_two).trans ?_
  rw [← sum_add_distrib, sum_div, potential, mul_sum]
  refine sum_le_sum fun c other => le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (mean_sqrt_le h0 h1) (Real.sqrt_nonneg _))
  rw [div_mul_eq_mul_div, add_mul, ← Real.sqrt_mul' _ (p.mass_nonneg c), ← Real.sqrt_mul' _ (p.mass_nonneg c)]
  simp only [Bets.tilt, teams, Law.mass_bind, Law.ex_map, ex_bernoulliBit h0 h1, zero_add, add_zero,
    show (1 + 1 : F2) = 0 from rfl]
  rcases (exists_bet p).choose_spec.2 c (mem_erase.1 other).1 with ⟨zero, one⟩ | ⟨zero, one⟩ <;> rw [zero, one]
  · congr 3 <;> ring
  · rw [add_comm (√_)]
    congr 3 <;> ring

end Die

/-- **Lemma 6.1.** A die with `2 ^ h'` faces errs with probability at most `2 ^ -q` after `(4 h' + 8 q) / b ^ 2` secrets.
So longer words and rarer errors have additive costs. -/
theorem Die.teams_error_le [DecidableEq W] {h h' q : ℕ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (faces : Fintype.card W ≤ 2 ^ h')
    (enough : 4 * h' + 8 * q ≤ (1 - 2 * μ) ^ 2 * h) : (Die.teams W).error μ h ≤ 1 / 2 ^ q := by
  have small : (1 - 2 * μ) ^ 2 / 8 ≤ 1 := by nlinarith
  refine (Law.ex_mono _ fun ξ => Die.error_le_potential _).trans
    (((Die.teams W).ex_potential_le (sub_nonneg.2 small) (Die.potential_shrinks h0 h1) h).trans ?_)
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have decay : (1 - (1 - 2 * μ) ^ 2 / 8) ^ (h * 2) ≤ 1 / 2 ^ (h' + q * 2) :=
    calc _ ≤ Real.exp (-((h' + q * 2 : ℕ) * 1)) :=
          (Real.one_sub_pow_le_exp_neg_mul small _).trans (Real.exp_le_exp.2 (by push_cast; linarith))
      _ ≤ _ := by
          rw [Real.exp_neg, Real.exp_nat_mul, ← one_div]
          gcongr
          exact Real.exp_one_gt_two.le
  rw [mul_pow, ← pow_mul]
  calc _ ≤ (1 / 2 ^ (h' + q * 2) * 2 ^ h' : ℝ) :=
        mul_le_mul decay (Die.potential_unif_sq_le.trans (by exact_mod_cast faces)) (sq_nonneg _) (by positivity)
    _ = _ := by rw [pow_add, pow_mul]; field_simp

end NoisyXor
