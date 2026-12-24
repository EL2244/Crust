import Shared.Probability.Fourier.Binary
import Shared.LinearAlgebra.Estimates

/-!
# Random blocks pass every test often

The probability behind Lemma 11.5. One block of a puzzle system is a position and a vector for each puzzle. A uniform block
passes each test with probability at least 1/4, so some list of blocks passes every test many times.
-/

noncomputable section
namespace UnconditionalEncryption
open Finset

section Sampling
variable {Ω : Type} [Finite Ω] [Nonempty Ω]

/-- If a sample passes with probability 1/4, then `16 q` samples rarely have fewer than `q` passes. This is Markov's
inequality for `2⁻ˣ`, where `X` is the number of passes. -/
theorem pr_few_passes (q : ℕ) (test : Ω → Prop) [DecidablePred test] (likely : 1 / 4 ≤ (unif Ω).pr test) :
    ((unif (Fin (16 * q) → Ω)).pr fun ω => #{j | test (ω j)} < q) ≤ (1 / 2) ^ q / 2 := by
  let weight (x : Ω) : ℝ := if test x then 1 / 2 else 1
  have nonneg (x : Ω) : 0 ≤ weight x := by unfold weight; split_ifs <;> norm_num
  have mean : (unif Ω).ex weight ≤ 7 / 8 := by rw [Law.ex_ite]; linarith
  have large (ω : Fin (16 * q) → Ω) (few : #{j | test (ω j)} < q) : 2 * (1 / 2 : ℝ) ^ q ≤ ∏ j, weight (ω j) := by
    have := pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (Nat.succ_le_of_lt few)
    rw [pow_succ] at this
    rw [prod_ite, prod_const, prod_const_one]
    linarith
  calc ((unif (Fin (16 * q) → Ω)).pr fun ω => #{j | test (ω j)} < q)
      ≤ ((unif (Fin (16 * q) → Ω)).ex fun ω => ∏ j, weight (ω j)) / (2 * (1 / 2) ^ q) :=
        (Law.pr_mono _ large).trans (Law.pr_ge_le _ (fun ω => prod_nonneg fun j _ => nonneg _) (by positivity))
    _ = ((unif Ω).ex weight ^ 16) ^ q / (2 * (1 / 2) ^ q) := by
        rw [ex_unif_prod fun _ => weight, prod_const, card_univ, Fintype.card_fin, pow_mul]
    _ ≤ (1 / 2 * (1 / 2)) ^ q / (2 * (1 / 2) ^ q) := by
        have := (unif Ω).ex_nonneg weight nonneg
        gcongr ?_ ^ q / _
        exact (pow_le_pow_left₀ this mean 16).trans (by norm_num)
    _ = (1 / 2) ^ q / 2 := by rw [mul_pow, mul_div_mul_right _ _ (by positivity)]

/-- If there are at most `2 ^ q` such tests, some `16 q` samples pass each of them `q` times. -/
theorem exists_passing {T : Type} [Fintype T] (q : ℕ) (test : T → Ω → Prop) [∀ t, DecidablePred (test t)]
    (few : Fintype.card T ≤ 2 ^ q) (likely : ∀ t, 1 / 4 ≤ (unif Ω).pr (test t)) :
    ∃ ω : Fin (16 * q) → Ω, ∀ t, q ≤ #{j | test t (ω j)} := by
  simp only [← not_lt]
  refine (unif _).exists_forall_not ((sum_le_sum fun t _ => pr_few_passes q (test t) (likely t)).trans_lt ?_)
  calc ∑ _t : T, (1 / 2 : ℝ) ^ q / 2 = Fintype.card T * ((1 / 2) ^ q / 2) := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ 2 ^ q * ((1 / 2) ^ q / 2) := by gcongr; exact_mod_cast few
    _ < 1 := by rw [← mul_div_assoc, ← mul_pow]; norm_num

end Sampling

variable {A ι : Type} [Fintype A] [Fintype ι]

/-- The test for (Independence): a parity of uniform vectors is uniform. -/
theorem pr_parity_eq_one {l : A → ι → ZMod 2} (nonzero : l ≠ 0) :
    ((unif (A → ι → ZMod 2)).pr fun vec => ∑ a, l a ⬝ᵥ vec a = 1) = 1 / 2 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 nonzero
  have balanced : ((unif (A → ι → ZMod 2)).ex fun vec => bitSign (∑ a, l a ⬝ᵥ vec a)) = 0 := by
    simp only [bitSign_sum]
    rw [ex_unif_prod fun a x => bitSign (l a ⬝ᵥ x)]
    exact prod_eq_zero (mem_univ a) ((Cube.ex_bitSign_dotProduct _).trans (ite_eq_right ha))
  rw [Law.ex_bitSign] at balanced
  linarith

variable {H : ℕ} [NeZero H]

/-- With probability at most 1/2, none of `H` puzzles has a given one of the `H` positions. -/
theorem pr_position_missed (i : Fin H) {s : Finset A} (many : H ≤ #s) :
    ((unif (A → Fin H)).pr fun pos => ∀ a ∈ s, pos a ≠ i) ≤ 1 / 2 := by
  have pos : (0 : ℝ) < H := Nat.cast_pos.2 i.pos
  have le_one : 1 / (H : ℝ) ≤ 1 := (div_le_one pos).2 (Nat.one_le_cast.2 i.pos)
  have one_le : 1 ≤ (#s : ℝ) * (1 / H) := by rw [mul_one_div, one_le_div pos]; exact Nat.cast_le.2 many
  calc ((unif (A → Fin H)).pr fun pos => ∀ a ∈ s, pos a ≠ i) = (1 - 1 / (H : ℝ)) ^ #s := by
        rw [unif_fun, Law.pr_pi_forall_mem _ s fun _ p => p ≠ i, prod_const, Law.pr_not, pr_unif_eq, Fintype.card_fin]
    _ ≤ Real.exp (-1) := (Real.one_sub_pow_le_exp_neg_mul le_one _).trans (Real.exp_le_exp.2 (neg_le_neg one_le))
    _ ≤ 1 / 2 := Real.exp_neg_one_lt_half.le

/-- The test for (Weight): the parity is uniform unless no puzzle that it involves has the position `i`. -/
theorem le_pr_parity_at (i : Fin H) {l : A → ι → ZMod 2} (many : H ≤ hammingNorm l) :
    1 / 4 ≤ (unif ((A → Fin H) × (A → ι → ZMod 2))).pr fun x => (∑ a, if x.1 a = i then l a ⬝ᵥ x.2 a else 0) = 1 := by
  classical
  let Missed (pos : A → Fin H) : Prop := ∀ a ∈ ({a | l a ≠ 0} : Finset A), pos a ≠ i
  have rarely : (unif (A → Fin H)).pr Missed ≤ 1 / 2 := pr_position_missed i many
  have given (pos : A → Fin H) : (if Missed pos then 0 else 1 / 2) ≤
      (unif (A → ι → ZMod 2)).pr fun vec => (∑ a, if pos a = i then l a ⬝ᵥ vec a else 0) = 1 := by
    split_ifs with missed
    · exact Law.pr_nonneg _ _
    have nonzero : (fun a => if pos a = i then l a else 0) ≠ 0 := fun zero => missed fun a ha here =>
      (mem_filter.1 ha).2 ((ite_eq_left here).symm.trans (congrFun zero a))
    refine ((pr_parity_eq_one nonzero).symm.trans (Law.pr_congr _ fun vec => ?_)).le
    rw [sum_congr rfl fun a _ => apply_ite (· ⬝ᵥ vec a) (pos a = i) (l a) 0]
    simp only [zero_dotProduct]
  rw [pr_unif_prod]
  refine le_trans ?_ (Law.ex_mono _ given)
  rw [Law.ex_ite]
  linarith

end UnconditionalEncryption
