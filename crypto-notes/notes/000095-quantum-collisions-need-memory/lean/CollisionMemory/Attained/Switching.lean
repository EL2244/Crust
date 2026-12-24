import CollisionMemory.Attained.Statements
import CollisionMemory.Attained.Hits
import CollisionMemory.Attained.LearningGraph
import CollisionMemory.Tests.Probabilities
import Shared.Probability.Concentration.Chebyshev

/-!
# A table and a search tell a permutation from a function

This is the algorithm of Brassard, Høyer and Tapp again, now as a learning graph, which has a small error on every input. The
flow fills a fixed table, and then spreads evenly over the positions that hit it.
-/

noncomputable section
namespace CollisionMemory
open Finset Function LearningGraph

namespace Search
variable {X Y : Type} [Fintype X] [LinearOrder X] [DecidableEq Y]

/-- The positions outside the table whose value is in it. -/
def hitting (T : Finset X) (f : X → Y) : Finset X := Tᶜ.filter fun j => f j ∈ T.image f

/-- The table contains a collision, or many positions hit it. -/
def Promising (T : Finset X) (f : X → Y) : Prop := Set.InjOn f T → (T.card / 8 : ℝ) ≤ (hitting T f).card

/-- If the table of a two-to-one function contains no collision, then the partners of its entries hit it. -/
theorem promising_of_isTwoToOne (T : Finset X) {f : X → Y} (twoToOne : IsTwoToOne f) : Promising T f := by
  intro injective
  choose partner collides using fun i => (twoToOne i).exists
  refine (div_le_self (Nat.cast_nonneg _) (by norm_num)).trans (Nat.cast_le.2 (card_le_card_of_injOn partner ?_ ?_))
  · exact fun t mem => mem_filter.2 ⟨mem_compl.2 fun inside => (collides t).1 (injective mem inside (collides t).2),
      mem_image.2 ⟨t, mem, (collides t).2⟩⟩
  · exact fun t mem t' mem' eq => injective mem mem' ((collides t).2.trans ((congrArg f eq).trans (collides t').2.symm))

/-- A random function is promising with constant probability, by the Paley–Zygmund inequality for the number of hits. -/
theorem le_pr_promising {M : ℕ} [NeZero M] {T : Finset (Fin M)} (pos : 1 ≤ T.card) (half : 2 * T.card ≤ M) :
    1 / 128 ≤ (unif (Fin M → Fin M)).pr (Promising T) := by
  classical
  obtain ⟨mean, meanSquare⟩ := moments_hits pos (half.trans (Fintype.card_fin M).ge)
  have count (f : Fin M → Fin M) : ∑ x ∈ Tᶜ, hit T x f = (hitting T f).card := sum_boole _ _
  simp only [count] at mean meanSquare
  have s_pos : (0 : ℝ) < T.card := Nat.cast_pos.2 pos
  have square := (pow_le_pow_left₀ (by positivity) mean 2)
  refine le_trans ?_ ((Law.paley_zygmund _ _ (θ := 1 / 2) (le_trans (by positivity) mean) (by norm_num) (by norm_num)).trans
    (Law.pr_mono _ fun f many _ => by linarith))
  rw [le_div_iff₀ (lt_of_lt_of_le (by positivity) (square.trans (Law.ex_sq_le _ _)))]
  linarith

/-- The learning graph that fills the table `T` and then queries one more position. -/
def graph (T : Finset X) {c : ℝ} (c_pos : 0 < c) : LearningGraph X (T ⊕ X) where
  table := Sum.elim (fun t => T.filter (· < t.1)) fun _ => T
  next := Sum.elim Subtype.val id
  weight := Sum.elim (fun _ => 1) fun _ => c⁻¹
  weight_pos e := by cases e <;> simp [c_pos]

theorem exists_flow {T : Finset X} (pos : 1 ≤ T.card) {c : ℝ} (c_pos : 0 < c) {f : X → Y} (promising : Promising T f) :
    ∃ flow, (graph T c_pos).energy flow ≤ T.card + 8 / T.card * c ∧
      ∀ g : X → Y, Injective g → (graph T c_pos).outflow flow (fun j => f j = g j) = 1 := by
  have s_pos : (0 : ℝ) < T.card := Nat.cast_pos.2 pos
  obtain ⟨p, small, total⟩ : ∃ p : ℝ, (hitting T f).card * p ^ 2 ≤ 8 / T.card ∧
      (Set.InjOn f T → (hitting T f).card * p = 1) := by
    by_cases injective : Set.InjOn f T
    · have many := promising injective
      have one := mul_inv_cancel₀ (ne_of_gt (by linarith : (0 : ℝ) < (hitting T f).card))
      exact ⟨_, by rw [sq, ← mul_assoc, one, one_mul, ← inv_div]; exact inv_anti₀ (by linarith) many, fun _ => one⟩
    · exact ⟨0, by simpa using div_nonneg (by norm_num : (0 : ℝ) ≤ 8) s_pos.le, fun h => absurd h injective⟩
  refine ⟨Sum.elim (fun _ => 1) fun j => if j ∈ hitting T f then p else 0, ?_, fun g injective => ?_⟩
  · simpa [energy, graph, Fintype.sum_sum_type, sum_ite_mem, mul_assoc] using mul_le_mul_of_nonneg_right small c_pos.le
  simp only [outflow, graph, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mem_filter, and_imp, one_mul, ite_mul, zero_mul,
    sum_ite_mem, univ_inter, id]
  rw [sum_coe_sort T fun t => ind ((∀ i ∈ T, i < t → f i = g i) ∧ ¬f t = g t), sum_first T fun i => f i = g i]
  by_cases agree : ∀ i ∈ T, f i = g i
  · have differs (j : X) (mem : j ∈ hitting T f) : p * ind ((∀ i ∈ T, f i = g i) ∧ ¬f j = g j) = p := by
      obtain ⟨outside, hits⟩ := mem_filter.1 mem
      obtain ⟨t, inside, same⟩ := mem_image.1 hits
      have ne : ¬f j = g j := fun eq => mem_compl.1 outside (injective ((agree t inside).symm.trans (same.trans eq)) ▸ inside)
      rw [eq_true (And.intro agree ne), ind_true, mul_one]
    rw [sum_congr rfl differs, sum_const, nsmul_eq_mul, eq_true agree, ind_true, sub_self, zero_add]
    exact total fun i hi j hj eq => injective ((agree i hi).symm.trans (eq.trans (agree j hj)))
  · simp [eq_false agree]

/-- For `s ≤ M ^ (1/3)`, the graph tells promising functions from injective ones in `O(√(M / s))` queries. -/
theorem separable_promising {M : ℕ} [NeZero M] {T : Finset (Fin M)} (two_le : 2 ≤ M) (pos : 1 ≤ T.card)
    (cube : T.card ^ 3 ≤ M) :
    Separable (Y := Fin M) (10 ^ 8 * √(M / T.card)) (9 * T.card * Real.logb 2 M) (Promising T) Injective := by
  have s_pos : (0 : ℝ) < T.card := Nat.cast_pos.2 pos
  have fill : (T.card : ℝ) ≤ √(M / T.card) := Real.le_sqrt_of_sq_le ((le_div_iff₀ s_pos).2 (by exact_mod_cast cube))
  have square := (eq_div_iff s_pos.ne').1 (Real.sq_sqrt (div_nonneg M.cast_nonneg s_pos.le))
  generalize √(M / T.card) = x at fill square ⊢
  have c_pos : 0 < T.card * x := mul_pos s_pos (by linarith)
  rw [show 10 ^ 8 * x = 4 * 10 ^ 6 * (25 * x) by ring]
  refine (graph T c_pos).separable id (by linarith) two_le pos (Fintype.card_fin M).le ?_ ?_ ?_ fun f promising =>
    (exists_flow pos c_pos promising).imp fun flow h => ⟨h.1.trans ?_, h.2⟩
  · have := (card_le_univ T).trans_eq (Fintype.card_fin M)
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    exact le_trans (by linarith [Nat.mul_le_mul_right M two_le]) (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ _))
  · rintro (t | j)
    exacts [card_filter_le _ _, le_rfl]
  · have search : M * (T.card * x)⁻¹ = x := by rw [mul_inv_eq_iff_eq_mul₀ c_pos.ne']; linarith
    simp only [graph, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_coe,
      Fintype.card_fin, nsmul_eq_mul, search]
    linarith
  · rw [← mul_assoc, div_mul_cancel₀ _ s_pos.ne']
    linarith

end Search

/-- **A table and a search attain the curve for PRP/PRF switching and the collision problem.** -/
theorem switching_attained : SwitchingAttained := by
  refine ⟨1 / 200, by norm_num, 10 ^ 8, fun M s _ two_le pos cube => ?_⟩
  have half := Search.two_mul_le_of_cube_le two_le cube
  obtain ⟨T, -, rfl⟩ := exists_subset_card_eq (s := (univ : Finset (Fin M))) (n := s) (by simp; omega)
  obtain ⟨A, within, noRecord, yes, no⟩ := (Search.separable_promising two_le pos cube).mono (S' := 10 ^ 8 * T.card * Real.logb 2 M)
    (by linarith [mul_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ T.card) (Real.logb_natCast_nonneg one_le_two M)])
  have permutation : (randomPermutation _).ex A.acceptance ≤ 0.001 :=
    (unif (Equiv.Perm (Fin M))).ex_le_const fun σ => no _ σ.injective
  have twoToOne (f) (h : IsTwoToOne f) := yes f (Search.promising_of_isTwoToOne T h)
  refine ⟨A, within, noRecord, le_trans ?_ (neg_le_abs _), fun even => le_trans ?_ (le_abs_self _),
    fun f hf => le_trans (by norm_num) (twoToOne f hf), fun f hf => (no f hf).trans (by norm_num)⟩
  · classical
    have := (unif (Fin M → Fin M)).ex_mono (φ := fun f => if Search.Promising T f then 0.999 else 0) (ψ := A.acceptance)
      fun f => by split_ifs with promising; exacts [yes f promising, within.fits.accepts.nonneg f]
    rw [Law.ex_ite] at this
    linarith [Search.le_pr_promising pos half]
  · have : 0.999 ≤ (randomTwoToOne _).ex A.acceptance :=
      Law.const_le_ex_support _ fun f hf => twoToOne f ((Law.mem_support_cond (twoToOne_possible even)).1 hf).2
    linarith

end CollisionMemory
