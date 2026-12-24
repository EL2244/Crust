import DecodingHard.Circuits
import DecodingHard.Background.Randomized
import Shared.Complexity.PolyTime.Calculus.Strings
import Shared.LinearAlgebra.Logb
import Shared.Probability.Fourier.Binary

/-!
# Isolating a solution (Section 6.2)

The theorem of Valiant and Vazirani, for quadratic systems: a random number of random affine equations leaves exactly one
solution with inverse-polynomial probability.
-/

noncomputable section

namespace DecodingHard

open Complexity PromiseProblem Finset Matrix

variable {n : ℕ}

/-- A uniform affine function takes independent uniform values at two distinct points. -/
theorem pr_both_zero (z z' : Word n) :
    ((unif (Test n)).pr fun a => test a z = 0 ∧ test a z' = 0) = if z = z' then 1 / 2 else 1 / 4 := by
  let x : Test n := Fin.cons 1 z
  let x' : Test n := Fin.cons 1 z'
  have signs (a : Test n) : (if test a z = 0 ∧ test a z' = 0 then 1 else 0 : ℝ) =
      (1 + bitSign (x ⬝ᵥ a) + bitSign (x' ⬝ᵥ a) + bitSign ((x - x') ⬝ᵥ a)) / 4 := by
    rw [sub_dotProduct, bitSign_sub, show x ⬝ᵥ a = test a z from dotProduct_comm ..,
      show x' ⬝ᵥ a = test a z' from dotProduct_comm ..]
    rcases F2.eq_zero_or_one (test a z), F2.eq_zero_or_one (test a z') with ⟨h | h, h' | h'⟩ <;> norm_num [h, h']
  have nonzero (z : Word n) : (Fin.cons 1 z : Test n) ≠ 0 := fun h => one_ne_zero (α := F2) (congrFun h 0)
  have same : x - x' = 0 ↔ z = z' := sub_eq_zero.trans ⟨fun h => funext fun i => congrFun h i.succ, fun h => by simp [x, x', h]⟩
  simp only [Law.pr_eq, signs, Law.ex_div_const, Law.ex_add, Law.ex_const, Cube.ex_bitSign_dotProduct, same]
  rw [ite_eq_right (nonzero z), ite_eq_right (nonzero z')]
  split_ifs <;> norm_num

/-- If `p` points are expected to satisfy the new equations, then exactly one does with probability at least `p - p²`. -/
theorem le_pr_one_left (Z : Finset (Word n)) (t : ℕ) : #Z / 2 ^ t - (#Z / 2 ^ t : ℝ) ^ 2 ≤
    (unif (Fin t → Test n)).pr fun A => #{z ∈ Z | ∀ i, test (A i) z = 0} = 1 := by
  let μ := unif (Fin t → Test n)
  let left (A : Fin t → Test n) : ℕ := #{z ∈ Z | ∀ i, test (A i) z = 0}
  have pair (z z') : (μ.pr fun A => ∀ i, test (A i) z = 0 ∧ test (A i) z' = 0) = (if z = z' then 1 / 2 else 1 / 4) ^ t := by
    rw [pr_unif_forall fun a => test a z = 0 ∧ test a z' = 0, pr_both_zero, Fintype.card_fin]
  have first : (μ.ex fun A => left A) = #Z / 2 ^ t := by
    have single (z) : (μ.pr fun A => ∀ i, test (A i) z = 0) = (2 ^ t)⁻¹ := by simpa using pair z z
    simp only [left, μ.ex_card_filter, single, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have second : (μ.ex fun A => left A ^ 2) ≤ #Z / 2 ^ t + (#Z / 2 ^ t : ℝ) ^ 2 := calc
    _ = ∑ z ∈ Z, ∑ z' ∈ Z, μ.pr fun A => ∀ i, test (A i) z = 0 ∧ test (A i) z' = 0 := by
      rw [← sum_product', ← μ.ex_card_filter]
      refine μ.ex_congr fun A => ?_
      rw [sq, ← Nat.cast_mul, ← card_product, ← filter_product]
      simp only [forall_and]
    _ ≤ ∑ z ∈ Z, ∑ z' ∈ Z, ((if z = z' then (1 / 2) ^ t else 0) + ((1 / 2) ^ 2) ^ t : ℝ) :=
      sum_le_sum fun z _ => sum_le_sum fun z' _ => by rw [pair]; split_ifs <;> norm_num
    _ = _ := by
      simp +contextual only [sum_add_distrib, sum_ite_eq, ite_true, sum_const, nsmul_eq_mul]
      rw [← pow_mul, mul_comm 2, pow_mul, _root_.one_div_pow]
      ring
  calc _ ≤ μ.ex fun A => 2 * left A - left A ^ 2 := by rw [μ.ex_sub, μ.ex_const_mul, first]; linarith
    _ ≤ μ.ex fun A => if left A = 1 then 1 else 0 := μ.ex_mono fun A => by
      match left A with
      | 0 | 1 => norm_num
      | k + 2 => rw [ite_eq_right (by omega)]; push_cast; linarith [k.cast_nonneg (α := ℝ), sq_nonneg (k : ℝ)]
    _ = _ := (μ.pr_eq _).symm

/-- **Lemma 6.2.** For the right number of equations, exactly one point is left with probability at least 3/16. -/
theorem exists_isolating {Z : Finset (Word n)} (some : Z.Nonempty) :
    ∃ t ≤ n + 1, 3 / 16 ≤ (unif (Fin t → Test n)).pr fun A => #{z ∈ Z | ∀ i, test (A i) z = 0} = 1 := by
  refine ⟨Nat.clog 2 #Z + 1, Nat.succ_le_succ (Nat.clog_le_of_le_pow (by simpa using Z.card_le_univ)),
    le_trans ?_ (le_pr_one_left ..)⟩
  have upper : (#Z : ℝ) ≤ 2 ^ Nat.clog 2 #Z := by exact_mod_cast Nat.le_pow_clog one_lt_two #Z
  have lower : (2 : ℝ) ^ Nat.clog 2 #Z < 2 * #Z := by exact_mod_cast Nat.pow_clog_lt_mul one_lt_two some.card_pos
  have half : (#Z : ℝ) / 2 ^ (Nat.clog 2 #Z + 1) ≤ 1 / 2 := (div_le_iff₀ (by positivity)).2 (by rw [pow_succ]; linarith)
  have quarter : 1 / 4 ≤ (#Z : ℝ) / 2 ^ (Nat.clog 2 #Z + 1) := (le_div_iff₀ (by positivity)).2 (by rw [pow_succ]; linarith)
  generalize (#Z : ℝ) / 2 ^ (Nat.clog 2 #Z + 1) = p at half quarter
  linarith [mul_nonneg (sub_nonneg.2 half) (sub_nonneg.2 quarter)]

/-- Add some affine equations to a system. -/
def QuadraticSystem.add (Q : QuadraticSystem) (A : List (Test Q.n)) : QuadraticSystem :=
  ⟨Q.n, Q.equations ++ A.map fun a => vecMulVec a Test.one⟩

theorem mem_solutions_add {Q : QuadraticSystem} {A : List (Test Q.n)} {z : Word Q.n} :
    z ∈ (Q.add A).solutions ↔ z ∈ Q.solutions ∧ ∀ a ∈ A, test a z = 0 :=
  List.forall_mem_append.trans <| and_congr_right' <| List.forall_mem_map.trans <| forall₂_congr fun a _ =>
    Eq.congr_left ((quadratic_vecMulVec a .one z).trans (by simp))

/-- **The theorem of Valiant and Vazirani.** The number of equations is drawn from a range whose size is a power of two, so that
fair coins draw it exactly. -/
theorem isolate {X : Type} [Coded X] {A : PromiseProblem X} (h : A.ReducesTo Solvability) :
    OneSidedReduces A UniqueSolvability := by
  classical
  obtain ⟨Q, hQ, yes, no⟩ := h
  let ℓ (a : X) := Nat.clog 2 ((Q a).n + 2)
  have range : PBound enc fun a => 2 ^ ℓ a := (show PTime enc fun a => 2 * ((Q a).n + 2) by polytime).pbound.of_le
    fun a => (Nat.pow_clog_lt_mul one_lt_two (Nat.succ_pos _)).le
  refine .of_uniform (fun a (ω : Word (ℓ a) × (Fin ((Q a).n + 1) → Test (Q a).n)) => (Q a).add ((List.ofFn ω.2).take (num ω.1)))
    (fun a => 2 ^ ℓ a * 6) (by polytime) (by polytime) (by polytime) (fun a => by positivity) (fun a h => ?_)
    fun a h ω => Set.eq_empty_of_forall_notMem fun z hz => no a h ⟨z, (mem_solutions_add.1 hz).1⟩
  obtain ⟨t, le, often⟩ := exists_isolating (Z := {z | z ∈ (Q a).solutions}) ((yes a h).imp fun z hz => by simpa using hz)
  have drawn : num (bin (ℓ a) t) = t := num_bin ((Nat.lt_succ_of_le le).trans_le (Nat.le_pow_clog one_lt_two _))
  rw [← pr_unif_comp (law_restrict (Fin.castLE_injective le))] at often
  rw [pr_unif_prod, Nat.cast_mul, ← one_div_mul_one_div]
  refine le_trans (mul_le_mul ?_ ?_ (by norm_num) (Law.pr_nonneg ..))
    (Law.mass_mul_le_ex _ (fun _ => Law.pr_nonneg ..) (bin (ℓ a) t))
  · exact le_of_eq (by rw [pr_unif_eq]; simp)
  refine le_trans (le_trans (by norm_num) often) (Law.pr_mono _ fun A one => ?_)
  have first : (List.ofFn A).take t = List.ofFn fun i => A (Fin.castLE le i) :=
    List.ext_getElem (by simpa using le) fun i _ _ => by simp only [List.getElem_take, List.getElem_ofFn]; rfl
  obtain ⟨z, hz⟩ := card_eq_one.1 one
  refine ⟨z, Set.ext fun x : Word (Q a).n =>
    mem_solutions_add.trans (Iff.trans ?_ ((Finset.ext_iff.1 hz x).trans mem_singleton))⟩
  simp only [drawn, first, List.forall_mem_ofFn_iff, mem_filter, mem_univ, true_and]

theorem uniqueSolvability_hard : NPHardUnderRandomizedReductions UniqueSolvability := isolate circuitSAT_reducesTo_solvability

end DecodingHard
