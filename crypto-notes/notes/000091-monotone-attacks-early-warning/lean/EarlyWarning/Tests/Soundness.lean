import EarlyWarning.Tests.Trees
import Shared.LinearAlgebra.Convexity

/-!
# Families of a weak attack die out (Lemma 6.7, for one tree)

Let the attack solve `v` errors with probability at most `p v`. It need not be monotone. We bound the probability that a tree is
marked, and an exponential moment of its calls. Both are charged to the solved nodes, and each node is distributed as a
fresh instance.

The two bounds are the paper's sums over `ℓ`, with `m_ℓ = n₁ ⋯ n_ℓ p(v_ℓ)`, written by Horner's rule.
-/

noncomputable section
namespace EarlyWarning.Tests
open Real

/-! ## The two bounds -/

/-- `1 / (κ_ℓ + 1)`. -/
def markWeight (gen : Generation) : ℝ := if gen.threshold = ⊤ then 0 else 1 / (gen.threshold.toNat + 1)

/-- `∑ m_ℓ / (κ_ℓ + 1)`. -/
def markingBound (p : ℕ → ℝ) : List Generation → ℝ
  | [] => 0
  | gen :: later => gen.branching * (markWeight gen * p gen.errors + markingBound p later)

/-- `Z̄_ℓ = min (Z̄_{ℓ-1} n_ℓ, κ_ℓ)`, the largest number of nodes of a generation that can get children. -/
def mostParents (gen : Generation) (Z : ℕ) : ℕ :=
  if gen.threshold = ⊤ then Z * gen.branching else min (Z * gen.branching) gen.threshold.toNat

/-- The number of children of a parent, which is zero after the last generation. -/
def nextBranching (generations : List Generation) : ℕ := (generations.head?.map (·.branching)).getD 0

/-- The slope of the chord of `z ↦ exp (θ z n)` from 0 to `Z`. The case `Z = 0` is set apart because interval arithmetic cannot
divide by zero. -/
def chordSlope (θ : ℝ) (n Z : ℕ) : ℝ := if Z = 0 then 0 else (exp (θ * (Z * n)) - 1) / Z

/-- `∑ m_ℓ / Z̄_ℓ · (exp (θ W̄_ℓ) - exp (θ W̄_{ℓ-1}))`. -/
def momentBound (p : ℕ → ℝ) (θ : ℝ) : List Generation → (Z : ℕ) → ℝ
  | [], _ => 0
  | gen :: later, Z =>
    let Z' := mostParents gen Z
    let n' := nextBranching later
    gen.branching * (chordSlope θ n' Z' * p gen.errors + exp (θ * (Z' * n')) * momentBound p θ later Z')

theorem markWeight_nonneg (gen : Generation) : 0 ≤ markWeight gen := by
  rw [markWeight]
  split_ifs <;> positivity

theorem one_le_markWeight_mul {gen : Generation} {z : ℕ} (h : gen.threshold < z) : 1 ≤ markWeight gen * z := by
  obtain ⟨κ, hκ⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt h)
  rw [← hκ, Nat.cast_lt] at h
  rw [markWeight, ← hκ, ite_eq_right (ENat.natCast_ne_top κ), ENat.toNat_natCast, one_div, inv_mul_eq_div,
    le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast h

theorem le_mostParents {gen : Generation} {z Z : ℕ} (h : ¬gen.threshold < z) (le : z ≤ Z * gen.branching) :
    z ≤ mostParents gen Z := by
  rw [mostParents]
  split_ifs with top
  · exact le
  obtain ⟨κ, hκ⟩ := ENat.ne_top_iff_exists.1 top
  rw [← hκ, Nat.cast_lt] at h
  rw [← hκ, ENat.toNat_natCast]
  omega

theorem chordSlope_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (n Z : ℕ) : 0 ≤ chordSlope θ n Z := by
  rw [chordSlope]
  split_ifs
  exacts [le_rfl, div_nonneg (sub_nonneg.2 (one_le_exp (by positivity))) (Nat.cast_nonneg _)]

/-- The exponential function lies below its chord. -/
theorem exp_le_chord (θ : ℝ) (n : ℕ) {z Z : ℕ} (le : z ≤ Z) : exp (θ * (z * n)) ≤ 1 + chordSlope θ n Z * z := by
  rcases z.eq_zero_or_pos with rfl | pos
  · simp
  have chord := (convexOn_exp.comp_mul_add convex_univ (θ * n) 0 fun _ _ => trivial).mul_le_chord (x := 0) (y := z) (z := Z)
    trivial trivial (Nat.cast_nonneg z) (Nat.cast_le.2 le)
  simp only [add_zero, mul_zero, exp_zero, sub_zero] at chord
  rw [mul_assoc θ, mul_assoc θ, mul_comm (n : ℝ), mul_comm (n : ℝ)] at chord
  rw [chordSlope, ite_eq_right (by omega), ← sub_le_iff_le_add', div_mul_eq_mul_div,
    le_div_iff₀ (Nat.cast_pos.2 (lt_of_lt_of_le pos le))]
  linarith

/-! ## Charging the nodes -/

variable {Ω Setup Input Output : Type} [Finite Ω] [Nonempty Ω] {P : Problem Ω Setup Input Output} {A : Input → Output}
  {F : Setup → List Ω → ℝ} {v : ℕ} {c : ℝ}

/-- `F` charges each node an amount whose mean, on a fresh instance with `v` errors, is at most `c`. -/
structure IsCharge (P : Problem Ω Setup Input Output) (v : ℕ) (c : ℝ) (F : Setup → List Ω → ℝ) : Prop where
  nonneg : ∀ ρ x, 0 ≤ F ρ x
  mean : (P.setup.ex fun ρ => (randomList Ω v).ex (F ρ)) ≤ c

namespace IsCharge

theorem zero : IsCharge P v 0 fun _ _ => 0 := ⟨fun _ _ => le_rfl, by simp⟩

theorem const_mul (h : IsCharge P v c F) {a : ℝ} (ha : 0 ≤ a) : IsCharge P v (a * c) fun ρ x => a * F ρ x :=
  ⟨fun ρ x => mul_nonneg ha (h.nonneg ρ x), by simpa only [Law.ex_const_mul] using mul_le_mul_of_nonneg_left h.mean ha⟩

theorem sum_nonneg (h : IsCharge P v c F) (ρ : Setup) (nodes : List (List Ω)) : 0 ≤ (nodes.map (F ρ)).sum :=
  List.sum_nonneg (List.forall_mem_map.2 fun x _ => h.nonneg ρ x)

/-- A charge of `w + F` on each solved node of a generation can be passed on to the parents. -/
theorem to_parents {gen : Generation} (h : IsCharge P gen.errors c F) (le : v ≤ gen.errors) {w p : ℝ} (hw : 0 ≤ w)
    (weak : P.success A gen.errors ≤ p) : ∃ F', IsCharge P v (gen.branching * (w * p + c)) F' ∧ ∀ ρ parents,
      ((gen.children parents).ex fun nodes => w * (solvedAmong P A ρ nodes).length + ((solvedAmong P A ρ nodes).map (F ρ)).sum) ≤
        (parents.map (F' ρ)).sum := by
  classical
  let each ρ y := w * (if P.Solves A ρ y then 1 else 0) + F ρ y
  refine ⟨fun ρ x => gen.branching * (child gen x).ex (each ρ), ⟨fun ρ x => ?_, ?_⟩, fun ρ parents => ?_⟩
  · exact mul_nonneg (Nat.cast_nonneg _)
      (Law.ex_nonneg _ _ fun y => add_nonneg (mul_nonneg hw (by split_ifs <;> norm_num)) (h.nonneg ρ y))
  · simp only [Law.ex_const_mul, ex_ex_child _ le]
    simp only [each, Law.ex_add, Law.ex_const_mul, ← Law.pr_eq]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left weak hw) h.mean) (Nat.cast_nonneg _)
  · refine (Law.ex_mono _ fun nodes => ?_).trans_eq (ex_children_sum gen parents (each ρ))
    unfold solvedAmong
    induction nodes with
    | nil => simp
    | cons y nodes ih =>
      rw [List.map_cons, List.sum_cons]
      by_cases solved : P.Solves A ρ y
      · rw [List.filter_cons_of_pos (by simpa using solved), List.length_cons, List.map_cons, List.sum_cons, Nat.cast_succ,
          show each ρ y = w + F ρ y by simp [each, solved]]
        linarith
      · rw [List.filter_cons_of_neg (by simpa using solved), show each ρ y = F ρ y by simp [each, solved]]
        linarith [h.nonneg ρ y]

end IsCharge

variable {p : ℕ → ℝ} {θ : ℝ} {generations : List Generation}

/-- By Markov's inequality, marking is paid for by a charge of `1 / (κ_ℓ + 1)` on each solved node. -/
theorem exists_charge_for_marking (h : Admissible v generations)
    (weak : ∀ gen ∈ generations, P.success A gen.errors ≤ p gen.errors) :
    ∃ F, IsCharge P v (markingBound p generations) F ∧
      ∀ ρ parents, warns (P.grow ρ generations parents) A ≤ (parents.map (F ρ)).sum := by
  induction h with
  | nil => exact ⟨_, .zero, by simp⟩
  | @cons v gen later le _ ih =>
    rw [List.forall_mem_cons] at weak
    obtain ⟨F, charge, pays⟩ := ih weak.2
    obtain ⟨F', charge', passed⟩ := charge.to_parents le (markWeight_nonneg gen) weak.1
    refine ⟨F', charge', fun ρ parents => le_trans ?_ (passed ρ parents)⟩
    rw [warns_grow]
    refine Law.ex_mono _ fun nodes => ?_
    split_ifs with marked
    · exact le_add_of_le_of_nonneg (one_le_markWeight_mul marked) (charge.sum_nonneg ρ _)
    · exact le_add_of_nonneg_of_le (mul_nonneg (markWeight_nonneg gen) (Nat.cast_nonneg _)) (pays ρ _)

/-- By convexity, the calls after the next generation are paid for by a fixed charge on each solved node. -/
theorem exists_charge_for_calls (h : Admissible v generations)
    (weak : ∀ gen ∈ generations, P.success A gen.errors ≤ p gen.errors) (hθ : 0 ≤ θ) (Z : ℕ) :
    ∃ F, IsCharge P v (momentBound p θ generations Z) F ∧ ∀ ρ parents, parents.length ≤ Z →
      (P.grow ρ generations parents).moment A θ ≤
        exp (θ * (parents.length * nextBranching generations)) * (1 + (parents.map (F ρ)).sum) := by
  induction h generalizing Z with
  | nil => exact ⟨_, .zero, by simp [Problem.grow, Procedure.moment_ret, nextBranching]⟩
  | @cons v gen later le _ ih =>
    rw [List.forall_mem_cons] at weak
    obtain ⟨F, charge, pays⟩ := ih weak.2 (mostParents gen Z)
    have slope := chordSlope_nonneg hθ (nextBranching later) (mostParents gen Z)
    obtain ⟨F', charge', passed⟩ :=
      (charge.const_mul (exp_pos (θ * (mostParents gen Z * nextBranching later))).le).to_parents le slope weak.1
    refine ⟨F', charge', fun ρ parents few => ?_⟩
    rw [moment_grow]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (add_le_add ((gen.children parents).ex_const 1).le (passed ρ parents)))
      (exp_pos _).le
    rw [← Law.ex_add]
    refine Law.ex_mono_support _ fun nodes h => ?_
    have bounded : (solvedAmong P A ρ nodes).length ≤ Z * gen.branching :=
      (List.length_filter_le _ _).trans ((length_children h).trans_le (Nat.mul_le_mul_right _ few))
    generalize solvedAmong P A ρ nodes = solved at bounded ⊢
    have nonneg := charge.sum_nonneg ρ solved
    rw [List.sum_map_mul_left]
    split_ifs with marked
    · exact le_add_of_nonneg_right (by positivity)
    have few := le_mostParents marked bounded
    have growth : exp (θ * (solved.length * nextBranching later)) ≤ exp (θ * (mostParents gen Z * nextBranching later)) := by gcongr
    linarith [pays ρ solved few, exp_le_chord θ (nextBranching later) few, mul_le_mul_of_nonneg_right growth nonneg]

/-! ## One tree -/

variable {plan : Plan} (valid : plan.IsValid) (weak : ∀ gen ∈ plan.generations, P.success A gen.errors ≤ p gen.errors)
include valid weak

/-- The first half of Lemma 6.7: a tree is marked with probability at most the paper's `p`. -/
theorem marked_le : warns (P.growTree plan.generations) A ≤ markingBound p plan.generations := by
  obtain ⟨F, charge, pays⟩ := exists_charge_for_marking valid.admissible weak
  exact (P.setup.ex_mono fun ρ => (pays ρ [[]]).trans (by simp)).trans charge.mean

/-- The second half: the exponential moment of a tree's calls. The call for the root contributes the term `θ`. -/
theorem moment_le (hθ : 0 ≤ θ) : (P.growTree plan.generations).moment A θ ≤ exp (θ + momentBound p θ plan.generations 1) := by
  obtain ⟨F, charge, pays⟩ := exists_charge_for_calls valid.admissible weak hθ 1
  calc _ ≤ P.setup.ex fun ρ => exp θ * (1 + (randomList Ω 0).ex (F ρ)) :=
        P.setup.ex_mono fun ρ => (pays ρ [[]] le_rfl).trans (by simp [nextBranching, valid.one_root])
    _ ≤ _ := by
      rw [Law.ex_const_mul, Law.ex_add, Law.ex_const, exp_add]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos θ).le
      linarith [charge.mean, add_one_le_exp (momentBound p θ plan.generations 1)]

end EarlyWarning.Tests
