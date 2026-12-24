import LubyRackoffSix.Middle.SameValue

/-!
# Counting witnesses (Section 6.4)

The weights of the paths and forks with each kind of accident, summed over the two queries `t` and `j` of the new equation.
-/

noncomputable section
namespace LubyRackoffSix.Words
open Finset

variable {G H ι : Type} [Fintype ι] [Group G] [Fintype G] {w : Words ι G H} {N : ℕ} {K : Finset StepType}

theorem weight_related (x x' : ι × G) : weight N (w.related x x') = 𝟙[x.1 ≠ x'.1 ∧ w.r x.1 = w.r x'.1] := weight_no_steps _

variable (sparse : 3 * w.density N < 1) {Q : ι → Accident ι G} {f : ι → ι → ℝ}
include sparse

local notation "n" => classSize w.l
local notation "γ₃" => w.gain N (allowedTypes false)
local notation "γ₁" => w.gain N (allowedTypes true)

/-- Two chains, when an accident at the queries `v` and `v'` weighs at most `f v v'`. -/
theorem weight_twoChains_le (K K' : Finset StepType) (y y' : ι × G) {Q : Accident ι G}
    (h : ∀ x x', weight N (Q x x') ≤ f x.1 x'.1) :
    weight N (w.twoChains K K' y y' Q) ≤ ∑ v, w.link N K y.1 v * ∑ v', w.link N K' y'.1 v' * f v v' :=
  weight_reaching_le_link sparse fun x => weight_reaching_le_link sparse (h x)

/-- Paths, likewise. -/
theorem sum_weight_path_le (h : ∀ t x x', weight N (Q t x x') ≤ f x.1 x'.1) :
    ∑ t, ∑ j, weight N (w.paths t j (Q t)) ≤ γ₃ * γ₁ * ∑ v, ∑ v', f v v' * (n v * n v') :=
  calc _ ≤ ∑ t, ∑ j, ∑ v, w.link N (allowedTypes false) t v * ∑ v', w.link N (allowedTypes true) j v' * f v v' :=
        sum_le_sum fun t _ => sum_le_sum fun j _ => weight_twoChains_le sparse _ _ (t, w.r t) (j, w.r j) (h t)
    _ = _ := by
        have starts K (φ : ι → ℝ) : ∑ t, ∑ v, w.link N K t v * φ v = ∑ v, w.gain N K * n v * φ v :=
          sum_comm.trans (sum_congr rfl fun v _ => by simp only [← sum_mul, w.link_comm N K _ v, sum_link K sparse])
        rw [sum_congr rfl fun t _ => sum_comm]
        simp only [← mul_sum, starts]
        simp only [mul_sum]
        congr! 2
        ring

/-- Forks, likewise. The query `i` is where the stem enters the class at which the fork branches. -/
theorem sum_weight_fork_le (h : ∀ t x x', weight N (Q t x x') ≤ f x.1 x'.1) :
    ∑ t, weight N (w.forks K t (Q t)) ≤ w.gain N K * ∑ i, ∑ v, w.link N K i v * ∑ v', w.link N K i v' * f v v' :=
  have branches t y : weight N (w.twoChains K K y y (Q t)) ≤ ∑ v, w.link N K y.1 v * ∑ v', w.link N K y.1 v' * f v v' :=
    weight_twoChains_le sparse K K y y (h t)
  (sum_le_sum fun t _ => weight_chains_add_le (branches t)).trans
    (sum_overChains_query_le sparse fun i => (weight_nonneg _ _).trans (branches i (i, 1)))

/-- **Cases (a) and (e):** paths that end in one more equation. -/
theorem sum_weight_luckyPath_le (h : ∀ t x x', weight N (Q t x x') = (N : ℝ)⁻¹) :
    ∑ t, ∑ j, weight N (w.paths t j (Q t)) ≤ γ₃ * γ₁ * ((∑ i, n i) ^ 2 / N) := by
  refine (sum_weight_path_le sparse (f := fun _ _ => (N : ℝ)⁻¹) fun t x x' => (h t x x').le).trans_eq ?_
  simp only [← mul_sum, ← sum_mul]
  ring

/-- **Case (b):** paths that end in related queries. -/
theorem sum_weight_relatedPath_le : ∑ t, ∑ j, weight N (w.paths t j w.related) ≤ γ₃ * γ₁ * relatedness w.l w.r := by
  have le_sq v : n v ≤ n v ^ 2 := le_self_pow₀ (one_le_classSize _ _) two_ne_zero
  refine (sum_weight_path_le sparse (Q := fun _ => w.related) (f := fun v v' => 𝟙[v ≠ v' ∧ w.r v = w.r v'])
    fun _ x x' => (weight_related x x').le).trans
    (mul_le_mul_of_nonneg_left ?_ (mul_pos (gain_pos _ sparse) (gain_pos _ sparse)).le)
  exact sum_le_sum fun v _ => sum_le_sum fun v' _ =>
    ind_mul_le_ind_mul fun _ => mul_le_mul (le_sq v) (le_sq v') (classSize_nonneg _ _) (sq_nonneg _)

/-- **Case (c):** forks that end in related queries. These lie in different classes, so at least one branch has a step. -/
theorem sum_weight_relatedFork_le :
    let c := K.card * w.gain N K / N
    ∑ t, weight N (w.forks K t w.related) ≤ w.gain N K * ((2 * c + c ^ 2 * ∑ i, n i ^ 2) * relatedness w.l w.r) := by
  intro c
  have c0 : 0 ≤ c := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (gain_pos K sparse).le) (Nat.cast_nonneg _)
  have branchings {v v'} (apart : w.l v ≠ w.l v') :
      ∑ i, w.link N K i v * w.link N K i v' ≤ (2 * c + c ^ 2 * ∑ i, n i ^ 2) * (n v ^ 2 * n v' ^ 2) := by
    have expand i : w.link N K i v * w.link N K i v' =
        (c * (𝟙[w.l v = w.l i] * n v + 𝟙[w.l v' = w.l i] * n v) + c ^ 2 * n v * n i ^ 2) * n v' := by
      have size {u} (h : w.l u = w.l i) : n i = n u := by simp only [classSize, h]
      rw [w.link_comm N K i, w.link_comm N K i]
      show (_ + c * _) * (_ + c * _) = _
      by_cases h : w.l v = w.l i <;> by_cases h' : w.l v' = w.l i
      · exact (apart (h.trans h'.symm)).elim
      · rw [ind_pos h, ind_neg h', size h]; ring
      · rw [ind_neg h, ind_pos h', size h']; ring
      · rw [ind_neg h, ind_neg h']; ring
    have one := one_le_classSize w.l v
    have one' := one_le_classSize w.l v'
    have squares : 0 ≤ ∑ i, n i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    calc _ = (c * (n v * 1 + 1 * n v') + c ^ 2 * (∑ i, n i ^ 2) * (1 * 1)) * (n v * n v') := by
          simp only [expand, ← sum_mul, sum_add_distrib, ← mul_sum, ← classSize.eq_1]
          ring
      _ ≤ (c * (n v * n v' + n v * n v') + c ^ 2 * (∑ i, n i ^ 2) * (n v * n v')) * (n v * n v') := by gcongr
      _ = _ := by ring
  refine (sum_weight_fork_le sparse (Q := fun _ => w.related) (f := fun v v' => 𝟙[v ≠ v' ∧ w.r v = w.r v'])
    fun _ x x' => (weight_related x x').le).trans (mul_le_mul_of_nonneg_left ?_ (gain_pos K sparse).le)
  rw [sum_comm, relatedness, mul_sum _ _ (_ + _)]
  refine sum_le_sum fun v _ => ?_
  rw [sum_congr rfl fun i _ => mul_sum _ _ _, sum_comm, mul_sum _ _ (_ + _)]
  refine sum_le_sum fun v' _ => ?_
  rw [sum_congr rfl fun i _ => (mul_assoc _ _ _).symm, ← sum_mul, mul_comm, mul_left_comm]
  exact ind_mul_le_ind_mul fun h => branchings fun e => h.1 (w.apart.eq e h.2)

/-- **Case (f):** forks that end in overlapping swaps. -/
theorem sum_weight_overlapFork_le : ∑ t, weight N (w.forks K t (w.overlap t)) ≤ w.gain N K ^ 3 * ((∑ i, n i ^ 2) / N) := by
  refine (sum_weight_fork_le sparse (f := fun _ _ => (N : ℝ)⁻¹) fun t x x' => (weight_single _).le).trans_eq ?_
  simp only [← sum_mul, sum_link K sparse]
  simp only [mul_sum, sum_div]
  exact sum_congr rfl fun _ _ => by ring

omit sparse in
/-- The cases together. A collision `Y t = Y j` of distinct queries is possible only if `r t ≠ r j`. -/
theorem sum_weight_witness_le_cases :
    ∑ t, ∑ j, 𝟙[w.r t ≠ w.r j] * weight N (w.witnesses t j) ≤
      (∑ i, n i - Fintype.card ι) + ∑ t, ∑ j, weight N (w.paths t j .cycle) + ∑ t, ∑ j, weight N (w.paths t j w.related) +
        Fintype.card ι * ∑ t, weight N (w.forks (allowedTypes false) t w.related) +
        Fintype.card ι * ∑ j, weight N (w.forks (allowedTypes true) j w.related) +
        ∑ t, ∑ j, 𝟙[w.r t ≠ w.r j] * weight N (w.paths t j .sameValue) + ∑ t, ∑ j, weight N (w.paths t j (w.overlap t)) +
        Fintype.card ι * ∑ t, weight N (w.forks (allowedTypes false) t (w.overlap t)) := by
  have each t j : 𝟙[w.r t ≠ w.r j] * weight N (w.witnesses t j) ≤
      (𝟙[w.l t = w.l j] - 𝟙[t = j]) + weight N (w.paths t j .cycle) + weight N (w.paths t j w.related) +
        weight N (w.forks (allowedTypes false) t w.related) + weight N (w.forks (allowedTypes true) j w.related) +
        𝟙[w.r t ≠ w.r j] * weight N (w.paths t j .sameValue) + weight N (w.paths t j (w.overlap t)) +
        weight N (w.forks (allowedTypes false) t (w.overlap t)) := by
    by_cases h : w.r t = w.r j
    · rw [ind_neg (not_not.2 h), zero_mul, zero_mul, add_zero]
      repeat' apply add_nonneg _ (weight_nonneg _ _)
      exact sub_nonneg.2 (ind_mono (congrArg w.l))
    rw [ind_pos h, ind_neg (mt (congrArg w.r) h), one_mul, one_mul, sub_zero, ← weight_no_steps (E := Step ι G) (N := N)]
    have more {P Q : Family (Step ι G)} {x} (h : weight N P ≤ x) := weight_union_le (Q := Q) h le_rfl
    refine (weight_mono ?_).trans (more (more (more (more (more (more (more le_rfl)))))))
    rintro S (h | h | h | ⟨_ | _, h⟩ | h | h | h) <;>
      simp_all only [Set.mem_union, Set.mem_ofPred_eq, anchor, and_self, true_or, or_true]
  refine (sum_le_sum fun t _ => sum_le_sum fun j _ => each t j).trans_eq ?_
  simp only [sum_add_distrib, sum_sub_distrib, sum_ind_eq', sum_const, card_univ, nsmul_eq_mul, mul_one, ← mul_sum, classSize]

end LubyRackoffSix.Words
