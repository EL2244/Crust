import MirrorTheory.Definitions
import MirrorTheory.Greedy.Surplus
/-!
# Symmetry tells us the first forecasts

We translate the fixed set by a random element of the group. Then the whole greedy process is invariant, so all points of an orbit
are equally likely to be covered, and the product of the first forecasts is the number `b i` of Section 3.
-/
noncomputable section
open Finset
open scoped Pointwise

namespace MirrorTheory.RandomSets
variable {H Ω C : Type} [Group H] [MulAction H Ω] [DecidableEq Ω]

theorem disjoint_translate (g : H) (B U : Finset Ω) : Disjoint (g • B) (g • U) ↔ Disjoint B U :=
  disjoint_image (MulAction.injective g)

variable (H) in
/-- The distributions of the sets, with `F` replaced by a random translate. -/
def symmetric [Fintype H] (R : RandomSets Ω C) : ℕ → Law (Finset Ω)
  | 0 => (unif H).bind fun g => (R.μ 0).map (g • ·)
  | j + 1 => R.μ (j + 1)

theorem symmetric_of_pos [Fintype H] (R : RandomSets Ω C) {j : ℕ} (hj : 0 < j) : R.symmetric H j = R.μ j := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'; rfl

variable [DecidableEq C]

/-- The set `U` has as many points in each orbit as the sets before `j` have together. -/
def Fills (R : RandomSets Ω C) (j : ℕ) (U : Finset Ω) : Prop := ∀ c, #{x ∈ U | R.orbit x = c} = ∑ i ∈ range j, R.count i c

variable {R : RandomSets Ω C} {i j : ℕ} {U B : Finset Ω}

omit [DecidableEq Ω] in
theorem fills_zero : R.Fills 0 U ↔ U = ∅ := by simp [Fills, eq_empty_iff_forall_notMem]

theorem Fills.union (hU : R.Fills j U) (hB : ∀ c, #{x ∈ B | R.orbit x = c} = R.count j c) (disjoint : Disjoint B U) :
    R.Fills (j + 1) (U ∪ B) := fun c => by
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter disjoint.symm), hU, hB, sum_range_succ]

variable [Fintype C]

omit [DecidableEq Ω] in
theorem card_eq_sum_counts {a : C → ℕ} (hB : ∀ c, #{x ∈ B | R.orbit x = c} = a c) : #B = ∑ c, a c := by
  simpa only [hB] using card_eq_sum_card_fiberwise (f := R.orbit) (s := B) (t := univ) fun _ _ => mem_univ _

omit [DecidableEq Ω] in
theorem Fills.card_eq (hU : R.Fills j U) : #U = ∑ i ∈ range j, R.n i := (card_eq_sum_counts hU).trans sum_comm

namespace Hypotheses
variable [Fintype Ω] (h : R.Hypotheses H)
include h

/-- An invariant random set with `a` points in an orbit contains each of them with probability `a / N_c`. -/
theorem pr_mem_eq {ν : Law (Finset Ω)} (invariant : ∀ g : H, ν.map (g • ·) = ν) {a : C → ℕ}
    (counts : ∀ B ∈ ν.support, ∀ c, #{x ∈ B | R.orbit x = c} = a c) (x : Ω) :
    ν.pr (x ∈ ·) = a (R.orbit x) / R.orbitSize (R.orbit x) := by
  rw [eq_div_iff (Nat.cast_ne_zero.2 (h.N_pos.trans_le (h.N_le _)).ne'), mul_comm]
  calc R.orbitSize (R.orbit x) * ν.pr (x ∈ ·) = ∑ y with R.orbit y = R.orbit x, ν.pr (y ∈ ·) := by
        rw [← nsmul_eq_mul, orbitSize, ← sum_const]
        refine sum_congr rfl fun y hy => ?_
        obtain ⟨g, rfl⟩ := (h.orbit_eq_iff y x).1 (mem_filter.1 hy).2
        conv_lhs => rw [← invariant g]
        simp
    _ = ν.ex fun _ => a (R.orbit x) := by
        rw [← Law.ex_card_filter]
        refine Law.ex_congr_support _ fun B hB => ?_
        rw [← counts B hB]
        congr 2; ext y; simp [and_comm]
    _ = _ := Law.ex_const _ _

theorem b_nonneg (hi : i ≤ R.k') : 0 ≤ R.b i :=
  prod_nonneg fun c _ => pow_nonneg (sub_nonneg.2 (div_le_one_of_le₀
    (Nat.cast_le.2 ((sum_le_sum_of_subset (range_mono (by omega))).trans (h.room c))) (Nat.cast_nonneg _))) _

variable [Fintype H]

theorem symmetric_invariant (hj : j ≤ R.k') (g : H) : (R.symmetric H j).map (g • ·) = R.symmetric H j := by
  obtain _ | j := j
  · conv_rhs => rw [symmetric, ← law_mul_left g]
    simp only [symmetric, Law.bind_map, Law.map_map, law_bind, mul_smul]
  · exact h.invariant _ (mem_Icc.2 ⟨j.succ_pos, hj⟩) g

theorem symmetric_count (hj : j ≤ R.k') : ∀ B ∈ (R.symmetric H j).support, ∀ c, #{x ∈ B | R.orbit x = c} = R.count j c := by
  obtain _ | j := j
  · simp only [symmetric, Law.mem_support_bind, Law.mem_support_map]
    rintro _ ⟨g, -, F, hF, rfl⟩ c
    rw [smul_finset_def, filter_image, card_image_of_injective _ (MulAction.injective g), ← h.count_eq 0 hj F hF]
    simp only [fun x => ((h.orbit_eq_iff x (g • x)).2 ⟨g, rfl⟩).symm]
  · exact h.count_eq _ hj

theorem symmetric_point_le (hj : j ≤ R.k') (x : Ω) : (R.symmetric H j).pr (x ∈ ·) ≤ R.n j / R.N := by
  rw [h.pr_mem_eq (h.symmetric_invariant hj) (h.symmetric_count hj)]
  exact div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)))
    (Nat.cast_pos.2 h.N_pos) (Nat.cast_le.2 (h.N_le _))

variable (small : R.s ≤ 1 / 8)

/-- The greedy process for the translated set `F` and the sets with at least two points. -/
def greedy : Greedy Ω where
  N := R.N
  k := R.k
  μ := R.symmetric H
  n := R.n
  w := R.w
  N_pos := Nat.cast_pos.2 h.N_pos
  card_eq _ hj B hB := card_eq_sum_counts (h.symmetric_count (hj.trans h.k_le) B hB)
  point_le _ hj := h.symmetric_point_le (hj.trans h.k_le)
  large := h.large
  n_sorted := h.n_sorted
  w_sorted := h.w_sorted
  intersection i hi j hj := by
    have := mem_Ico.1 hj
    rw [R.symmetric_of_pos (j := i) (by omega), R.symmetric_of_pos this.1]
    exact h.intersection i hi j hj
  codegree i hi := R.symmetric_of_pos (H := H) (mem_Icc.1 hi).1 ▸ h.codegree i hi
  small := small

theorem greedy_invariant (hj : j ≤ R.k) (g : H) : ((h.greedy small).μ j).map (g • ·) = (h.greedy small).μ j :=
  h.symmetric_invariant (hj.trans h.k_le) g

theorem free_translate (hj : j ≤ R.k) (g : H) (U : Finset Ω) :
    (h.greedy small).free j (g • U) = (h.greedy small).free j U := by
  rw [Greedy.free, ← h.greedy_invariant small hj g]
  simp only [Law.pr_map, disjoint_translate, Greedy.free]

theorem draw_translate (hj : j ≤ R.k) (g : H) (U : Finset Ω) :
    (h.greedy small).draw j (g • U) = ((h.greedy small).draw j U).map (g • ·) := by
  rw [Greedy.draw, ← h.greedy_invariant small hj g]
  simp only [Law.cond_map, disjoint_translate, Greedy.draw]

theorem run_translate (hi : i ≤ R.k) (g : H) (U : Finset Ω) :
    (h.greedy small).run j (g • U) i = ((h.greedy small).run j U i).map (g • ·) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [Greedy.run, ih (by omega)]
    split_ifs
    · simp only [Law.map_bind, Law.bind_map, h.draw_translate small (j := i) (by omega), Law.map_map, smul_finset_union]
    · rfl

theorem surplus_translate (g : H) (U : Finset Ω) :
    (h.greedy small).surplus j (g • U) = (h.greedy small).surplus j U :=
  sum_congr rfl fun i hi => by
    simp only [h.run_translate small (mem_Icc.1 hi).2, Law.ex_map, h.free_translate small (mem_Icc.1 hi).2]

theorem covered_fills (hi : i ≤ R.k) : ∀ U ∈ ((h.greedy small).covered i).support, R.Fills i U := by
  induction i with
  | zero => simp [fills_zero]
  | succ i ih =>
    have hi : i ≤ R.k := by omega
    simp only [Greedy.covered_succ, Law.mem_support_bind, Law.mem_support_map]
    rintro _ ⟨U, hU, B, hB, rfl⟩
    obtain ⟨hB, disjoint⟩ := (Law.mem_support_cond ((h.greedy small).free_pos hi (ih hi U hU).card_eq.le)).1 hB
    exact (ih hi U hU).union (h.symmetric_count (hi.trans h.k_le) B hB) disjoint

/-- Equation (4.3). -/
theorem pr_mem_covered (hi : i ≤ R.k) (x : Ω) :
    ((h.greedy small).covered i).pr (x ∈ ·) = (∑ j ∈ range i, R.count j (R.orbit x) : ℕ) / R.orbitSize (R.orbit x) :=
  h.pr_mem_eq (fun g => (h.run_translate small hi g ∅).symm) (h.covered_fills small hi) x

theorem greedy_b (hi : i ≤ R.k) : (h.greedy small).b i = R.b i := by
  refine (Law.ex_congr_support _ fun S hS => ?_).trans (Law.ex_const _ _)
  rw [← prod_fiberwise S R.orbit]
  refine prod_congr rfl fun c _ => ?_
  rw [← h.symmetric_count (hi.trans h.k_le) S hS c, ← prod_const]
  exact prod_congr rfl fun x hx => by rw [Law.pr_not, h.pr_mem_covered small hi, (mem_filter.1 hx).2]

/-- Translating `F` does not change the gain from repeats. -/
theorem greedy_γ : (h.greedy small).γ = R.γ := by
  refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_
  obtain ⟨pos, hi⟩ := mem_Icc.1 hi
  simp only [Greedy.repeats, greedy, R.symmetric_of_pos pos]
  obtain _ | j := j
  · simp only [symmetric, Law.ex_bind, Law.ex_map]
    refine (Law.ex_comm _ _ _).trans ((Law.ex_congr _ fun g => ?_).trans (Law.ex_const _ _))
    conv_lhs => rw [← h.invariant i (mem_Icc.2 ⟨pos, hi.trans h.k_le⟩) g]
    simp only [Law.ex_map, ← smul_finset_inter, card_smul_finset]
  · rfl

end Hypotheses
end MirrorTheory.RandomSets
