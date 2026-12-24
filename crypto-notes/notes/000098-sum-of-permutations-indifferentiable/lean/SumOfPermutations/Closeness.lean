import SumOfPermutations.Closeness.Stability
import SumOfPermutations.Closeness.Histogram

/-!
# The real and the simulated weights are close (Proposition 11.3)

Real permutations give each output to one input. So the real weights satisfy the simulator's equations, except that the
expected histogram stands where the simulator has a flat one. The difference is a convolution, which is small however the
distinguisher has chosen the used outputs, and the equations are stable.
-/

noncomputable section
namespace SumOfPermutations.View
open Finset
open scoped BigOperators
variable {Γ : Graph} {s : View Γ} {P : Params Γ}

/-- What the unevenness of the histogram adds to the demand for each vertex. -/
def ρ (s : View Γ) : Γ.V → ℝ := Γ.A (fun z => s.D z * s.g z) s.β

/-- An unused vertex lies on the edge of exactly one input outside the table. -/
theorem Valid.sum_entryProb_at (hs : s.Valid) {v : Γ.V} (hv : v ∉ s.table.used) :
    ∑ x ∈ s.table.inputsᶜ, ∑ z, ∑ u ∈ Γ.edge v z, s.entryProb ⟨x, u, z⟩ = 1 := by
  simp only [entryProb, Law.pr_eq, ← Law.ex_sum]
  refine (Law.ex_congr_support _ fun π hπ => ?_).trans (Law.ex_const _ 1)
  obtain ⟨answers, entry⟩ := Matching.answer_eq_iff.1 (rfl : π.answer (.inverse v) = _)
  have owner (x : Γ.X) : (∑ z, ∑ u ∈ Γ.edge v z, if π.entry x = ⟨x, u, z⟩ then 1 else 0 : ℝ) =
      if (π.answer (.inverse v)).input = x then 1 else 0 := by
    rw [sum_eq_single (π.color x) (fun z _ ne => by simp [ne.symm]) (by simp)]
    simp only [Entry.mk.injEq, true_and, and_true, sum_ite_eq]
    exact if_congr (Graph.mem_edge_comm.trans ⟨fun h => congrArg Entry.input
      ((Matching.answer_eq_iff (a := .inverse v) (e := π.entry x)).2 ⟨h, rfl⟩),
      fun h => by rwa [← entry, h] at answers⟩) rfl rfl
  simp only [owner, sum_ite_eq]
  refine ite_eq_left (mem_compl.2 fun old => ?_)
  obtain ⟨e, he, same⟩ := Table.mem_inputs.1 old
  rw [← entry, ← same, (hs.mem_support.1 hπ).1 e he] at answers
  exact hv (Table.mem_used.2 ⟨e, he, answers⟩)

/-- The expected histogram outside the table, by subtraction. -/
theorem Valid.sum_colorProb_compl (hs : s.Valid) (z : Γ.Z) :
    ∑ x ∈ s.table.inputsᶜ, s.colorProb x z = Γ.L / Γ.d * (1 + s.D z - s.table.histogram z) := by
  obtain ⟨π, fits⟩ := hs.possible
  have inside : ∑ x ∈ s.table.inputs, s.colorProb x z = ∑ e ∈ s.table, if e.color = z then 1 else 0 := by
    rw [Table.inputs, sum_image fun e he e' he' same => hs.table e he e' he' (.forward _) same rfl]
    refine sum_congr rfl fun e he => ?_
    rw [fits.colorProb_eq fun new => (mem_filter.1 new).2.1 (mem_image_of_mem _ he), ← congrArg Entry.color (fits.1 e he)]
  rw [D, Table.histogram, ← inside, ← sum_add_sum_compl s.table.inputs]
  field_simp [Γ.L_pos.ne', Γ.d_pos.ne']
  ring

namespace Early
variable (hs : s.Early P)
include hs

/-- Step 1: the real weights almost satisfy the simulator's second equation (11.3). -/
theorem abs_β_mul_demand_le (free : s.CollisionFree P.μ) {v : Γ.V} (hv : v ∉ s.table.used) :
    |1 - s.β v * (s.table.demand s.β s.g v + s.ρ v)| ≤ 1.04 * P.δ := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ x ∈ s.table.inputsᶜ, ∑ z, ∑ u ∈ Γ.edge v z,
    s.colorProb x z * (s.β u * s.β (Γ.mate u z) * s.g z) / (2 * Γ.L) := ⟨_, rfl⟩
  have nonneg (u : Γ.V) : 0 ≤ s.β u := by
    by_cases hu : u ∈ s.table.used
    · exact (hs.β_used hu).ge
    · linarith [(abs_le.1 (hs.β_near hu)).1, P.σ_le]
  have near : |1 - S| ≤ P.δ * S := by
    rw [← hs.sum_entryProb_at hv, hS]
    simp only [← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)))
    obtain ⟨ζ, small, product⟩ := hs.entryProb_near free (mem_compl.1 hx) u z
    have pos : 0 ≤ s.colorProb x z * (s.β u * s.β (Γ.mate u z) * s.g z) / (2 * Γ.L) :=
      div_nonneg (mul_nonneg (Law.pr_nonneg _ _) (mul_nonneg (mul_nonneg (nonneg _) (nonneg _))
        (by linarith [(abs_le.1 (hs.g_near z)).1]))) (by linarith [Γ.L_pos])
    rw [product, add_mul, one_mul, add_sub_cancel_left, abs_mul, abs_of_nonneg pos]
    exact mul_le_mul_of_nonneg_right small pos
  have value : S = s.β v * 𝔼 z, (1 + s.D z - s.table.histogram z) * s.g z * s.β (Γ.mate v z) := by
    rw [hS, sum_comm, Γ.sum_Z, mul_expect, mul_expect]
    refine expect_congr rfl fun z _ => ?_
    rw [sum_comm, Graph.edge, sum_pair (Γ.mate_ne v z).symm]
    simp only [← sum_div, ← sum_mul, hs.sum_colorProb_compl, Γ.mate_mate]
    field_simp [Γ.L_pos.ne', Γ.d_pos.ne']
    ring
  have parts : 𝔼 z, (1 + s.D z - s.table.histogram z) * s.g z * s.β (Γ.mate v z) =
      Γ.A (fun z => s.g z - 1 - s.table.histogram z * s.g z) s.β v + s.ρ v + 𝔼 z, s.β (Γ.mate v z) := by
    simp only [ρ, Graph.A, ← expect_add_distrib]
    exact expect_congr rfl fun z _ => by ring
  have mean := abs_le.1 ((abs_mul _ _).trans_le (mul_le_mul (hs.abs_β_le v) (hs.expect_β_mate v) (abs_nonneg _) (by norm_num)))
  have tiny : 32 * (1 / Γ.L) ≤ P.δ := (mul_one_div _ _).trans_le P.δ_ge
  have S_le : S ≤ 1.001 := by
    linarith [(abs_le.1 near).1,
      mul_le_mul_of_nonneg_right P.δ_le (nonneg_of_mul_nonneg_right ((abs_nonneg _).trans near) P.δ_pos)]
  have near := abs_le.1 (near.trans (mul_le_mul_of_nonneg_left S_le P.δ_pos.le))
  rw [value, parts] at near
  rw [Table.demand_eq, abs_le]
  constructor <;> linarith [P.δ_pos]

theorem sq_one_sub_β_le (v : Γ.V) : (1 - s.β v) ^ 2 ≤ (if v ∈ s.table.used then 1 else 0) + 0.01 * P.σ := by
  split_ifs with hv
  · rw [hs.β_used hv]; linarith [P.σ_pos]
  · linarith [sq_le_sq.2 ((hs.β_near hv).trans (le_abs_self _)), mul_le_mul_of_nonneg_left P.σ_le P.σ_pos.le, P.σ_pos]

/-- The average of `b² = (1 - β)²` over each orbit is at most `1.01 σ`. -/
theorem ex_symmetry_sq_le (v : Γ.V) : (Γ.symmetry.ex fun γ => (1 - s.β (γ v)) ^ 2) ≤ 1.01 * P.σ := by
  have used : (Γ.symmetry.pr fun γ => γ v ∈ s.table.used) ≤ s.table.θ := by
    simp only [Table.mem_used, Graph.mem_edge]
    exact (Law.pr_exists_mem_le_card_mul _ _ fun (e : Entry Γ) _ => (Γ.symmetry_edge v e.vertex e.color).le).trans_eq
      (mul_one_div _ _)
  refine (Law.ex_mono _ fun γ => hs.sq_one_sub_β_le _).trans ?_
  rw [Law.ex_add, Law.ex_const, ← Law.pr_eq]
  linarith [hs.θ_le]

/-- Step 2: the size of `ρ`. In place of a geometric series we use the equation `(1 - 2 θ) g = 1 - g · (b * b)` twice. -/
theorem rms_ρ_le : ‖s.ρ‖₂ ≤ 1.12 * √P.σ * s.Λ := by
  have sparse : 63 / 64 ≤ 1 - 2 * s.table.θ := by linarith [hs.θ_le, P.σ_le]
  have square := Real.sq_sqrt P.σ_pos.le
  have hΛ : 0 ≤ √P.σ * s.Λ := mul_nonneg (Real.sqrt_nonneg _) (Matrix.opNorm_nonneg _)
  have equation (z : Γ.Z) :
      (1 - 2 * s.table.θ) * (s.D z * s.g z) = s.D z - s.D z * s.g z * Γ.conv (1 - s.β ·) (1 - s.β ·) z := by
    linear_combination s.D z * hs.g_eq z
  have second := Γ.opNorm_mul_conv_le (fun z => s.D z * s.g z) (1 - s.β ·) hs.ex_symmetry_sq_le
  have whole : (Γ.matrix fun z => s.D z * s.g z).opNorm ≤ 1.025 * s.Λ := by
    have both : _ ≤ s.Λ + _ := (Γ.opNorm_sub_le s.D _).trans (add_le_add le_rfl second)
    simp only [← equation] at both
    rw [Γ.opNorm_const_mul _ (by linarith)] at both
    have nonneg := (Γ.matrix fun z => s.D z * s.g z).opNorm_nonneg
    linarith [mul_le_mul_of_nonneg_right sparse nonneg, mul_le_mul_of_nonneg_right P.σ_le nonneg]
  -- Since `D` has average zero, we may subtract 1 from `β` in the main term.
  have split (v : Γ.V) : (1 - 2 * s.table.θ) * s.ρ v =
      Γ.A s.D (s.β · - 1) v + Γ.A (fun z => s.D z * s.g z * Γ.conv (1 - s.β ·) (1 - s.β ·) z) (-s.β ·) v + 𝔼 z, s.D z := by
    simp only [ρ, Graph.A, mul_expect, ← expect_add_distrib]
    exact expect_congr rfl fun z _ => by linear_combination s.β (Γ.mate v z) * equation z
  have deficit : ‖(s.β · - 1)‖₂ ≤ 1.005 * √P.σ := by
    refine rms_le (by positivity) ((Law.ex_mono _ fun v => (hs.sq_one_sub_β_le v).trans' (by linarith)).trans ?_)
    rw [Law.ex_add, Law.ex_const, ← Law.pr_eq, hs.table.pr_used]
    linarith [hs.θ_le, P.σ_pos]
  have size : ‖(-s.β ·)‖₂ ≤ 1.008 :=
    (rms_mono fun v _ => ((abs_neg _).trans_le (hs.abs_β_le v)).trans (le_abs_self _)).trans (by norm_num [abs_le])
  have total := (rms_add_le _ _ _).trans (add_le_add (Γ.rms_A_le s.D _ (c := s.Λ) le_rfl deficit)
    (Γ.rms_A_le _ _ (second.trans (mul_le_mul_of_nonneg_left whole (by linarith [P.σ_pos]))) size))
  simp only [s.expect_D, add_zero] at split
  simp only [← split, rms_const_mul] at total
  have root : √P.σ ≤ 0.089 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [P.σ_le]⟩
  have lower := mul_le_mul_of_nonneg_right root hΛ
  rw [← mul_assoc, ← sq, square] at lower
  linarith [mul_le_mul_of_nonneg_right (sparse.trans (le_abs_self _)) (rms_nonneg (unif _) s.ρ)]

/-- Step 3: comparison with `α`, one vertex at a time. -/
theorem abs_α_sub_β_le (free : s.CollisionFree P.μ) (v : Γ.V) : |s.table.α v - s.β v| ≤
    1.05 * |s.ρ v| + 1.05 * |s.table.demand s.table.α s.table.h v - s.table.demand s.β s.g v| + 1.09 * P.δ := by
  have hδ := P.δ_pos
  by_cases hv : v ∈ s.table.used
  · rw [hs.weights.α_used v hv, hs.β_used hv, sub_zero, abs_zero]
    positivity
  rw [show s.table.α v - s.β v = s.table.α v * (1 - s.β v * (s.table.demand s.β s.g v + s.ρ v) +
      s.β v * (s.ρ v - (s.table.demand s.table.α s.table.h v - s.table.demand s.β s.g v))) by
    linear_combination s.β v * hs.weights.α_eq v hv, abs_mul]
  generalize s.table.demand s.table.α s.table.h v - s.table.demand s.β s.g v = gap
  refine (mul_le_mul (hs.abs_α_le v) ((abs_add_le _ _).trans (add_le_add (hs.abs_β_mul_demand_le free hv)
    ((abs_mul _ _).trans_le (mul_le_mul (hs.abs_β_le v) (abs_sub _ _) (abs_nonneg _) (by norm_num)))))
    (abs_nonneg _) (by norm_num)).trans ?_
  linarith [abs_nonneg gap, abs_nonneg (s.ρ v)]

/-- **Proposition 11.3.** -/
theorem ε_le (free : s.CollisionFree P.μ) : s.ε ≤ 1.4 * √P.σ * s.Λ + 1.3 * P.δ := by
  have compare : s.ε ≤ _ := rms_le_add (g := s.ρ) (by norm_num) (by norm_num) (by linarith [P.δ_pos])
    fun v _ => hs.abs_α_sub_β_le free v
  have hΛ : 0 ≤ √P.σ * s.Λ := mul_nonneg (Real.sqrt_nonneg _) (Matrix.opNorm_nonneg _)
  linarith [hs.rms_ρ_le, hs.rms_demand_sub_le, mul_le_mul_of_nonneg_right P.σ_le (show 0 ≤ s.ε from rms_nonneg _ _), P.δ_pos]

end Early
end SumOfPermutations.View
