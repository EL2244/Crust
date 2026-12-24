import SumOfPermutations.Divergence.Timed
import SumOfPermutations.Divergence.Inequalities

/-!
# An input wins the race about as often as it is the real answer (Lemma 12.3)

In the real world, an input of color `z` answers the inverse query `y` with probability almost `β(y) β(y^z) g(z) / L`. Its
rate in the race is the same product with `α(y^z) h(z)` in place of the last two factors. The difference is small for most
`z`.
-/

noncomputable section
namespace SumOfPermutations.View
open Finset
variable {Γ : Graph} {s : View Γ} {P : Params Γ}

/-- The real-world probability that the inverse query `y` is answered by `x` and that `x` has the color `z`. In the
paper's notation it is `w_x(z) λ_x(z)`. -/
def winProb (s : View Γ) (y : Γ.V) (x : Γ.X) (z : Γ.Z) : ℝ :=
  s.posterior.pr fun π => (π.answer (.inverse y)).input = x ∧ π.color x = z

/-- `L` times the error in the rate that comes from using the simulator's weights. -/
def Δ (s : View Γ) (y : Γ.V) (z : Γ.Z) : ℝ := s.β y * (s.table.α (Γ.mate y z) * s.table.h z - s.β (Γ.mate y z) * s.g z)

/-- The answer can have either orientation. -/
theorem winProb_eq (s : View Γ) (y : Γ.V) (x : Γ.X) (z : Γ.Z) :
    s.winProb y x z = s.entryProb ⟨x, y, z⟩ + s.entryProb ⟨x, Γ.mate y z, z⟩ := by
  refine (Law.pr_congr _ fun π => ?_).trans (Law.pr_or_of_disjoint _ fun π h h' =>
    Γ.mate_ne y z (congrArg Entry.vertex (h'.symm.trans h)))
  constructor
  · rintro ⟨rfl, rfl⟩
    obtain ⟨answers, entry⟩ := Matching.answer_eq_iff.1 (rfl : π.answer (.inverse y) = _)
    rw [← entry] at answers
    generalize (π.answer (.inverse y)).input = x at answers ⊢
    obtain rfl | rfl := Graph.mem_edge.1 answers <;> simp
  · rintro (h | h) <;>
      exact ⟨congrArg Entry.input (Matching.answer_eq_iff.2 ⟨by simp, h⟩), congrArg Entry.color h⟩

namespace Early
variable (hs : s.Early P)
include hs

/-- The errors in the rates are of the size of `ε`, because the vertices `y^z` are distinct. -/
theorem sum_Δ_sq_le (y : Γ.V) : ∑ z, s.Δ y z ^ 2 ≤ Γ.L * (1.6 * s.ε) ^ 2 := by
  have pointwise (z : Γ.Z) : s.Δ y z ^ 2 ≤
      1.15 * (s.table.α (Γ.mate y z) - s.β (Γ.mate y z)) ^ 2 + 16 * (s.table.h z - s.g z) ^ 2 := by
    obtain ⟨-, -, β₀, β₁⟩ := hs.vertex_bounds y
    obtain ⟨-, -, β₀', β₁'⟩ := hs.vertex_bounds (Γ.mate y z)
    obtain ⟨h₀, h₁, -⟩ := hs.color_bounds z
    replace h₀ : 0 ≤ s.table.h z := by linarith
    rw [show s.Δ y z = s.β y * (s.table.h z * (s.table.α (Γ.mate y z) - s.β (Γ.mate y z)) +
      s.β (Γ.mate y z) * (s.table.h z - s.g z)) by rw [Δ]; ring]
    generalize s.table.α (Γ.mate y z) - s.β (Γ.mate y z) = a, s.table.h z - s.g z = b
    have bound : |s.β y * (s.table.h z * a + s.β (Γ.mate y z) * b)| ≤ 1.008 * (1.02 * |a| + 1.008 * |b|) := by
      rw [abs_mul, abs_of_nonneg β₀]
      refine mul_le_mul β₁ ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by norm_num)
      rw [abs_mul, abs_mul, abs_of_nonneg h₀, abs_of_nonneg β₀']
      gcongr
    rw [← sq_abs, ← sq_abs a, ← sq_abs b]
    linarith [pow_le_pow_left₀ (abs_nonneg _) bound 2, sq_nonneg (|a| - 14 * |b|), sq_nonneg |a|, sq_nonneg |b|]
  have vertices : ∑ z, (s.table.α (Γ.mate y z) - s.β (Γ.mate y z)) ^ 2 ≤ 2 * Γ.L * s.ε ^ 2 := by
    rw [ε, rms_unif_sq, ← Γ.sum_V, ← sum_image (f := fun v => (s.table.α v - s.β v) ^ 2) (Γ.mate_injective y).injOn]
    exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have colors : ∑ z, (s.table.h z - s.g z) ^ 2 ≤ 2 * Γ.L * (9 * (1 / 128) * s.ε) ^ 2 := by
    rw [Γ.sum_Z, ← rms_unif_sq]
    refine mul_le_mul (Γ.d_le_N.trans Γ.N_le) (pow_le_pow_left₀ (rms_nonneg _ _) (hs.rms_h_sub_g_le.trans ?_) 2) (sq_nonneg _)
      (by linarith [Γ.L_pos])
    exact mul_le_mul_of_nonneg_right (by linarith [P.σ_le]) (rms_nonneg _ _)
  refine (sum_le_sum fun z _ => pointwise z).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  linarith [mul_nonneg Γ.L_pos.le (sq_nonneg s.ε)]

/-- The product of the real weights of an edge is at most `1.05`. -/
theorem edgeWeight_bounds (v : Γ.V) (z : Γ.Z) :
    0 ≤ s.β v * s.β (Γ.mate v z) * s.g z ∧ s.β v * s.β (Γ.mate v z) * s.g z ≤ 1.05 := by
  obtain ⟨-, -, β₀, β₁⟩ := hs.vertex_bounds v
  obtain ⟨-, -, β₀', β₁'⟩ := hs.vertex_bounds (Γ.mate v z)
  obtain ⟨-, -, g₀, g₁⟩ := hs.color_bounds z
  exact ⟨mul_nonneg (mul_nonneg β₀ β₀') (by linarith),
    (mul_le_mul (mul_le_mul β₁ β₁' β₀' (by norm_num)) g₁ (by linarith) (by norm_num)).trans (by norm_num)⟩

variable (free : s.CollisionFree P.μ) {x : Γ.X} (hx : x ∉ s.table.inputs)
include free hx

/-- Lemma 10.4, when the product of the real weights is replaced by another number `r`. -/
theorem abs_sub_entryProb_le (v : Γ.V) (z : Γ.Z) (r : ℝ) :
    |s.colorProb x z / (2 * Γ.L) * r - s.entryProb ⟨x, v, z⟩| ≤
      s.colorProb x z / (2 * Γ.L) * (|r - s.β v * s.β (Γ.mate v z) * s.g z| + 1.05 * P.δ) := by
  obtain ⟨ζ, small, h⟩ := hs.entryProb_near free hx v z
  obtain ⟨B₀, B₁⟩ := hs.edgeWeight_bounds v z
  generalize s.β v * s.β (Γ.mate v z) * s.g z = B at *
  have nonneg : 0 ≤ s.colorProb x z / (2 * Γ.L) := div_nonneg (Law.pr_nonneg _ _) (by linarith [Γ.L_pos])
  rw [show _ - s.entryProb ⟨x, v, z⟩ = s.colorProb x z / (2 * Γ.L) * (r - B - B * ζ) by rw [h]; ring, abs_mul,
    abs_of_nonneg nonneg]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) nonneg
  rw [abs_mul, abs_of_nonneg B₀]
  gcongr

/-- An entry with a used vertex is impossible. -/
theorem entryProb_of_used {v : Γ.V} {z : Γ.Z} (used : v ∈ s.table.used ∨ Γ.mate v z ∈ s.table.used) :
    s.entryProb ⟨x, v, z⟩ = 0 := by
  obtain ⟨ζ, -, h⟩ := hs.entryProb_near free hx v z
  rcases used with used | used <;> simp [h, hs.β_used used]

/-- Every other entry has almost its fair share of the probability of its color. -/
theorem entryProb_bounds {v : Γ.V} {z : Γ.Z} (hv : v ∉ s.table.used) (hv' : Γ.mate v z ∉ s.table.used) :
    0.95 * (s.colorProb x z / (2 * Γ.L)) ≤ s.entryProb ⟨x, v, z⟩ ∧
      s.entryProb ⟨x, v, z⟩ ≤ 1.06 * (s.colorProb x z / (2 * Γ.L)) := by
  have B : 0.992 * 0.992 * 0.975 ≤ s.β v * s.β (Γ.mate v z) * s.g z := by
    have β := (hs.unused_ge hv).2
    have β' := (hs.unused_ge hv').2
    have g := (hs.color_bounds z).2.2.1
    gcongr
  have near := hs.abs_sub_entryProb_le free hx v z (s.β v * s.β (Γ.mate v z) * s.g z)
  rw [sub_self, abs_zero, abs_le] at near
  have nonneg : 0 ≤ s.colorProb x z / (2 * Γ.L) := div_nonneg (Law.pr_nonneg _ _) (by linarith [Γ.L_pos])
  generalize s.colorProb x z / (2 * Γ.L) = m at *
  constructor <;> linarith [near.1, near.2, mul_le_mul_of_nonneg_left B nonneg, mul_le_mul_of_nonneg_left P.δ_le nonneg,
    mul_le_mul_of_nonneg_left (hs.edgeWeight_bounds v z).2 nonneg]

theorem comparable_entryProb {v : Γ.V} {z : Γ.Z} (hv : v ∉ s.table.used) (hv' : Γ.mate v z ∉ s.table.used) {r : ℝ}
    (hr : 0.89 ≤ r) : Comparable (s.entryProb ⟨x, v, z⟩) (s.colorProb x z / (2 * Γ.L) * r) := by
  obtain ⟨lower, upper⟩ := hs.entryProb_bounds free hx hv hv'
  generalize s.colorProb x z / (2 * Γ.L) = m at *
  rcases le_or_gt m 0 with zero | pos
  · exact .inl ⟨by linarith, by rw [show m = 0 by linarith, zero_mul]⟩
  · exact .inr ⟨by linarith, by linarith [mul_le_mul_of_nonneg_left hr pos.le]⟩

/-- The term of one entry in `χ(r, p)²`. -/
theorem chi_entryProb_le (v : Γ.V) (z : Γ.Z) {r err : ℝ}
    (near : |r - s.entryProb ⟨x, v, z⟩| ≤ s.colorProb x z / (2 * Γ.L) * err) :
    (r - s.entryProb ⟨x, v, z⟩) ^ 2 / s.entryProb ⟨x, v, z⟩ ≤ s.colorProb x z / (2 * Γ.L) * err ^ 2 / 0.95 := by
  refine chi_term_le (div_nonneg (Law.pr_nonneg _ _) (by linarith [Γ.L_pos])) ?_ near
  by_cases used : v ∈ s.table.used ∨ Γ.mate v z ∈ s.table.used
  · exact .inl (hs.entryProb_of_used free hx used)
  · exact .inr (hs.entryProb_bounds free hx (not_or.1 used).1 (not_or.1 used).2).1

/-- Lemma 12.3 for one orientation of the answer. -/
theorem rate_near_entryProb {y v : Γ.V} {z : Γ.Z} (answers : y ∈ Γ.edge v z) :
    |s.colorProb x z * s.rate (.inr (.inverse y)) z / 2 - s.entryProb ⟨x, v, z⟩| ≤
      s.colorProb x z / (2 * Γ.L) * (|s.Δ y z| + 1.05 * P.δ) := by
  have ends : s.β v * s.β (Γ.mate v z) = s.β y * s.β (Γ.mate y z) := by
    obtain rfl | rfl := Graph.mem_edge.1 answers
    · rfl
    · rw [Γ.mate_mate, mul_comm]
  have near := hs.abs_sub_entryProb_le free hx v z (s.β y * s.table.α (Γ.mate y z) * s.table.h z)
  rwa [ends, show _ - s.β y * s.β (Γ.mate y z) * s.g z = s.Δ y z by rw [Δ]; ring,
    show _ * (s.β y * s.table.α (Γ.mate y z) * s.table.h z) = s.colorProb x z * s.rate (.inr (.inverse y)) z / 2 by
      rw [rate]; ring] at near

/-- **Lemma 12.3.** -/
theorem rates_near (y : Γ.V) (z : Γ.Z) :
    |s.colorProb x z * s.rate (.inr (.inverse y)) z - s.winProb y x z| ≤ s.colorProb x z * (|s.Δ y z| + 1.05 * P.δ) / Γ.L := by
  have first := hs.rate_near_entryProb free hx (y := y) (v := y) (z := z) (by simp)
  have second := hs.rate_near_entryProb free hx (y := y) (v := Γ.mate y z) (z := z) (by simp)
  refine le_trans (le_of_eq (congrArg _ ?_)) (((abs_add_le _ _).trans (add_le_add first second)).trans_eq (by ring))
  rw [winProb_eq]
  ring

/-- No input is a likely answer. -/
theorem winProb_le (y : Γ.V) (z : Γ.Z) : s.winProb y x z ≤ s.colorProb x z * (1.1 / Γ.L) := by
  have one (v : Γ.V) : s.entryProb ⟨x, v, z⟩ ≤ s.colorProb x z / (2 * Γ.L) * 1.1 := by
    have near := hs.abs_sub_entryProb_le free hx v z 0
    rw [mul_zero, zero_sub, zero_sub, abs_neg, abs_neg, abs_of_nonneg (hs.edgeWeight_bounds v z).1] at near
    exact (le_abs_self _).trans (near.trans (mul_le_mul_of_nonneg_left (by linarith [(hs.edgeWeight_bounds v z).2, P.δ_le])
      (div_nonneg (Law.pr_nonneg _ _) (by linarith [Γ.L_pos]))))
  exact (s.winProb_eq y x z).trans_le ((add_le_add (one _) (one _)).trans_eq (by ring))

end Early

end SumOfPermutations.View
