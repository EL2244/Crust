import SumOfPermutations.Closeness.Stability
import SumOfPermutations.Divergence.Clock

/-!
# Transcripts with times (Section 12.1)

An inverse query is a race between the inputs outside the table. If the distinguisher is told the winning time, then in
the ideal world the unseen values of `F` stay independent, with the distribution `w̃`. Other queries get a time too, and
the rate zero.
-/

noncomputable section
namespace SumOfPermutations
open Finset
variable {Γ : Graph}

/-- The rate `λ(z)` of an input of color `z` in the race (12.1). -/
def View.rate (s : View Γ) : Query Γ → Γ.Z → ℝ
  | .inr (.inverse y), z => s.β y * s.table.α (Γ.mate y z) * s.table.h z / Γ.L
  | _, _ => 0

/-- A view, with what the times add to it. -/
structure Timed (Γ : Graph) where
  view : View Γ
  /-- `∑ τᵢ λᵢ(z)`. An input of color `z` has lost all the races so far with probability `exp (-exposure z)`. -/
  exposure : Γ.Z → ℝ
  /-- `∑ τᵢ`. -/
  time : ℝ

namespace Timed
variable (s : Timed Γ) (P : Params Γ)

def empty : Timed Γ := ⟨.empty, fun _ => 0, 0⟩

def after (c : Query Γ) (π : Matching Γ) (τ : ℝ) : Timed Γ :=
  ⟨s.view.after π c, fun z => s.exposure z + τ * s.view.rate c z, s.time + τ⟩

/-- `w̃`: the distribution of the color of a fresh input in the ideal world. -/
def unseen : Law Γ.Z :=
  have pos : 0 < ∑ z, Real.exp (-s.exposure z) := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  .ofMass (fun z => Real.exp (-s.exposure z) / ∑ z, Real.exp (-s.exposure z))
    (fun _ => (div_pos (Real.exp_pos _) pos).le) (by rw [← sum_div, div_self pos.ne'])

/-- `w̃_x`: the distribution of the color of `x` in the ideal world. If `x` is not fresh, this is its known color. -/
def beliefAt (x : Γ.X) : Law Γ.Z := if x ∈ s.view.fresh then s.unseen else s.view.posterior.map (·.color x)

/-- The law of `F` in the ideal world, given the transcript with its times (Lemma 12.1). -/
def belief : Law (Γ.X → Γ.Z) := Law.pi s.beliefAt

/-- The distance between the distributions of an unseen color in the two worlds. -/
def κ : ℝ := √(∑ z, (s.unseen.mass z - s.view.w z) ^ 2 / s.view.w z)

/-- What holds before each of the first `q` queries. -/
structure Early : Prop where
  view : s.view.Early P
  exposure_nonneg : ∀ z, 0 ≤ s.exposure z
  exposure_le : ∀ z, s.exposure z ≤ 1.07 * s.time / Γ.L

/-- Definition 12.2. -/
def Good : Prop := s.view.CollisionFree P.μ ∧ s.time ≤ Γ.L / 64

end Timed

variable {P : Params Γ}

/-! ## The ranges of the weights (10.7) and of the rates -/

namespace View.Early
variable {s : View Γ} (hs : s.Early P)
include hs

theorem unused_ge {v : Γ.V} (hv : v ∉ s.table.used) : 0.96 ≤ s.table.α v ∧ 0.992 ≤ s.β v := by
  constructor <;> linarith [(abs_le.1 (hs.weights.α_near v hv)).1, (abs_le.1 (hs.β_near hv)).1, hs.θ_le, P.σ_le]

theorem vertex_bounds (v : Γ.V) : 0 ≤ s.table.α v ∧ s.table.α v ≤ 1.04 ∧ 0 ≤ s.β v ∧ s.β v ≤ 1.008 := by
  by_cases hv : v ∈ s.table.used
  · rw [hs.weights.α_used v hv, hs.β_used hv]
    norm_num
  have α := abs_le.1 (hs.weights.α_near v hv)
  have β := abs_le.1 (hs.β_near hv)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [α.1, α.2, β.1, β.2, hs.θ_le, P.σ_le]

theorem color_bounds (z : Γ.Z) : 0.98 ≤ s.table.h z ∧ s.table.h z ≤ 1.02 ∧ 0.975 ≤ s.g z ∧ s.g z ≤ 1.025 := by
  have h := abs_le.1 (hs.weights.h_near z)
  have g := abs_le.1 (hs.g_near z)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h.1, h.2, g.1, g.2, hs.θ_le, P.σ_le]

theorem density_bounds (z : Γ.Z) : 0.992 ≤ Γ.d * s.w z ∧ Γ.d * s.w z ≤ 1.008 := by
  have w := abs_le.1 (hs.w_near z)
  constructor <;> linarith [w.1, w.2, P.σ_le]

theorem zero_lt_w (z : Γ.Z) : 0 < s.w z := (mul_pos_iff_of_pos_left Γ.d_pos).1 (by linarith [(hs.density_bounds z).1])

theorem rate_nonneg (c : Query Γ) (z : Γ.Z) : 0 ≤ s.rate c z := by
  obtain _ | _ | y := c
  iterate 2 exact le_rfl
  exact div_nonneg (mul_nonneg (mul_nonneg (hs.vertex_bounds y).2.2.1 (hs.vertex_bounds _).1)
    (by linarith [(hs.color_bounds z).1])) Γ.L_pos.le

theorem rate_le (c : Query Γ) (z : Γ.Z) : s.rate c z ≤ 1.07 / Γ.L := by
  obtain _ | _ | y := c
  iterate 2 exact div_nonneg (by norm_num) Γ.L_pos.le
  obtain ⟨-, -, -, β⟩ := hs.vertex_bounds y
  obtain ⟨α₀, α, -⟩ := hs.vertex_bounds (Γ.mate y z)
  obtain ⟨h₀, h, -⟩ := hs.color_bounds z
  exact div_le_div_of_nonneg_right
    ((mul_le_mul (mul_le_mul β α α₀ (by norm_num)) h (by linarith) (by norm_num)).trans (by norm_num)) Γ.L_pos.le

theorem abs_rate_sub_ex_le (c : Query Γ) (ν : Law Γ.Z) (z : Γ.Z) : |s.rate c z - ν.ex (s.rate c)| ≤ 1.07 / Γ.L := by
  rw [abs_le]
  constructor <;>
    linarith [hs.rate_nonneg c z, hs.rate_le c z, ν.ex_nonneg _ (hs.rate_nonneg c), ν.ex_le_const (hs.rate_le c)]

end View.Early

/-! ## An unseen color is nearly uniform in both worlds -/

namespace Timed.Early
variable {s : Timed Γ} (hs : s.Early P) (good : s.Good P)
include hs good

theorem unseen_bounds (z : Γ.Z) : 0.98 ≤ Γ.d * s.unseen.mass z ∧ Γ.d * s.unseen.mass z ≤ 1.02 := by
  have lower (z : Γ.Z) : 0.983 ≤ Real.exp (-s.exposure z) := by
    have : 1.07 * s.time / Γ.L ≤ 0.017 := (div_le_iff₀ Γ.L_pos).2 (by linarith [good.2, Γ.L_pos])
    linarith [Real.add_one_le_exp (-s.exposure z), hs.exposure_le z]
  have upper (z : Γ.Z) : Real.exp (-s.exposure z) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (hs.exposure_nonneg z))
  have mean_ge := le_expect univ_nonempty fun z _ => lower z
  have mean_le := expect_le univ_nonempty fun z _ => upper z
  rw [unseen, Law.mass_ofMass, Γ.sum_Z, ← mul_div_assoc, mul_div_mul_left _ _ Γ.d_pos.ne', le_div_iff₀ (by linarith),
    div_le_iff₀ (by linarith)]
  constructor <;> linarith [lower z, upper z]

/-- (12.3) -/
theorem ratio_near (z : Γ.Z) : |s.unseen.mass z / s.view.w z - 1| ≤ 0.03 := by
  obtain ⟨ideal_ge, ideal_le⟩ := hs.unseen_bounds good z
  obtain ⟨real_ge, real_le⟩ := hs.view.density_bounds z
  have pos : 0 < Γ.d * s.view.w z := by linarith
  rw [← mul_div_mul_left _ _ Γ.d_pos.ne', div_sub_one pos.ne', abs_le, le_div_iff₀ pos, div_le_iff₀ pos]
  constructor <;> linarith

end Timed.Early

end SumOfPermutations
