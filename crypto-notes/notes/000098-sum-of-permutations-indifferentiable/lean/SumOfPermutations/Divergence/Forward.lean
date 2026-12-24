import SumOfPermutations.Divergence.Posterior
import SumOfPermutations.Divergence.Rates

/-!
# Construction queries and forward queries (Proposition 12.4)

A construction query shows a color, whose distributions in the two worlds are within `κ` of each other. A forward query
shows a color and then an edge, which both worlds choose by a product of weights. The weights are within `ε` of each
other.
-/

noncomputable section
namespace SumOfPermutations
open Finset
open Real (exp log)
variable {Γ : Graph} {P : Params Γ} {x : Γ.X}

/-! ## The color -/

namespace Timed.Early
variable {s : Timed Γ} (hs : s.Early P)
include hs

theorem belief_cases (x : Γ.X) :
    s.beliefAt x = s.unseen ∧ s.view.colorProb x = s.view.w ∨ (s.beliefAt x).mass = s.view.colorProb x := by
  by_cases fresh : x ∈ s.view.fresh
  · exact .inl ⟨ite_eq_left fresh, funext (hs.view.colorProb_fresh fresh)⟩
  · exact .inr (by rw [beliefAt, ite_eq_right fresh]; rfl)

theorem chi_belief_le (x : Γ.X) :
    ∑ z, ((s.beliefAt x).mass z - s.view.colorProb x z) ^ 2 / s.view.colorProb x z ≤ s.κ ^ 2 := by
  obtain ⟨ideal, real⟩ | same := hs.belief_cases x
  · rw [ideal, real, κ, Real.sq_sqrt (sum_nonneg fun z _ => div_nonneg (sq_nonneg _) (hs.view.zero_lt_w z).le)]
  · simpa [same] using sq_nonneg s.κ

variable (good : s.Good P)
include good

theorem belief_bounds (x : Γ.X) (z : Γ.Z) :
    0.97 * s.view.colorProb x z ≤ (s.beliefAt x).mass z ∧ (s.beliefAt x).mass z ≤ 1.03 * s.view.colorProb x z := by
  obtain ⟨ideal, real⟩ | same := hs.belief_cases x
  · have near := abs_le.1 (hs.ratio_near good z)
    rw [ideal, real, ← le_div_iff₀ (hs.view.zero_lt_w z), ← div_le_iff₀ (hs.view.zero_lt_w z)]
    constructor <;> linarith [near.1, near.2]
  · have : 0 ≤ s.view.colorProb x z := Law.pr_nonneg _ _
    rw [same]
    constructor <;> linarith

theorem belief_pos {π : Matching Γ} (fits : s.view.Fits π) (x : Γ.X) :
    0 < s.view.colorProb x (π.color x) ∧ 0 < (s.beliefAt x).mass (π.color x) := by
  have pos : 0 < s.view.colorProb x (π.color x) := Law.pr_pos_iff.2 ⟨π, hs.view.mem_support.2 fits, rfl⟩
  exact ⟨pos, by linarith [(hs.belief_bounds good x (π.color x)).1]⟩

/-- The divergence of the color of an input. -/
theorem color_divergence (x : Γ.X) :
    (s.view.posterior.ex fun π => log (s.view.colorProb x (π.color x) / (s.beliefAt x).mass (π.color x))) ≤ 0.6 * s.κ ^ 2 := by
  have bound := divergence_le_chi (S := univ) (p := s.view.colorProb x) (r := (s.beliefAt x).mass) fun z _ => by
    obtain ⟨lower, upper⟩ := hs.belief_bounds good x z
    rcases le_or_gt (s.view.colorProb x z) 0 with zero | pos
    · exact .inl ⟨by linarith, by linarith⟩
    · exact .inr ⟨pos, by linarith⟩
  have total : ∑ z, s.view.colorProb x z = 1 := (s.view.posterior.map (·.color x)).sum_mass
  rw [total, Law.sum_mass] at bound
  calc _ = ∑ z, s.view.colorProb x z * log (s.view.colorProb x z / (s.beliefAt x).mass z) :=
        (s.view.posterior.map (·.color x)).ex_eq_sum_mass fun z => log (s.view.colorProb x z / (s.beliefAt x).mass z)
    _ ≤ _ := by linarith [hs.chi_belief_le x]

/-- Proposition 12.4 for a construction query. -/
theorem construction_divergence (x : Γ.X) : s.DivergesAtMost (.inl x) (0.6 * s.κ ^ 2) := by
  refine (DivergesAtMost.of_density (c := .inl x) hs.view.toValid (·.color x) (fun z => .inl (Γ.value z)) (fun _ => rfl)
    (fun F z _ => if F x = z then 1 else 0) (fun z _ => log (s.view.colorProb x z / (s.beliefAt x).mass z))
    (fun _ _ _ => by positivity) (fun F u _ => by simp [Table.idealMean]) fun π fits τ u => ?_).mono
    (by simpa only [Law.ex_const] using hs.color_divergence good x)
  obtain ⟨real, ideal⟩ := hs.belief_pos good fits x
  rw [Real.exp_neg, Real.exp_log (div_pos real ideal), inv_div, ← View.colorProb, mul_div_cancel₀ _ real.ne']
  exact belief_after_of_no_race (c := .inl x) fits τ (fun _ => rfl) u

end Timed.Early

/-! ## The edge -/

namespace View
variable {s : View Γ}

theorem sum_candidates_forward (hx : x ∉ s.table.inputs) (f : Entry Γ → ℝ) :
    ∑ e ∈ s.candidates (.forward x), f e = ∑ z, ∑ v, f ⟨x, v, z⟩ := by
  rw [candidates, sum_filter, Entry.sum_eq, sum_eq_single x (fun _ _ other => by simp [other]) (by simp), sum_comm]
  simp [hx]

/-- The function `r` of the proof: the real probability of the color, times the simulator's weight of the edge, scaled
by `g`. -/
def forwardModel (s : View Γ) (e : Entry Γ) : ℝ :=
  s.colorProb e.input e.color / (2 * Γ.L) * (s.table.α e.vertex * s.table.α (Γ.mate e.vertex e.color) * s.g e.color)

theorem sum_forwardModel (s : View Γ) (x : Γ.X) (z : Γ.Z) :
    ∑ v, s.forwardModel ⟨x, v, z⟩ = s.colorProb x z * (Γ.conv s.table.α s.table.α z * s.g z) := by
  have := Γ.L_pos
  simp only [forwardModel, Γ.sum_V, ← mul_expect, ← expect_mul, Graph.conv]
  field_simp

namespace Early
variable (hs : s.Early P)
include hs

/-- The exact simulator chooses an edge of the color `F x` in proportion to the weights of its ends. -/
theorem chance_forward (hx : x ∉ s.table.inputs) (F : Γ.X → Γ.Z) (e : Entry Γ) :
    s.table.chance F (.forward x) e = (if e.input = x ∧ F x = e.color then 1 else 0) *
      (s.table.α e.vertex * s.table.α (Γ.mate e.vertex e.color) / (2 * Γ.L * Γ.conv s.table.α s.table.α e.color)) := by
  have total : ∑ e, s.table.score F (.forward x) e = 2 * Γ.L * Γ.conv s.table.α s.table.α (F x) * s.table.h (F x) := by
    rw [Entry.sum_eq, sum_eq_single x (fun _ _ other => by simp [Table.score, other]) (by simp), Graph.conv, ← Γ.sum_V, sum_mul]
    simp [Table.score, hx]
  have new : ¬∃ old ∈ s.table, old.Answers (.forward x) := mt Table.mem_inputs.2 hx
  rw [Table.chance, ite_eq_right new, total, Table.score]
  by_cases agrees : e.input = x ∧ F x = e.color
  · obtain ⟨rfl, color⟩ := agrees
    rw [ite_eq_left ⟨rfl, hx, color⟩, ite_eq_left ⟨rfl, color⟩, color, one_mul,
      mul_div_mul_right _ _ (by linarith [(hs.color_bounds e.color).1])]
  · rw [ite_eq_right agrees, ite_eq_right, zero_div, zero_mul]
    rintro ⟨rfl, -, color⟩
    exact agrees ⟨rfl, color⟩

/-- For each color, the products of the weights are close on average over the edges. -/
theorem rms_edge_error_le (z : Γ.Z) :
    ‖fun v => |s.table.α v * s.table.α (Γ.mate v z) * s.g z - s.β v * s.β (Γ.mate v z) * s.g z| + 1.05 * P.δ‖₂ ≤
      2.14 * s.ε + 1.05 * P.δ := by
  have δ := P.δ_pos
  have mates : ‖fun v => s.table.α (Γ.mate v z) - s.β (Γ.mate v z)‖₂ = s.ε := by
    rw [ε, rms_unif, rms_unif, Γ.expect_mate z fun v => (s.table.α v - s.β v) ^ 2]
  refine (rms_le_add (a := 1.07) (b := 1.07) (c := 1.05 * P.δ) (g := fun v => s.table.α v - s.β v)
    (g' := fun v => s.table.α (Γ.mate v z) - s.β (Γ.mate v z)) (by norm_num) (by norm_num) (by positivity) fun v _ => ?_).trans
    (by rw [mates, ← ε]; linarith)
  obtain ⟨-, -, g₀, g₁⟩ := hs.color_bounds z
  have factor {a : ℝ} (b : ℝ) (a₀ : 0 ≤ a) (a₁ : a ≤ 1.04) : |a * s.g z * b| ≤ 1.07 * |b| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg a₀ (by linarith))]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul a₁ g₁ (by linarith) (by norm_num)).trans (by norm_num)) (abs_nonneg _)
  obtain ⟨-, -, β₀, β₁⟩ := hs.vertex_bounds v
  obtain ⟨α₀, α₁, -⟩ := hs.vertex_bounds (Γ.mate v z)
  rw [abs_of_nonneg (by positivity), add_le_add_iff_right]
  exact le_trans (le_of_eq (congrArg _ (by ring)))
    ((abs_add_le _ _).trans (add_le_add (factor _ α₀ α₁) (factor _ β₀ (by linarith))))

variable (free : s.CollisionFree P.μ) (hx : x ∉ s.table.inputs)
include free hx

theorem comparable_forwardModel (v : Γ.V) (z : Γ.Z) :
    Comparable (s.entryProb ⟨x, v, z⟩) (s.forwardModel ⟨x, v, z⟩) := by
  by_cases used : v ∈ s.table.used ∨ Γ.mate v z ∈ s.table.used
  · refine .inl ⟨hs.entryProb_of_used free hx used, ?_⟩
    rcases used with used | used <;> simp [forwardModel, hs.weights.α_used _ used]
  obtain ⟨hv, hv'⟩ := not_or.1 used
  refine hs.comparable_entryProb free hx hv hv' (le_trans (b := 0.96 * 0.96 * 0.975) (by norm_num) ?_)
  have α := (hs.unused_ge hv).1
  have α' := (hs.unused_ge hv').1
  have g := (hs.color_bounds z).2.2.1
  dsimp only
  gcongr

theorem chi_forwardModel_le :
    ∑ e ∈ s.candidates (.forward x), (s.forwardModel e - s.entryProb e) ^ 2 / s.entryProb e ≤ (2.2 * s.ε + 1.1 * P.δ) ^ 2 := by
  have L := Γ.L_pos
  have total : ∑ z, s.colorProb x z = 1 := (s.posterior.map (·.color x)).sum_mass
  calc _ ≤ ∑ z, s.colorProb x z * ((2.14 * s.ε + 1.05 * P.δ) ^ 2 / 0.95) := by
        rw [sum_candidates_forward hx]
        refine sum_le_sum fun z _ => (sum_le_sum fun v _ => hs.chi_entryProb_le free hx v z
          (hs.abs_sub_entryProb_le free hx v z _)).trans ?_
        have error := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rms_nonneg _ _) (hs.rms_edge_error_le z) 2)
          (show 0 ≤ s.colorProb x z from Law.pr_nonneg _ _)
        rw [← sum_div, ← mul_sum, Γ.sum_V, ← rms_unif_sq, ← mul_assoc, div_mul_cancel₀ _ (by positivity), ← mul_div_assoc]
        exact div_le_div_of_nonneg_right error (by norm_num)
    _ ≤ _ := by
        rw [← sum_mul, total, one_mul, div_le_iff₀ (by norm_num)]
        linarith [sq_nonneg s.ε, sq_nonneg P.δ, mul_nonneg (show 0 ≤ s.ε from rms_nonneg _ _) P.δ_pos.le]

theorem forwardModel_pos {π : Matching Γ} (fits : s.Fits π) :
    0 < s.forwardModel (π.entry x) ∧ 0 < Γ.conv s.table.α s.table.α (π.color x) * s.g (π.color x) := by
  have pos := (hs.comparable_forwardModel free hx (π.vertex x) (π.color x)).pos
    (Law.pr_pos_iff.2 ⟨π, hs.mem_support.2 fits, rfl⟩)
  refine ⟨pos, pos_of_mul_pos_right (a := s.colorProb x (π.color x)) ?_ (Law.pr_nonneg _ _)⟩
  rw [← sum_forwardModel]
  exact pos.trans_le (single_le_sum (f := fun v => s.forwardModel ⟨x, v, π.color x⟩)
    (fun v _ => (hs.comparable_forwardModel free hx v _).nonneg) (mem_univ _))

/-- The divergence of the edge, given its color. The second logarithm normalizes `r`. -/
theorem edge_divergence :
    (s.posterior.ex fun π => log (s.entryProb (π.entry x) / s.forwardModel (π.entry x)) +
      log (Γ.conv s.table.α s.table.α (π.color x) * s.g (π.color x))) ≤ 0.6 * (2.2 * s.ε + 1.1 * P.δ) ^ 2 := by
  have new : ¬∃ old ∈ s.table, old.Answers (.forward x) := mt Table.mem_inputs.2 hx
  have bound := divergence_le_chi (S := s.candidates (.forward x)) (p := s.entryProb) (r := s.forwardModel) fun e he =>
    hs.comparable_forwardModel free (mem_candidates.1 he).2 e.vertex e.color
  have total : ∑ e ∈ s.candidates (.forward x), s.forwardModel e =
      s.posterior.ex fun π => Γ.conv s.table.α s.table.α (π.color x) * s.g (π.color x) := by
    simp only [sum_candidates_forward hx, sum_forwardModel]
    exact ((s.posterior.map (·.color x)).ex_eq_sum_mass fun z => Γ.conv s.table.α s.table.α z * s.g z).symm
  have normalizer := s.posterior.ex_mono_support fun π hπ =>
    Real.log_le_sub_one_of_pos (hs.forwardModel_pos free hx (hs.mem_support.1 hπ)).2
  rw [Law.ex_sub, Law.ex_const] at normalizer
  rw [hs.sum_candidates new, ← hs.ex_answer new, total] at bound
  simp only [Matching.answer_forward_eq] at bound
  rw [Law.ex_add]
  linarith [hs.chi_forwardModel_le free hx]

end Early
end View

/-- Proposition 12.4 for a forward query: first the color, and then the edge. -/
theorem Timed.Early.forward_divergence {s : Timed Γ} (hs : s.Early P) (good : s.Good P) (hx : x ∉ s.view.table.inputs) :
    s.DivergesAtMost (.inr (.forward x)) (0.6 * s.κ ^ 2 + 0.6 * (2.2 * s.view.ε + 1.1 * P.δ) ^ 2) := by
  have L := Γ.L_pos
  refine (DivergesAtMost.of_density (c := .inr (.forward x)) hs.view.toValid (·.entry x) .inr
    (fun π => congrArg Sum.inr (π.answer_forward_eq x)) (fun F e _ => s.view.table.chance F (.forward x) e)
    (fun e _ => log (s.view.colorProb x e.color / (s.beliefAt x).mass e.color) +
      (log (s.view.entryProb e / s.view.forwardModel e) + log (Γ.conv s.view.table.α s.view.table.α e.color * s.view.g e.color)))
    (fun F e _ => ?nonneg) (fun F u _ => by simp [Table.idealMean]) fun π fits τ u => ?bayes).mono ?mean
  case nonneg =>
    have ends (v : Γ.V) := mul_nonneg (hs.view.vertex_bounds v).1 (hs.view.vertex_bounds (Γ.mate v e.color)).1
    rw [hs.view.chance_forward hx]
    exact mul_nonneg (by positivity) (div_nonneg (ends _) (mul_nonneg (by positivity) (expect_nonneg fun v _ => ends v)))
  case mean =>
    simp only [Law.ex_const]
    rw [Law.ex_add]
    exact add_le_add (hs.color_divergence good x) (hs.view.edge_divergence good.1 hx)
  case bayes =>
    obtain ⟨real, ideal⟩ := hs.belief_pos good fits x
    obtain ⟨model, total⟩ := hs.view.forwardModel_pos good.1 hx fits
    have entry : 0 < s.view.entryProb (π.entry x) := Law.pr_pos_iff.2 ⟨π, hs.view.mem_support.2 fits, rfl⟩
    obtain ⟨conv, g⟩ := mul_ne_zero_iff.1 total.ne'
    simp only [hs.view.chance_forward hx, true_and, mul_assoc (ite _ _ _ : ℝ)]
    have posterior := Timed.belief_after_of_no_race (c := .inr (.forward x)) fits τ fun _ => rfl
    simp only [Matching.subject, Matching.answer_forward_eq] at posterior
    rw [posterior, Law.ex_const_mul, Real.exp_neg, Real.exp_add, Real.exp_add, Real.exp_log (div_pos real ideal),
      Real.exp_log (div_pos entry model), Real.exp_log total]
    change _ = s.view.entryProb (π.entry x) * _ * _
    simp only [mul_inv, inv_div, View.forwardModel]
    field_simp

end SumOfPermutations
