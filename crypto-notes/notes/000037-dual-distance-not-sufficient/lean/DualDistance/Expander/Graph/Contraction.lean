import DualDistance.Expander.Graph.Auxiliary
import DualDistance.Expander.Graph.Sites

/-!
# The graph expands

Proposition 6.1(c). Every edge has a nonzero series in `x` and `y`. Its order in `y` depends only on the site of the
edge, and its order in `x` only on the hub. Counting the roots of a polynomial bounds the sum of the orders around a
vertex by a multiple of the order at the vertex. The Cauchy–Schwarz inequality, with these orders as weights, does the
rest.
-/

noncomputable section
namespace DualDistance
open Finset

/-- Schur's test, for functions that vanish outside a set `T` of hubs. -/
theorem SiteGraph.sum_sq_le_of_weights {Q α β : ℕ} (Γ : SiteGraph Q) {T : Finset Γ.Hub} {p : Γ.Site → ℕ} {q : Γ.Hub → ℕ}
    (atSite : ∀ g, ∑ v ∈ Γ.hubs g, q v < α * p g) (atHub : ∀ v ∈ T, ∑ g ∈ Γ.sites v, p g < β * q v)
    {φ : Γ.Hub → ℝ} (support : ∀ v ∉ T, φ v = 0) : ∑ g, (∑ v ∈ Γ.hubs g, φ v) ^ 2 ≤ α * β * ∑ v, φ v ^ 2 := by
  have cancel (v : Γ.Hub) : φ v ^ 2 = q v * (φ v ^ 2 / q v) := by
    by_cases hv : v ∈ T
    · have : q v ≠ 0 := fun zero => by simpa [zero] using atHub v hv
      field_simp
    · simp [support v hv]
  calc ∑ g, (∑ v ∈ Γ.hubs g, φ v) ^ 2
      ≤ ∑ g, (α * p g : ℝ) * ∑ v ∈ Γ.hubs g, φ v ^ 2 / q v := by
        refine sum_le_sum fun g _ => (sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => Nat.cast_nonneg _)
          (fun _ _ => by positivity) fun v _ => (cancel v).le).trans ?_
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (atSite g).le) (sum_nonneg fun _ _ => by positivity)
    _ = α * ∑ v, (∑ g ∈ Γ.sites v, p g : ℝ) * (φ v ^ 2 / q v) := by
        simp only [mul_sum, sum_mul, mul_assoc]
        exact sum_comm' (by simp [sites])
    _ ≤ α * ∑ v, β * φ v ^ 2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => ?_) (Nat.cast_nonneg α)
        by_cases hv : v ∈ T
        · conv_rhs => rw [cancel v, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (atHub v hv).le) (by positivity)
        · simp [support v hv]
    _ = α * β * ∑ v, φ v ^ 2 := by rw [← mul_sum, mul_assoc]

namespace Skew
open Rows Site
open Series (inX inY)

variable {K : Type} {r m : ℕ} [Field K] [Fintype K] [QuarticField K r]

namespace IsEdgeSeries
variable {Φ : Mat m K → Series K} (hΦ : IsEdgeSeries Φ)
include hΦ

theorem around_site (g : Site K m) (θ : K) : inX (Φ (edge g θ)) = translate θ (inX (Φ (edge g 0))) := by
  rw [← hΦ.mul_a, edge_mul_a, zero_add]

theorem around_hub (g : Site K m) (θ t : K) : inY (Φ (edge (g * move θ t) θ)) = translate t (inY (Φ (edge g θ))) := by
  rw [← hΦ.mul_b, edge_mul_b]

/-- Since the graph is connected, the series of all edges are zero if one of them is. -/
theorem eq_zero {g : Site K m} {θ : K} (zero : inX (Φ (edge g θ)) = 0) (g' : Site K m) (θ' : K) :
    inX (Φ (edge g' θ')) = 0 := by
  have turn {g : Site K m} {θ : K} (zero : inX (Φ (edge g θ)) = 0) (θ' : K) : inX (Φ (edge g θ')) = 0 := by
    rw [← add_sub_cancel θ θ', ← edge_mul_a, hΦ.mul_a, zero, map_zero]
  rw [← mul_inv_cancel_left g g']
  induction g⁻¹ * g' using Site.induction generalizing θ' with
  | one => rw [mul_one, turn zero]
  | step path θ t ih =>
    refine turn (θ := θ) ((Series.transposes _).eq_zero ?_) θ'
    rw [← mul_assoc, hΦ.around_hub, (Series.transposes _).symm.eq_zero (ih θ), map_zero]

end IsEdgeSeries

variable [NeZero m]

/-- The orders of the series of the edges are weights that pass Schur's test. -/
theorem exists_orders (hr : 16 ≤ r) {T : Finset (Hub K m)} (few : r ^ 4 * #T ≤ Fintype.card (Site K m)) :
    ∃ (p : Site K m → ℕ) (q : Hub K m → ℕ), (∀ g, ∑ v ∈ (graph K m).hubs g, q v < 2 * siteSlope r * p g) ∧
      ∀ v ∈ T, ∑ g ∈ (graph K m).sites v, p g < 2 * hubSlope r * q v := by
  choose site kind hub_eq using exists_hub_eq (K := K) (m := m)
  obtain ⟨Φ, hΦ, ⟨ω, nonzero⟩, atSite, atHub⟩ := exists_edgeSeries hr edge_injective (edge · 0)
    (fun v : T => edge (site v) (kind v)) (by simpa using few)
  have nonzero (g : Site K m) (θ : K) : inX (Φ (edge g θ)) ≠ 0 := fun zero => nonzero (hΦ.eq_zero zero _ _)
  let p (g : Site K m) := (inX (Φ (edge g 0))).order.toNat
  let q (v : Hub K m) := (inY (Φ (edge (site v) (kind v)))).order.toNat
  have p_eq (θ : K) (g : Site K m) : p g = (inX (Φ (edge g θ))).order.toNat := by rw [hΦ.around_site, order_translate]
  have q_eq (g : Site K m) (θ : K) : q (hub g θ) = (inY (Φ (edge g θ))).order.toNat := by
    obtain ⟨same, t, ht⟩ := hub_eq_hub.1 (hub_eq (hub g θ)).symm
    simp only [q, ← same, ← ht, hΦ.around_hub, order_translate]
  refine ⟨p, q, fun g => ?_, fun v hv => ?_⟩
  · rw [sum_image (hub_injective g).injOn]
    simp only [q_eq]
    exact sum_order_lt (nonzero g 0) (atSite g) fun θ => hΦ.around_site g θ ▸ Series.transposes _
  · conv_lhs => rw [← hub_eq v, sites_hub, sum_image (mul_move_injective _ _).injOn]
    simp only [p_eq (kind v)]
    exact sum_order_lt (mt (Series.transposes _).eq_zero (nonzero _ _)) (atHub ⟨v, hv⟩) fun t =>
      hΦ.around_hub _ _ t ▸ (Series.transposes _).symm

/-- **Proposition 6.1(c).** -/
theorem graph_contracts (hr : 16 ≤ r) : (graph K m).ContractsSmallSets (5 / r ^ 3) := fun T φ few support => by
  obtain ⟨p, q, atSite, atHub⟩ := exists_orders hr few
  have hr : (16 : ℝ) ≤ r := by exact_mod_cast hr
  have slopes : ((2 * siteSlope r : ℕ) * (2 * hubSlope r : ℕ) : ℝ) ≤ 5 / r ^ 3 * (r ^ 4 : ℕ) ^ 2 := by
    push_cast [siteSlope, hubSlope]
    calc _ = (r : ℝ) ^ 3 * (4 * (r + 1) ^ 2) := by ring
      _ ≤ r ^ 3 * (5 * r ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith only [hr]) (by positivity)
      _ = _ := by field_simp
  simp only [div_pow, ← sum_div]
  rw [div_le_iff₀ (by push_cast; positivity), mul_right_comm]
  exact ((graph K m).sum_sq_le_of_weights atSite atHub support).trans
    (mul_le_mul_of_nonneg_right slopes (sum_nonneg fun _ _ => sq_nonneg _))

end Skew
end DualDistance
