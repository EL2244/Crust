import RigidMatrices.Claims.Reduces
import RigidMatrices.Claims.Precision

/-!
# Membership claims

Shortening makes the level of a claim irrelevant. What counts is the amount by which the precision exceeds the level,
and each vanishing claim pays for as much of it as the degree of the place `Q`. That degree is large compared with the
excess in a short claim. So when the Frobenius map merges a batch of short claims into a few long ones, only a few
claims are left.
-/

noncomputable section

namespace RigidMatrices.Claims

open Finset PowerSeries

variable {K α : Type} [Field K] [Fintype K] {κ : Constants K} {F : Quantity κ α} {j μ ρ : ℕ}

namespace Computed

/-- **Shortening** brings the level down, and keeps the values and the excess `ρ` of the precision. -/
theorem shorten (h : Computed F) (high : κ.σ.level ≤ j) (room : j + ρ ≤ κ.length) : ∃ G, Computed G ∧
    ∀ r y, Represents r.jets j (j + ρ) (F r) y ↔ Represents r.jets κ.σ.level (κ.σ.level + ρ) (G r) y := by
  induction j, high using Nat.le_induction generalizing F with
  | base => exact ⟨F, h, fun _ _ => Iff.rfl⟩
  | succ j high ih =>
    obtain ⟨lift, computed, lifted⟩ := exists_lift (h 0)
    obtain ⟨G, hG, same⟩ :=
      ih ((h.sub (computed.scale none)).rearrange (drop 1) (fun _ => True) (· + 1) (by simp)) (by omega)
    refine ⟨G, hG, fun r y => Iff.trans (forall₂_congr fun u v => ?_) (same r y)⟩
    obtain ⟨leading, z, jets⟩ := lifted r
    rw [add_right_comm]
    exact (jets u v).shorten (congrFun₂ leading u v) high (by omega) (by omega)

/-- A claim of the least excess can be put in the standard form, whatever its level. -/
theorem standard (h : Computed F) (room : j + κ.σ.slack ≤ κ.length) : ∃ G, Computed G ∧
    ∀ r y, Represents r.jets j (j + κ.σ.slack) (F r) y ↔ r.HasValue (G r) y := by
  obtain high | low := Nat.le_total κ.σ.level j
  · exact h.shorten high room
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le low
  have sizes := κ.sizes
  refine ⟨_, h.pad e, fun r y => forall₂_congr fun u v => ?_⟩
  rw [he, add_right_comm]
  exact (IsJet.shift e (by omega) (by omega)).symm

/-- So such a claim costs one short claim. -/
theorem costs_short (h : Computed F) (room : j + κ.σ.slack ≤ κ.length) :
    Costs (fun r => ∃ y, Represents r.jets j (j + κ.σ.slack) (F r) y) 1 0 :=
  let ⟨_, hG, same⟩ := h.standard room
  hG.short.of_iff fun r => exists_congr (same r)

/-- If it adds that the values are zero, it costs one vanishing claim. -/
theorem costs_vanishing (h : Computed F) (room : j + κ.σ.slack ≤ κ.length) :
    Costs (fun r => Represents r.jets j (j + κ.σ.slack) (F r) 0) 0 1 :=
  let ⟨_, hG, same⟩ := h.standard room
  hG.vanishing.of_iff fun r => same r 0

/-- The excess is raised by `σ.full` at a time, and each step costs one vanishing claim. -/
theorem exists_steps (h : Computed F) (steps : ℕ) (low : μ = j + κ.σ.slack ∨ j + κ.σ.full + κ.σ.slack ≤ μ)
    (high : μ ≤ j + steps * κ.σ.full + κ.σ.slack) (room : μ ≤ κ.length) : ∃ P, Costs P 0 steps ∧
      ∀ r y, Represents r.jets j μ (F r) y ↔ Represents r.jets j (j + κ.σ.slack) (F r) y ∧ P r := by
  have sizes := κ.sizes
  have none (steps) : Costs (fun _ : Run κ α => True) 0 steps := .of_forall fun _ => trivial
  induction steps generalizing μ with
  | zero => exact ⟨_, none _, by simp [show μ = j + κ.σ.slack by omega]⟩
  | succ steps ih =>
    obtain rfl | low := low
    · exact ⟨_, none _, by simp⟩
    obtain ⟨i, rfl⟩ : ∃ i, μ = i + κ.σ.slack := ⟨μ - κ.σ.slack, by omega⟩
    rw [Nat.succ_mul] at high
    have whole : steps * κ.σ.full = 0 ∨ κ.σ.full ≤ steps * κ.σ.full :=
      steps.eq_zero_or_pos.imp (by simp [·]) (Nat.le_mul_of_pos_left _)
    obtain ⟨P, costs, same⟩ := ih (μ := min i (j + steps * κ.σ.full) + κ.σ.slack) (by omega) (by omega) (by omega)
    refine ⟨_, costs.and ((h.scale .none).costs_vanishing room), fun r y => ?_⟩
    rw [← and_assoc, ← same]
    simp only [Represents, ← forall_and]
    exact forall₂_congr fun u v => IsJet.precision_iff (by omega) (by omega) (by omega) room

/-- **A long claim costs one short claim and a few vanishing claims.** -/
theorem costs_long (h : Computed F) (steps : ℕ) (low : μ = j + κ.σ.slack ∨ j + κ.σ.full + κ.σ.slack ≤ μ)
    (high : μ ≤ j + steps * κ.σ.full + κ.σ.slack) (room : μ ≤ κ.length) :
    Costs (fun r => ∃ y, Represents r.jets j μ (F r) y) 1 steps := by
  obtain ⟨P, costs, same⟩ := h.exists_steps steps low high room
  exact (((h.costs_short (j := j) (by omega)).and costs).of_iff fun r => by simp only [same, exists_and_right]).mono
    le_rfl (Nat.zero_add steps).le

/-- That a matrix consists of functions of low level, to the full precision, costs a bounded number of claims. -/
theorem costs_function (h : Computed F) (low : j ≤ κ.σ.full) :
    Costs (fun r => ∃ y, Represents r.jets j κ.length (F r) y) 1 κ.length := by
  have sizes := κ.sizes
  have : κ.length ≤ κ.length * κ.σ.full := Nat.le_mul_of_pos_right _ (by omega)
  exact h.costs_long _ (by omega) (by omega) le_rfl

end Computed

/-- **A batch of short claims costs a number of claims that does not depend on the length of the batch.** -/
theorem costs_batch {F : Fin κ.σ.batch → Quantity κ α} (h : ∀ l, Computed (F l)) :
    Costs (fun r => ∀ l, ∃ y, r.HasValue (F l r) y) κ.σ.merged (κ.σ.merged * κ.σ.steps) := by
  have merged (i : Fin κ.σ.merged) : Computed fun r : Run κ α => .of fun u v =>
      ∑ l, ∑ k : Fin (κ.σ.level + κ.σ.slack), C (coeff k.val (F l r u v)) * ofJet (r.jets.mix i l k) := by
    have single (l) (k : ℕ) := (h l).rearrange (fun f => C (coeff k f)) (· = 0) (fun _ => k) fun _ _ => by rw [coeff_C]
    have term (l) (k : Fin (κ.σ.level + κ.σ.slack)) := (single l k).scale (some (i, l, k))
    have inner (l) := Computed.sum univ (term l)
    have outer := Computed.sum univ inner
    refine outer.congr fun r => Matrix.ext fun u v => ?_
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.map_apply, Jets.scalar]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  have whole : κ.σ.steps * κ.σ.full = 0 ∨ κ.σ.full ≤ κ.σ.steps * κ.σ.full :=
    κ.σ.steps.eq_zero_or_pos.imp (by simp [·]) (Nat.le_mul_of_pos_left _)
  have long (i) := (merged i).costs_long (j := κ.σ.mergedLevel) κ.σ.steps (by omega) le_rfl κ.merged_le
  have all := Reduces.all long
  rw [Fintype.card_fin, Nat.mul_one] at all
  refine all.of_iff fun r => ?_
  have entry (u v) := IsJet.merge r.jets fun l => F l r u v
  simp only [Run.HasValue, exists_represents_iff, Matrix.of_apply]
  exact ⟨fun h i u v => (entry u v).1 (fun l => h l u v) i, fun h l u v => (entry u v).2 (fun i => h i u v) l⟩

/-- That a computed matrix is zero costs one claim. -/
theorem ComputedMatrix.costs_zero {H : ∀ r : Run κ α, Square r.N (Fin r.n → K)} (h : ComputedMatrix H) :
    Costs (fun r => H r = 0) 0 1 := by
  have sizes := κ.sizes
  refine ((Computed.ofJets fun _ : Fin 1 => h).costs_vanishing (j := 0) (by omega)).of_iff fun r =>
    ⟨fun zero u v => (IsJet.zero (by omega) (by omega)).congr fun k _ => by simp [ofJets, zero, coeff_ofJet],
      fun jets => Matrix.ext fun u v => ?_⟩
  exact (coeff_ofJet_val (fun _ : Fin 1 => H r u v) 0).symm.trans ((jets u v).leading_eq_zero (by omega) (by omega))

/-- So does an equation between computed matrices. -/
theorem ComputedMatrix.costs_eq {H H' : ∀ r : Run κ α, Square r.N (Fin r.n → K)} (h : ComputedMatrix H)
    (h' : ComputedMatrix H') : Costs (fun r => H r = H' r) 0 1 :=
  (h.add h'.neg).costs_zero.of_iff fun _ => add_neg_eq_zero.symm

end RigidMatrices.Claims
