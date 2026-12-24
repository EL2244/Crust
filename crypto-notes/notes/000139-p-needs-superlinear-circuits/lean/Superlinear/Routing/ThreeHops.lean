import Superlinear.Routing.Hop

/-! # Three hops along a small set of directions (Lemma 17.7, Step 2)

Every item has to move from its cell `u` to the cell `u + step ξ`, where `ξ` is its direction. One hop with a bin for
each direction would do if the directions in every cell were spread evenly, but they may all be the same. So we spread
the items of a cell evenly over *routes* `(ζ, υ)`. The middle hop goes in the direction `ξ + ζ`, and the first and last
hops make up for the change.

This file counts the items that overflow, and has no circuits. A cell starts with at most `m` items, which the paper
calls `n`, and its bins have `2 * m` places in all. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
variable {Γ Ξ Υ S S₁ S₂ S₃ J α β : Type} [Fintype Γ] [Fintype Ξ] [Fintype Υ] [Fintype S] [Fintype S₁] [Fintype S₂]
  [Fintype S₃] [Fintype J] {ε : ℝ} {m : ℕ}

/-- What the hops achieve. Each item `a` of `x`, in the cell `u`, should go to the cell `goal u a`. -/
structure Transports (goal : Γ → α → Γ) (m : ℕ) (x : Γ × S → Bool × α) (arrived : Γ × S₃ → Bool × α)
    (left : J → Bool × α) : Prop where
  /-- Items arrive only in the right cell. -/
  home : ∀ φ, cellTotal arrived φ ≤ cellTotal x fun u a => φ (goal u a) a
  /-- No item is made up or copied. -/
  no_copies : ∀ ψ, total arrived ψ + total left ψ ≤ total x ψ
  /-- If at most `m` items have the same goal, then every item has arrived or is in `left`. -/
  no_loss : (∀ u, numWith x (fun u' a => goal u' a = u) ≤ m) → ∀ ψ, total arrived ψ + total left ψ = total x ψ

/-- We may forget a part of the items that has no effect on their goals. -/
theorem Transports.map {goal : Γ → β → Γ} {x : Γ × S → Bool × α} {arrived : Γ × S₃ → Bool × α} {left : J → Bool × α}
    (f : α → β) (h : Transports (fun u a => goal u (f a)) m x arrived left) :
    Transports goal m (mapItems f x) (mapItems f arrived) (mapItems f left) where
  home φ := h.home fun u a => φ u (f a)
  no_copies ψ := h.no_copies (ψ ∘ f)
  no_loss few ψ := h.no_loss few (ψ ∘ f)

/-! ## Directions and routes -/

/-- The setting of Section 17.5, with the cells `Γ`, the directions `Ξ` and the seeds `Υ` of a sampler. -/
structure Directions (Γ Ξ Υ : Type) [AddCommGroup Γ] [AddCommGroup Ξ] [Fintype Γ] [Fintype Υ] [Nonempty Υ] (ε : ℝ) where
  /-- The step between cells that a direction stands for, the paper's φ. -/
  step : Ξ → Γ
  /-- The paper's automorphisms A. -/
  twist : Ξ → Γ ≃+ Γ
  /-- The offsets at which the sampler looks, the paper's τ. -/
  sample : Υ → Γ
  /-- The cocycle identity (17.1). -/
  cocycle : ∀ ξ ζ, step (ξ + ζ) = twist ζ (step ξ) + step ζ
  /-- The sampler has the expected error `ε`. -/
  sampler : ∀ f : Γ → ℝ, (∀ u, |f u| ≤ 1) →
    (unif Γ).ex (fun u => |(unif Υ).ex (fun υ => f (u + sample υ)) - (unif Γ).ex f|) ≤ ε

/-- The number of items of the cell `u` with the direction `ξ`, the paper's N(u, ξ). -/
def demand (direction : α → Ξ) (x : Γ × S → Bool × α) (u : Γ) (ξ : Ξ) : ℕ :=
  numWith x fun u' a => u' = u ∧ direction a = ξ

/-- The items of `x` have been given routes evenly. -/
structure EvenRoutes (route : α → Ξ × Υ) (direction : α → Ξ) (m : ℕ) (x : Γ × S → Bool × α) : Prop where
  /-- The items with one cell and one direction are spread evenly over the routes, up to one item. -/
  even : ∀ u ρ ξ, Fintype.card (Ξ × Υ) * numWith x (fun u' a => u' = u ∧ route a = ρ ∧ direction a = ξ) ≤
    demand direction x u ξ + Fintype.card (Ξ × Υ)
  /-- A cell has at most `m` items. -/
  cells : ∀ u, numWith x (fun u' _ => u' = u) ≤ m
  /-- There are so few directions and routes that these extra items do not matter. -/
  few : Fintype.card Ξ * Fintype.card (Ξ × Υ) ≤ m

namespace EvenRoutes
variable {route : α → Ξ × Υ} {direction : α → Ξ} {x : Γ × S → Bool × α} {P : Γ → α → Prop}

/-- The load of a bin, from a list of the cells, routes and directions that lead to it. -/
theorem load (h : EvenRoutes route direction m x) {I : Type} [Fintype I] (u : I → Γ) (ρ : I → Ξ × Υ) (ξ : I → Ξ)
    (covers : ∀ u' a, P u' a → ∃ i, u' = u i ∧ route a = ρ i ∧ direction a = ξ i) :
    Fintype.card (Ξ × Υ) * numWith x P ≤
      ∑ i, demand direction x (u i) (ξ i) + Fintype.card I * Fintype.card (Ξ × Υ) := by
  refine (Nat.mul_le_mul_left _ (numWith_le_sum x covers)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun i _ => h.even (u i) (ρ i) (ξ i)).trans_eq ?_
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul]

/-- **The first and the last hop.** Take, for each direction, the items of one cell. If these are at most `m` in all,
then those with one route fit into a bin. -/
theorem route_fits (h : EvenRoutes route direction m x) (cell : Ξ → Γ) (ρ : Ξ × Υ)
    (few : numWith x (fun u a => u = cell (direction a)) ≤ m)
    (covers : ∀ u a, P u a → u = cell (direction a) ∧ route a = ρ) : Fintype.card (Ξ × Υ) * numWith x P ≤ 2 * m := by
  have load := h.load cell (fun _ => ρ) (fun ξ => ξ) fun u a hP => ⟨_, (covers u a hP).1, (covers u a hP).2, rfl⟩
  have all : ∑ ξ, demand direction x (cell ξ) ξ ≤ m := (sum_numWith x direction cell).trans_le few
  have := h.few
  omega

theorem sum_demand_le (h : EvenRoutes route direction m x) (u : Γ) : ∑ ξ, demand direction x u ξ ≤ m :=
  (sum_numWith x direction fun _ => u).trans_le (h.cells u)

end EvenRoutes

variable [AddCommGroup Γ] [AddCommGroup Ξ] [Nonempty Υ]

namespace Directions
variable (D : Directions Γ Ξ Υ ε)

/-- The first hop on the route `(ζ, υ)` leads from `u` to `twist ζ (u - sample υ)`. -/
def first (ρ : Ξ × Υ) : Equiv.Perm Γ := (Equiv.subRight (D.sample ρ.2)).trans (D.twist ρ.1).toEquiv

/-- The middle hop is one step. -/
def middle (ξ : Ξ) : Equiv.Perm Γ := Equiv.addRight (D.step ξ)

/-- The last hop on the route `(ζ, υ)` takes back the step `ζ`, and then the first hop. -/
def last (ρ : Ξ × Υ) : Equiv.Perm Γ := (Equiv.subRight (D.step ρ.1)).trans (D.first ρ).symm

/-- How far the samples of `f` around `u` are from the mean of `f`. -/
def deviation (f : Γ → ℝ) (u : Γ) : ℝ := |(unif Υ).ex (fun υ => f (u + D.sample υ)) - (unif Γ).ex f|

omit [Fintype Ξ]

/-- Whatever its route, an item arrives in the right cell. -/
theorem arrives (ρ : Ξ × Υ) (ξ : Ξ) (u : Γ) : D.last ρ (D.middle (ξ + ρ.1) (D.first ρ u)) = u + D.step ξ := by
  refine (D.first ρ).symm_apply_eq.2 ?_
  show D.twist ρ.1 (u - D.sample ρ.2) + D.step (ξ + ρ.1) - D.step ρ.1 = D.twist ρ.1 (u + D.step ξ - D.sample ρ.2)
  rw [D.cocycle, map_sub, map_sub, map_add]
  abel

theorem sum_sample_le (f : Γ → ℝ) (u : Γ) :
    ∑ υ, f (u + D.sample υ) ≤ Fintype.card Υ * (D.deviation f u + (unif Γ).ex f) :=
  (sum_eq_card_mul_ex_unif _).trans_le
    (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.1 (le_abs_self _)) (Nat.cast_nonneg _))

/-- The sampler, for counts between 0 and `m`. -/
theorem sum_deviation_le {f : Γ → ℕ} (pos : 0 < m) (bounded : ∀ u, f u ≤ m) :
    ∑ u, D.deviation (fun u => f u) u ≤ Fintype.card Γ * (ε * m) := by
  have size : (0 : ℝ) < m := Nat.cast_pos.2 pos
  have sampler := D.sampler (fun u => f u / m) fun u => by
    rw [abs_of_nonneg (by positivity), div_le_one size]
    exact Nat.cast_le.2 (bounded u)
  simp only [Law.ex_div_const, ← sub_div, abs_div, abs_of_pos size] at sampler
  rw [sum_eq_card_mul_ex_unif]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ size).1 sampler) (Nat.cast_nonneg _)

end Directions

/-! ## The middle hop -/

variable {route : α → Ξ × Υ} {direction : α → Ξ} {x : Γ × S → Bool × α}

/-- The number of items that the first hop brings to the cell `u`, and that go on from there in the direction `ξ`. -/
def middleLoad (D : Directions Γ Ξ Υ ε) (route : α → Ξ × Υ) (direction : α → Ξ) (x : Γ × S → Bool × α) (u : Γ)
    (ξ : Ξ) : ℕ := numWith x fun u' a => D.first (route a) u' = u ∧ direction a + (route a).1 = ξ

/-- A bin of the middle hop collects its items from a sample of the cells. So it exceeds its capacity only as far as the
sampler errs. -/
theorem EvenRoutes.middleLoad_le (h : EvenRoutes route direction m x) (D : Directions Γ Ξ Υ ε) (u : Γ) (ξ : Ξ) :
    (Fintype.card Ξ * middleLoad D route direction x u ξ : ℝ) ≤
      2 * m + ∑ ζ, D.deviation (fun u' => demand direction x u' (ξ - ζ)) ((D.twist ζ).symm u) := by
  have samples : (0 : ℝ) < Fintype.card Υ := Nat.cast_pos.2 Fintype.card_pos
  -- The route of an item in this bin determines the cell where it started, and its direction.
  have load : Fintype.card (Ξ × Υ) * middleLoad D route direction x u ξ ≤ _ :=
    h.load (fun ρ : Ξ × Υ => (D.twist ρ.1).symm u + D.sample ρ.2) id (fun ρ => ξ - ρ.1)
      fun _ a here => ⟨route a, (D.first (route a)).eq_symm_apply.2 here.1, rfl, eq_sub_of_add_eq here.2⟩
  -- Replace each sample by the mean and the deviation. The means add up to at most `m`.
  have sampled := sum_le_sum (s := univ) fun ζ _ =>
    D.sum_sample_le (fun u' => demand direction x u' (ξ - ζ)) ((D.twist ζ).symm u)
  have means : ∑ ζ, (unif Γ).ex (fun u' => demand direction x u' (ξ - ζ)) ≤ m := by
    rw [← Law.ex_sum]
    refine Law.ex_le_const _ fun u' => ?_
    exact_mod_cast ((Equiv.subLeft ξ).sum_comp (demand direction x u')).trans_le (h.sum_demand_le u')
  have few := h.few
  rw [← mul_sum, sum_add_distrib] at sampled
  rw [Fintype.sum_prod_type] at load
  rw [← Nat.cast_le (α := ℝ), Fintype.card_prod] at load few
  push_cast at load few
  refine le_of_mul_le_mul_left ?_ samples
  linarith [mul_le_mul_of_nonneg_left few samples.le, mul_le_mul_of_nonneg_left means samples.le]

/-- Summed over all bins, the excess is a fraction `ε * |Ξ|` of the items. Both sides are multiplied by `|Ξ|`. -/
theorem EvenRoutes.middle_overflow (h : EvenRoutes route direction m x) (D : Directions Γ Ξ Υ ε) :
    ((∑ u, ∑ ξ, (Fintype.card Ξ * middleLoad D route direction x u ξ - 2 * m) : ℕ) : ℝ) ≤
      Fintype.card Ξ * (ε * Fintype.card Ξ * (Fintype.card Γ * m)) := by
  let deviation (ξ : Ξ) : Γ → ℝ := D.deviation fun u => demand direction x u ξ
  have oneBin (u : Γ) (ξ : Ξ) : ((Fintype.card Ξ * middleLoad D route direction x u ξ - 2 * m : ℕ) : ℝ) ≤
      ∑ ζ, deviation (ξ - ζ) ((D.twist ζ).symm u) := by
    rcases Nat.le_total (Fintype.card Ξ * middleLoad D route direction x u ξ) (2 * m) with fits | excess
    · rw [Nat.sub_eq_zero_of_le fits, Nat.cast_zero]
      exact sum_nonneg fun _ _ => abs_nonneg _
    · rw [Nat.cast_sub excess]
      push_cast
      exact sub_le_iff_le_add'.2 (h.middleLoad_le D u ξ)
  have mean (ξ : Ξ) : ∑ u, deviation ξ u ≤ Fintype.card Γ * (ε * m) :=
    D.sum_deviation_le ((Nat.mul_pos Fintype.card_pos Fintype.card_pos).trans_le h.few)
      fun u => (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ ξ)).trans (h.sum_demand_le u)
  calc _ ≤ ∑ u, ∑ ξ, ∑ ζ, deviation (ξ - ζ) ((D.twist ζ).symm u) := by
        simp only [Nat.cast_sum]
        exact sum_le_sum fun u _ => sum_le_sum fun ξ _ => oneBin u ξ
    _ = ∑ ξ, ∑ ζ, ∑ u, deviation (ξ - ζ) u :=
        sum_comm.trans <| sum_congr rfl fun ξ _ => sum_comm.trans <| sum_congr rfl fun ζ _ =>
          (D.twist ζ).symm.toEquiv.sum_comp (deviation (ξ - ζ))
    _ ≤ ∑ _ξ : Ξ, ∑ _ζ : Ξ, Fintype.card Γ * (ε * m) := sum_le_sum fun _ _ => sum_le_sum fun _ _ => mean _
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring

/-! ## All three hops -/

/-- **Step 2 of Lemma 17.7.** Three hops take every item one step in its direction, except for a fraction `ε * |Ξ|` that
the middle hop leaves behind. The last hop loses nothing, provided that no cell is the goal of more than `m` items. -/
theorem three_hops (D : Directions Γ Ξ Υ ε) (h : EvenRoutes route direction m x) {left₀ : Γ × S → Bool × α}
    {x₁ left₁ : Γ × S₁ → Bool × α} {x₂ left₂ : Γ × S₂ → Bool × α} {x₃ : Γ × S₃ → Bool × α}
    (first : Hops D.first route (2 * m) x x₁ left₀)
    (middle : Hops D.middle (fun a => direction a + (route a).1) (2 * m) x₁ x₂ left₁)
    (last : Hops D.last route (2 * m) x₂ x₃ left₂) :
    Transports (fun u a => u + D.step (direction a)) m x x₃ left₁ ∧
      (numItems left₁ : ℝ) ≤ ε * Fintype.card Ξ * (Fintype.card Γ * m) := by
  -- The items in a bin of the first hop have started in the same cell.
  have firstFits : numItems left₀ = 0 :=
    first.none_left fun u ρ => h.route_fits (fun _ => u) ρ (h.cells u) fun _ _ here => here
  -- The items in a bin of the last hop have the same goal.
  have lastFits (goals : ∀ u, numWith x (fun u' a => u' + D.step (direction a) = u) ≤ m) : numItems left₂ = 0 := by
    refine last.none_left fun u ρ => (Nat.mul_le_mul_left _ ((middle.numWith_le _).trans (first.numWith_le _))).trans ?_
    refine h.route_fits (fun ξ => D.last ρ u - D.step ξ) ρ (by simpa only [eq_sub_iff_add_eq] using goals _) ?_
    rintro u' a ⟨rfl, rfl⟩
    exact ⟨by rw [D.arrives, add_sub_cancel_right], rfl⟩
  have totals (ψ : α → ℕ) : total x₃ ψ + total left₁ ψ + total left₂ ψ = total x ψ := by
    have := total_of_no_items firstFits ψ
    linarith [first.total_eq ψ, middle.total_eq ψ, last.total_eq ψ]
  refine ⟨{ home := fun φ => ?_, no_copies := fun ψ => Nat.le.intro (totals ψ), no_loss := fun goals ψ => ?_ }, ?_⟩
  · simpa only [D.arrives] using ((last.cellTotal_le φ).trans (middle.cellTotal_le _)).trans (first.cellTotal_le _)
  · rw [← totals, total_of_no_items (lastFits goals), add_zero]
  · have excess : Fintype.card Ξ * numItems left₁ ≤
        ∑ u, ∑ ξ, (Fintype.card Ξ * middleLoad D route direction x u ξ - 2 * m) :=
      middle.overflow.trans_le <| sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
        Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (first.numWith_le _)) _
    refine le_of_mul_le_mul_left (le_trans ?_ (h.middle_overflow D)) (Nat.cast_pos.2 Fintype.card_pos)
    exact_mod_cast excess

end Superlinear.Recursion
