import DualDistance.Expander.SitesAndHubs
import DualDistance.Expander.Draw.Excess
import Shared.Probability.Basic

/-!
# The random equations

The variables at each hub are divided into `k` *pools* of size `ℓ` (the paper's `λ`), and each site has `κ ℓ` equations.
The `i`th variable of an equation is a uniform member of the `i`th pool of a uniform neighbouring hub. All these choices
are independent.
-/

noncomputable section
namespace DualDistance.SiteGraph
open Finset

variable {Q : ℕ} (Γ : SiteGraph Q) (k κ ℓ : ℕ)

/-- A pool is given by its number and its hub. -/
abbrev Pool := Fin k × Γ.Hub

/-- A variable is given by its pool and its place there. -/
abbrev Variable := Γ.Pool k × Fin ℓ

/-- An equation is given by its site and its place there. -/
abbrev Equation := Γ.Site × Fin (κ * ℓ)

/-- In an outcome of the draw, each equation has chosen `k` times a hub and a place in a pool. -/
abbrev Outcome := Γ.Equation κ ℓ → Fin k → Γ.Hub × Fin ℓ

section Laws
variable [NeZero Q] [NeZero ℓ]

/-- A uniform neighbour of the site `g`. -/
def neighbour (g : Γ.Site) : Law Γ.Hub := unifOn (Γ.hubs g) (card_pos.1 ((NeZero.pos Q).trans_eq (Γ.card_hubs g).symm))

/-- One choice of an equation at the site `g`. -/
def pick (g : Γ.Site) : Law (Γ.Hub × Fin ℓ) := (Γ.neighbour g).prod (unif (Fin ℓ))

/-- All the choices of all the equations. -/
def draw : Law (Γ.Outcome k κ ℓ) := Law.pi fun e => (Γ.pick ℓ e.1).iid (Fin k)

theorem ex_neighbour (g : Γ.Site) (φ : Γ.Hub → ℝ) : (Γ.neighbour g).ex φ = (∑ v ∈ Γ.hubs g, φ v) / Q := by
  rw [neighbour, ex_unifOn, Γ.card_hubs]

/-- Since the graph is regular, averaging over neighbours preserves sums. -/
theorem sum_ex_neighbour (φ : Γ.Hub → ℝ) : ∑ g, (Γ.neighbour g).ex φ = ∑ v, φ v := by
  simp only [ex_neighbour, ← sum_div]
  rw [sum_sum_eq_sum_card_mul fun g => subset_univ (Γ.hubs g)]
  simp only [Γ.card_sites, ← mul_sum]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (NeZero.ne Q))

/-- There are as many hubs as sites. -/
theorem card_hub : Fintype.card Γ.Hub = Γ.size := by
  simpa [size] using (Γ.sum_ex_neighbour fun _ => 1).symm

end Laws

variable {Γ k κ ℓ}

/-- The variable that the choice `c` gives in the `i`th place of an equation. -/
def chosen (i : Fin k) (c : Γ.Hub × Fin ℓ) : Γ.Variable k ℓ := ((i, c.1), c.2)

/-- The variables of an equation that has made the choices `c`. -/
def chosenVars (c : Fin k → Γ.Hub × Fin ℓ) : Finset (Γ.Variable k ℓ) :=
  univ.map ⟨fun i => chosen i (c i), fun _ _ h => congrArg (·.1.1) h⟩

theorem mem_chosenVars {c : Fin k → Γ.Hub × Fin ℓ} {x : Γ.Variable k ℓ} :
    x ∈ chosenVars c ↔ ∃ i, chosen i (c i) = x :=
  mem_map.trans (exists_congr fun i => and_iff_right (mem_univ i))

namespace Outcome
variable (ω : Γ.Outcome k κ ℓ)

/-- The variables of the equation `e`. -/
def vars (e : Γ.Equation κ ℓ) : Finset (Γ.Variable k ℓ) := chosenVars (ω e)

theorem card_vars (e : Γ.Equation κ ℓ) : #(ω.vars e) = k := by simp [vars, chosenVars]

/-- The variables of an equation lie at the hubs next to its site. -/
theorem hub_mem [NeZero Q] [NeZero ℓ] (hω : ω ∈ (Γ.draw k κ ℓ).support) {e : Γ.Equation κ ℓ} {x : Γ.Variable k ℓ}
    (hx : x ∈ ω.vars e) : x.1.2 ∈ Γ.hubs e.1 := by
  obtain ⟨i, rfl⟩ := mem_chosenVars.1 hx
  have := (Law.mem_support_prod.1 (Law.mem_support_pi.1 (Law.mem_support_pi.1 hω e) i)).1
  rwa [neighbour, support_unifOn] at this

/-- `U` is *bad* if it has at most `n / Q` variables and is a minimal set whose excess is too large. -/
def Bad (ε : ℝ) (U : Finset (Γ.Variable k ℓ)) : Prop := Q * #U ≤ Γ.size ∧ Critical ω.vars ε U

open Classical in
/-- The variables that lie in bad sets. -/
def badVars (ε : ℝ) : Finset (Γ.Variable k ℓ) := ({U | ω.Bad ε U} : Finset _).biUnion id

theorem Bad.subset_badVars {ω : Γ.Outcome k κ ℓ} {ε : ℝ} {U : Finset (Γ.Variable k ℓ)} (h : ω.Bad ε U) :
    U ⊆ ω.badVars ε :=
  subset_biUnion_of_mem id (by simpa using h)

end Outcome

/-! ## The costs of the members of a set -/

variable (U : Finset (Γ.Variable k ℓ))

/-- The members of the pool `p` that lie in `U`. -/
def members (p : Γ.Pool k) : Finset (Fin ℓ) := {j | (p, j) ∈ U}

/-- The fraction of the pool `p` that lies in `U`. -/
def fraction (p : Γ.Pool k) : ℝ := #(members U p) / ℓ

/-- The *cost* of a member of `U` is a little more than what it contributes to the exponent of the union bound. -/
def cost (x : Γ.Variable k ℓ) : ℝ := 4 - Real.log (fraction U x.1)

theorem fraction_nonneg (p : Γ.Pool k) : 0 ≤ fraction U p := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem fraction_le_one (p : Γ.Pool k) : fraction U p ≤ 1 :=
  div_le_one_of_le₀ (by simpa using card_le_univ (members U p)) (Nat.cast_nonneg _)

theorem cost_nonneg (x : Γ.Variable k ℓ) : 0 ≤ cost U x := by
  linarith [Real.log_nonpos (fraction_nonneg U x.1) (fraction_le_one U x.1), cost.eq_def U x]

/-- A sum over `U`, pool by pool. -/
theorem sum_eq_sum_pools (f : Γ.Pool k → ℝ) : ∑ x ∈ U, f x.1 = ∑ p, #(members U p) * f p := by
  rw [sum_finset_product U univ (members U) fun x => by simp [members]]
  simp

end DualDistance.SiteGraph
