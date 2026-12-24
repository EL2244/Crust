import OneInstance.Definitions.Cost
import Shared.Complexity.Circuit.Boolean
import Shared.Probability.Basic

/-!
# When costs add (Remark 6.3)

Suppose that a class of algorithms contains the circuits, and can run one of its algorithms after another. Then the
distributions on this class can carry out any black-box circuit, with costs that add: the random choices of the circuit
become part of the distribution. The first example is the class of Boolean circuits itself.
-/

noncomputable section
namespace OneInstance
open Complexity

variable {X Y : Type} [Bits X] [Bits Y]

namespace Algorithms
variable {𝒜 ℬ : Algorithms}

/-- The class contains the circuits, and can run one algorithm after another. Passing wires along is free. -/
structure Composable (𝒜 : Algorithms) : Prop where
  circuit : ∀ {X Y : Type} [Bits X] [Bits Y] {f : X → Y} {s : ℕ}, HasCirc f s → 𝒜.Computes (fun x => .pure (f x)) s
  sequence : ∀ {X Q R S Y : Type} [Bits X] [Bits Q] [Bits R] [Bits S] [Bits Y] {query : X → Q} {next : X × R → S}
    {A : Q → Law R} {B : S → Law Y} {c d : ℕ}, IsProj query → IsProj next → 𝒜.Computes A c → 𝒜.Computes B d →
    𝒜.Computes (fun x => (A (query x)).bind fun a => B (next (x, a))) (c + d)

/-- Distributions on the algorithms of a class. -/
def distributions (𝒜 : Algorithms) : Algorithms where
  Computes {X Y} _ _ f c := ∃ μ : Law (X → Law Y), (∀ g ∈ μ.support, 𝒜.Computes g c) ∧ ∀ x, f x = μ.bind (· x)

/-- A single algorithm is a distribution on algorithms. -/
theorem Computes.distributions {f : X → Law Y} {c : ℕ} (h : 𝒜.Computes f c) : 𝒜.distributions.Computes f c :=
  ⟨.pure f, by simpa [Law.support_pure] using h, fun x => (Law.pure_bind f (· x)).symm⟩

/-- A random choice between distributions is again a distribution. -/
theorem distributions_draw {Ω : Type} (μ : Law Ω) {f : Ω → X → Law Y} {c : ℕ}
    (each : ∀ ω, 𝒜.distributions.Computes (f ω) c) : 𝒜.distributions.Computes (fun x => μ.bind fun ω => f ω x) c := by
  have each : ∀ ω, ∃ ν : Law (X → Law Y), (∀ g ∈ ν.support, 𝒜.Computes g c) ∧ ∀ x, f ω x = ν.bind (· x) := each
  choose ν cheap same using each
  refine ⟨μ.bind ν, fun g mem => ?_, fun x => by simp only [Law.bind_bind, same]⟩
  obtain ⟨ω, -, mem⟩ := Law.mem_support_bind.1 mem
  exact cheap ω g mem

/-- To run one distribution after another, draw from both independently. -/
theorem Composable.distributions (h : 𝒜.Composable) : 𝒜.distributions.Composable where
  circuit small := (h.circuit small).distributions
  sequence := by
    rintro X Q R S Y _ _ _ _ _ query next A B c d wired wired' ⟨μ, cheapA, sameA⟩ ⟨ν, cheapB, sameB⟩
    refine ⟨(μ.prod ν).map fun p x => (p.1 (query x)).bind fun a => p.2 (next (x, a)), fun _ drawn => ?_, fun x => ?_⟩
    · obtain ⟨p, mem, rfl⟩ := Law.mem_support_map.1 drawn
      rw [Law.mem_support_prod] at mem
      exact h.sequence wired wired' (cheapA _ mem.1) (cheapB _ mem.2)
    · simp only [sameA, sameB, Law.map_bind, Law.prod_bind, Law.bind_bind]
      exact μ.bind_congr fun _ => Law.bind_comm _ _ _

/-- **Costs add** for the distributions on a composable class. -/
theorem Composable.costsAdd (h : 𝒜.Composable) : 𝒜.distributions.CostsAdd := by
  intro Q R X Y _ _ _ _ F A runs gates T blackBox cost
  have h := h.distributions
  induction blackBox with
  | output small => exact h.circuit (small.mono (Nat.le_add_left _ _))
  | @run X S _ _ g F r s t small _ rest =>
    have answer := h.sequence (X := Q × S) IsProj.id.fst (IsProj.id.snd.prodMk IsProj.id.fst.snd) cost rest
    have all := h.sequence IsProj.id IsProj.id.snd (h.circuit small) answer
    rw [show (r + 1) * T + (s + t) = s + (T + (r * T + t)) by ring]
    simpa only [Law.pure_bind] using all
  | draw μ _ each => exact distributions_draw μ each

theorem CostsAdd.congr (h : 𝒜.CostsAdd)
    (same : ∀ {X Y : Type} [Bits X] [Bits Y] (f : X → Law Y) c, 𝒜.Computes f c ↔ ℬ.Computes f c) : ℬ.CostsAdd := by
  intro Q R X Y _ _ _ _ F A runs gates T blackBox cost
  exact (same _ _).1 (h blackBox ((same _ _).2 cost))

/-! ## Deterministic algorithms -/

variable (Has : ∀ {X Y : Type} [Bits X] [Bits Y], (X → Y) → ℕ → Prop)

/-- The class of deterministic algorithms whose costs are given by `Has`. -/
def deterministic : Algorithms where
  Computes {X Y} _ _ f c := ∃ g : X → Y, Has g c ∧ f = fun x => .pure (g x)

theorem distributions_deterministic (f : X → Law Y) (c : ℕ) : (deterministic Has).distributions.Computes f c ↔
    ∃ μ : Law (X → Y), (∀ g ∈ μ.support, Has g c) ∧ ∀ x, f x = μ.map (· x) := by
  constructor
  · rintro ⟨μ, cheap, same⟩
    choose value mem using fun ν : Law Y => show ∃ y, y ∈ ν.support from ν.support_nonempty
    have value_pure (y : Y) : value (.pure y) = y := by simpa [Law.support_pure] using mem (.pure y)
    refine ⟨μ.map fun g x => value (g x), fun _ drawn => ?_, fun x => ?_⟩
    · obtain ⟨g, mem, rfl⟩ := Law.mem_support_map.1 drawn
      obtain ⟨g, has, rfl⟩ := cheap g mem
      simpa only [value_pure] using has
    · rw [same, Law.map_map, ← Law.bind_pure_comp]
      refine μ.bind_congr_support fun g mem => ?_
      obtain ⟨g, -, rfl⟩ := cheap g mem
      simp only [value_pure]
  · rintro ⟨μ, cheap, same⟩
    refine ⟨μ.map fun g x => .pure (g x), fun _ drawn => ?_, fun x => by rw [same, Law.map_bind]; rfl⟩
    obtain ⟨g, mem, rfl⟩ := Law.mem_support_map.1 drawn
    exact ⟨g, cheap g mem, rfl⟩

end Algorithms

/-! ## Circuits -/

/-- Distributions on Boolean circuits with at most `c` gates. -/
def circuits : Algorithms where
  Computes {X Y} _ _ f c := ∃ μ : Law (X → Y), (∀ g ∈ μ.support, HasCirc g c) ∧ ∀ x, f x = μ.map (· x)

theorem circuits_composable : (Algorithms.deterministic @HasCirc).Composable where
  circuit small := ⟨_, small, rfl⟩
  sequence := by
    rintro X Q R S Y _ _ _ _ _ query next _ _ c d wired wired' ⟨f, first, rfl⟩ ⟨g, second, rfl⟩
    exact ⟨_, (first.comp_proj wired).share (second.comp_proj wired'), funext fun x => Law.pure_bind _ _⟩

/-- So all the results also hold if costs are the sizes of Boolean circuits, with no memory accesses. -/
theorem circuits_costsAdd : circuits.CostsAdd :=
  Algorithms.CostsAdd.congr circuits_composable.costsAdd (Algorithms.distributions_deterministic @HasCirc)

end OneInstance
