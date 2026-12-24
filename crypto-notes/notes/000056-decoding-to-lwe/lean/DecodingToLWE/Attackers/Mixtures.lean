import Shared.Probability.Basic

/-! # Fixing the random advice (Section 6.1)

A circuit with random advice computes a mixture of maps, one for each value of the advice. The advice does not depend on the
input, so all of it can be drawn at the start, however the circuit is put together. -/

noncomputable section
namespace DecodingToLWE
variable {X Y Z Ω ι : Type}

/-- The randomized map `f` first draws a map with the property `P`, without looking at its input, and then applies it. -/
def MixtureOf (P : (X → Law Y) → Prop) (f : X → Law Y) : Prop := ∃ ρ : Law {g // P g}, ∀ x, f x = ρ.bind fun g => g.1 x

namespace MixtureOf
variable {P P' : (X → Law Y) → Prop} {f f' : X → Law Y}

theorem single (h : P f) : MixtureOf P f := ⟨.pure ⟨f, h⟩, fun _ => rfl⟩

theorem congr (h : MixtureOf P f) (same : ∀ x, f' x = f x) : MixtureOf P f' := funext same ▸ h

/-- A mixture of mixtures is a mixture. -/
theorem mix (ρ : Law Ω) {f : Ω → X → Law Y} (h : ∀ ω, MixtureOf P (f ω)) : MixtureOf P fun x => ρ.bind fun ω => f ω x := by
  choose σ same using h
  exact ⟨ρ.bind σ, fun x => ρ.bind_congr fun ω => same ω x⟩

theorem trans (h : MixtureOf P f) (each : ∀ g, P g → MixtureOf P' g) : MixtureOf P' f :=
  let ⟨ρ, same⟩ := h; (mix ρ fun g => each g.1 g.2).congr same

theorem mono (h : MixtureOf P f) (imp : ∀ g, P g → P' g) : MixtureOf P' f := h.trans fun g hg => single (imp g hg)

/-- A sample that ignores the input is a mixture of constants. -/
theorem draw (μ : Law Y) (h : ∀ y, P fun _ => .pure y) : MixtureOf P fun _ => μ := (mix μ fun y => single (h y) :)

theorem comp {Q : (Y → Law Z) → Prop} {R : (X → Law Z) → Prop} {g : Y → Law Z} (hf : MixtureOf P f) (hg : MixtureOf Q g)
    (rule : ∀ f g, P f → Q g → R fun x => (f x).bind g) : MixtureOf R fun x => (f x).bind g := by
  obtain ⟨ρ, first⟩ := hf
  obtain ⟨σ, second⟩ := hg
  refine (mix ρ fun a => mix σ fun b => single (rule a.1 b.1 a.2 b.2)).congr fun x => ?_
  rw [first, funext second]
  exact (ρ.bind_congr fun a => (a.1 x).bind_comm σ fun y b => b.1 y :)

theorem pair {Q : (X → Law Z) → Prop} {R : (X → Law (Y × Z)) → Prop} {g : X → Law Z} (hf : MixtureOf P f) (hg : MixtureOf Q g)
    (rule : ∀ f g, P f → Q g → R fun x => (f x).prod (g x)) : MixtureOf R fun x => (f x).prod (g x) := by
  obtain ⟨ρ, left⟩ := hf
  obtain ⟨σ, right⟩ := hg
  refine (mix ρ fun a => mix σ fun b => single (rule a.1 b.1 a.2 b.2)).congr fun x => ?_
  rw [left, right]
  exact (ρ.bind_congr fun a => (a.1 x).bind_comm σ fun y b => (b.1 x).map (y, ·) :)

theorem array [Fintype ι] {P : ι → (X → Law Y) → Prop} {R : (X → Law (ι → Y)) → Prop} {f : ι → X → Law Y}
    (h : ∀ i, MixtureOf (P i) (f i)) (rule : ∀ f : ι → X → Law Y, (∀ i, P i (f i)) → R fun x => Law.pi fun i => f i x) :
    MixtureOf R fun x => Law.pi fun i => f i x := by
  choose ρ same using h
  refine (mix (Law.pi ρ) fun a => single (rule (fun i => (a i).1) fun i => (a i).2)).congr fun x => ?_
  simp only [same, Law.pi_bind]

end MixtureOf
end DecodingToLWE
