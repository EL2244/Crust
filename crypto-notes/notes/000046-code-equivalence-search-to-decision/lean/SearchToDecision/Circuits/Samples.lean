import SearchToDecision.Circuits.Composition

/-!
# Randomized circuits

A randomized circuit may choose among other circuits at random, at no cost, and may run several of them independently.
-/

noncomputable section
namespace SearchToDecision
open Complexity
open Fintype (card)

namespace Machine
variable {F α β γ τ : Type} [Fintype F] [Bits F] [Bits α] [Bits β] [Bits γ] {M : Machine F} {s t : ℝ}

theorem Computes.samples {f : α → β} (hf : M.Computes f s) : M.Samples (fun x => Law.pure (f x)) s :=
  ⟨.pure f, by simpa [Law.support_pure] using hf, fun _ => rfl⟩

namespace Samples
variable {κ κ' : α → Law β}

theorem mono (hκ : M.Samples κ s) (le : s ≤ t) : M.Samples κ t := by
  obtain ⟨μ, cost, output⟩ := hκ
  exact ⟨μ, fun f hf => (cost f hf).mono le, output⟩

theorem congr (hκ : M.Samples κ s) (same : ∀ x, κ' x = κ x) : M.Samples κ' s := funext same ▸ hκ

theorem nonneg [Nonempty F] (hκ : M.Samples κ s) : 0 ≤ s := by
  obtain ⟨μ, cost, -⟩ := hκ
  obtain ⟨f, hf⟩ := μ.support_nonempty
  exact (cost f hf).nonneg

/-- Choose one of several randomized circuits at random. -/
theorem mix {Ω : Type*} (ν : Law Ω) {κ : Ω → α → Law β} (hκ : ∀ ω, M.Samples (κ ω) s) :
    M.Samples (fun x => ν.bind fun ω => κ ω x) s := by
  choose μ cost output using hκ
  refine ⟨ν.bind μ, fun f hf => ?_, fun x => ν.bind_congr fun ω => output ω x⟩
  obtain ⟨ω, -, hω⟩ := Law.mem_support_bind.1 hf
  exact cost ω f hω

/-- Prepare the input. -/
theorem comp {g : γ → α} (hκ : M.Samples κ s) (hg : M.Computes g t) : M.Samples (fun x => κ (g x)) (s + t) := by
  obtain ⟨μ, cost, output⟩ := hκ
  refine ⟨μ.map fun f x => f (g x), fun _ mem => ?_, fun x => output (g x)⟩
  obtain ⟨f, hf, rfl⟩ := Law.mem_support_map.1 mem
  exact (cost f hf).comp hg

/-- Process the output, with the input at hand. -/
theorem map (g : α → β → γ) (hκ : M.Samples κ s) (hg : M.Computes (fun x : α × β => g x.1 x.2) t) :
    M.Samples (fun x => (κ x).map (g x)) (s + t) := by
  obtain ⟨μ, cost, output⟩ := hκ
  refine ⟨μ.map fun f x => g x (f x), fun _ mem => ?_, fun x => congrArg (Law.map · (g x)) (output x)⟩
  obtain ⟨f, hf, rfl⟩ := Law.mem_support_map.1 mem
  exact (hg.comp (Computes.id.pair (cost f hf))).mono (by linarith)

/-- Two independent runs. -/
theorem prod {κ' : α → Law γ} (hκ : M.Samples κ s) (hκ' : M.Samples κ' t) : M.Samples (fun x => (κ x).prod (κ' x)) (s + t) := by
  obtain ⟨μ, cost, output⟩ := hκ
  obtain ⟨μ', cost', output'⟩ := hκ'
  refine ⟨(μ.prod μ').map fun f x => (f.1 x, f.2 x), fun _ mem => ?_, fun x => congrArg₂ Law.prod (output x) (output' x)⟩
  obtain ⟨f, hf, rfl⟩ := Law.mem_support_map.1 mem
  exact (cost _ (Law.mem_support_prod.1 hf).1).pair (cost' _ (Law.mem_support_prod.1 hf).2)

/-- Many independent runs. -/
theorem pi [Fintype τ] {κ : τ → α → Law β} (hκ : ∀ i, M.Samples (κ i) s) :
    M.Samples (fun x => Law.pi fun i => κ i x) (card τ * s) := by
  choose μ cost output using hκ
  refine ⟨(Law.pi μ).map fun f x i => f i x, fun _ mem => ?_, fun x => ?_⟩
  · obtain ⟨f, hf, rfl⟩ := Law.mem_support_map.1 mem
    exact .pi fun i => cost i _ (Law.mem_support_pi.1 hf i)
  · exact (Law.pi_map μ fun _ f => f x).symm.trans (congrArg Law.pi (funext fun i => output i x))

/-- The random choices can be fixed by averaging. -/
theorem exists_computes (hκ : M.Samples κ s) {Ω : Type*} (ν : Law Ω) (input : Ω → α) (wins : Ω → β → Prop) :
    ∃ f, M.Computes f s ∧ (ν.ex fun ω => (κ (input ω)).pr (wins ω)) ≤ ν.pr fun ω => wins ω (f (input ω)) := by
  obtain ⟨μ, cost, output⟩ := hκ
  obtain ⟨f, hf, best⟩ := μ.exists_mem_ex_le fun f => ν.pr fun ω => wins ω (f (input ω))
  refine ⟨f, cost f hf, le_trans (le_of_eq ?_) best⟩
  simp only [← output]
  exact ν.ex_comm μ _

end Samples
end Machine

end SearchToDecision
