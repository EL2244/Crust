import Shared.Cryptography.OneWay.Counting
import Shared.Cryptography.Spaces
import SparseSearchToDecision.Background.PowBound
import SparseSearchToDecision.Background.Probability

/-!
# Randomized circuits

As in the paper, a randomized circuit is a probability distribution over circuits. Its coins cost nothing, and at the
end the best ones are fixed. The coins may have any finite law, where those of the shared `HasRandomCirc` are fair bits.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Finset

variable {ι Ω X Y Z : Type} [Bits X] [Bits Y] [Bits Z] {s s' : ℕ}

/-- A function of few coordinates is computed by looking it up in a table. -/
theorem hasCirc_of_dependsOn [Finite ι] [Fintype Z] [Nonempty Z] [Faithful Z] {f : (ι → Z) → Y} {S : Finset ι}
    (h : DependsOn f S) : HasCirc f (Fintype.card Z ^ #S * (#S * len Z + 2 * len Y)) := by
  classical
  have : Nonempty Y := ⟨f (Classical.arbitrary _)⟩
  obtain ⟨g, rfl⟩ : ∃ g : (S → Z) → Y, f = g ∘ S.restrict := dependsOn_iff_exists_comp.1 h
  exact ((HasCirc.table g).comp_proj (f := fun (z : ι → Z) (i : S) => z i) (by fun_prop)).mono (by simp)

/-- `A x` is the law of the output, on the input `x`, of a random circuit of size at most `s`. -/
def RandomCirc (A : X → Law Y) (s : ℕ) : Prop :=
  ∃ C : Law (X → Y), (∀ f ∈ C.support, HasCirc f s) ∧ ∀ x, A x = C.map (· x)

namespace RandomCirc
variable {A : X → Law Y}

theorem mono (h : RandomCirc A s) (le : s ≤ s') : RandomCirc A s' :=
  let ⟨C, small, runs⟩ := h
  ⟨C, fun f hf => (small f hf).mono le, runs⟩

theorem congr {B : X → Law Y} (h : RandomCirc A s) (same : ∀ x, B x = A x) : RandomCirc B s := funext same ▸ h

protected theorem pure {f : X → Y} (h : HasCirc f s) : RandomCirc (fun x => Law.pure (f x)) s :=
  ⟨.pure f, by simpa using h, fun _ => rfl⟩

/-- Coins that do not depend on the input are free. -/
theorem coins (ν : Law Ω) {A : Ω → X → Law Y} (h : ∀ ω, RandomCirc (A ω) s) :
    RandomCirc (fun x => ν.bind fun ω => A ω x) s := by
  choose C small runs using h
  refine ⟨ν.bind C, fun f hf => ?_, fun x => ν.bind_congr fun ω => runs ω x⟩
  obtain ⟨ω, -, hf⟩ := Law.mem_support_bind.1 hf
  exact small ω f hf

protected theorem bind {B : Y → Law Z} (hA : RandomCirc A s) (hB : RandomCirc B s') :
    RandomCirc (fun x => (A x).bind B) (s + s') := by
  obtain ⟨C, small, runs⟩ := hA
  obtain ⟨C', small', runs'⟩ := hB
  refine ⟨C.bind fun f => C'.map fun g x => g (f x), fun f hf => ?_, fun x => ?_⟩
  · simp only [Law.mem_support_bind, Law.mem_support_map] at hf
    obtain ⟨f, hf, g, hg, rfl⟩ := hf
    exact add_comm s' s ▸ (small' g hg).comp (small f hf)
  · simp only [runs, runs', Law.map_bind, Law.bind_map, Law.map_map]

/-- Processing the output. -/
theorem map {f : Y → Z} (hA : RandomCirc A s) (hf : HasCirc f s') : RandomCirc (fun x => (A x).map f) (s + s') :=
  hA.bind (.pure hf)

/-- Preparing the input. -/
theorem comp {f : Z → X} (hA : RandomCirc A s) (hf : HasCirc f s') : RandomCirc (fun z => A (f z)) (s + s') :=
  add_comm s' s ▸ (RandomCirc.pure hf).bind hA

/-- Rewiring the input is free. -/
theorem comp_proj {f : Z → X} (hA : RandomCirc A s) (hf : IsProj f) : RandomCirc (fun z => A (f z)) s :=
  hA.comp (hf.hasCirc (s := 0))

/-- Independent runs on the same input. -/
theorem pi [Fintype ι] {A : ι → X → Law Y} (h : ∀ i, RandomCirc (A i) s) :
    RandomCirc (fun x => Law.pi fun i => A i x) (Fintype.card ι * s) := by
  choose C small runs using h
  refine ⟨(Law.pi C).map fun f x i => f i x, fun g hg => ?_, fun x => ?_⟩
  · obtain ⟨f, hf, rfl⟩ := Law.mem_support_map.1 hg
    exact .pi_const fun i => small i (f i) (Law.mem_support_pi.1 hf i)
  · simp only [runs, Law.pi_map, Law.map_map]

/-- Fixing the best coins gives an ordinary circuit that succeeds at least as often. -/
theorem exists_circuit (h : RandomCirc A s) (μ : Law Ω) (input : Ω → X) (good : Ω → Y → Prop) :
    ∃ f, HasCirc f s ∧ (μ.ex fun ω => (A (input ω)).pr (good ω)) ≤ μ.pr fun ω => good ω (f (input ω)) := by
  obtain ⟨C, small, runs⟩ := h
  obtain ⟨f, hf, best⟩ := C.exists_mem_ex_le fun f => μ.pr fun ω => good ω (f (input ω))
  refine ⟨f, small f hf, le_of_eq_of_le ?_ best⟩
  simp only [runs]
  exact Law.ex_comm μ C fun ω f => ind (good ω (f (input ω)))

end RandomCirc
end SparseSearchToDecision
