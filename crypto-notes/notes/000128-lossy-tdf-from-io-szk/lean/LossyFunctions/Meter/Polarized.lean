import LossyFunctions.Meter.Ladder
import Shared.Probability.Coupling
import Shared.Cryptography.ZeroKnowledge.Circuits

/-!
# One circuit samples every polarized instance
-/

noncomputable section
namespace LossyFunctions.Meter
open Complexity Cryptography Filter Function Regime

variable [Regime] {u ℓ : Scale} {α : Type} [Coded α] {A : PromiseProblem α}

/-- The polarization lemma, with the instance as an input of the sampler. -/
theorem exists_polarized (polarizable : A.Polarizable) (le : u ≤ ℓ) :
    ∃ (m m' : Index → ℕ) (D : ∀ i, Str (u i) → F2 × Str (m i) × Str (m' i) → Str (m i + m' i)), Small₂ ℓ D ∧
      (∀ i, ∀ a ∈ A.yes, codeLength a ≤ u i → 1 - 1 / 2 ^ ℓ i ≤ distance (D i (input (u i) a))) ∧
      ∀ i, ∀ a ∈ A.no, codeLength a ≤ u i → distance (D i (input (u i) a)) ≤ 1 / 2 ^ ℓ i := by
  obtain ⟨f, hf, far, close⟩ := polarizable
  have universal (b : F2) := exists_universal (fun p => ⟨(f p).inputs, (f p).outputs, (f p).circuit b⟩)
    (PTime.polyTime (by have := hf.ptime; ptime)) le
  obtain ⟨m, _, U, -, hU, runs⟩ := universal 0
  obtain ⟨m', _, U', -, hU', runs'⟩ := universal 1
  let D (i x) (ω : F2 × Str (m i) × Str (m' i)) :=
    if ω.1 = 0 then fit (m i + m' i) (U i x ω.2.1) else fit (m i + m' i) (U' i x ω.2.2)
  have padded {C : CircuitPair} {b : F2} {l L : ℕ} (inputs : C.inputs ≤ l) (outputs : C.outputs ≤ l) :
      (law fun x : Str l => fit L (fit l ((C.circuit b).run (fit _ x)))) = (C.output b).map (fit L) := by
    simp only [fit_fit (.inl outputs)]
    exact law_comp (law_fit inputs) fun x => fit L ((C.circuit b).run x)
  have same (i a) (short : codeLength a ≤ u i) : distance (D i (input (u i) a)) = (f (a, ℓ i)).distance := by
    obtain ⟨inputs, outputs, -, run⟩ := runs i a short
    obtain ⟨inputs', outputs', -, run'⟩ := runs' i a short
    rw [CircuitPair.distance,
      ← statDist_map_of_injective _ _ (fit_injective (outputs.trans (Nat.le_add_right _ (m' i)))),
      ← padded inputs outputs, ← padded inputs' outputs']
    exact congrArg₂ statDist ((law_fst fun x => fit _ (U i _ x)).trans (law_congr fun x => congrArg _ (run x)))
      ((law_snd fun x => fit _ (U' i _ x)).trans (law_congr fun x => congrArg _ (run' x)))
  exact ⟨m, m', D, by dsimp only [D]; small, fun i a yes short => same i a short ▸ far a yes _,
    fun i a no short => same i a short ▸ close a no _⟩

end LossyFunctions.Meter
