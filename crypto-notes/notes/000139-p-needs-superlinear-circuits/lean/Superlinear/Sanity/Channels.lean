import Superlinear.Definitions.Channels
import Shared.Probability.Expectation
import Shared.Quantum.Mixed.Channels
import Shared.Quantum.Circuits.Wires

/-! # Tests of the circuits with mixed states

`onQubits` and `inputDensity` are defined entry by entry. They are the tensor products that their comments say they are.
And `HasChannelCirc` leaves no circuit out, because every circuit has an output distribution. -/

noncomputable section
namespace Superlinear.Sanity
open Complexity Shared.Quantum Matrix Function
open scoped Kronecker ComplexOrder
variable {ι κ : Type} {k : ℕ}

open Classical in
/-- The register consists of the qubits `w` and the others. -/
def split (w : κ ↪ ι) : (ι → Bool) ≃ (κ → Bool) × ({i // i ∉ Set.range w} → Bool) :=
  (Equiv.piEquivPiSubtypeProd (· ∈ Set.range w) fun _ => Bool).trans <|
    ((Equiv.ofInjective w w.injective).symm.arrowCongr (.refl Bool)).prodCongr (.refl _)

/-- `onQubits w Φ` is the library's `Φ ⊗ id`, once the register is split. -/
theorem onQubits_eq_tensor (w : κ ↪ ι) (Φ : Op (κ → Bool) → Op (κ → Bool)) (ρ : Op (ι → Bool)) :
    onQubits w Φ ρ = (onLeft Φ (ρ.submatrix (split w).symm (split w).symm)).submatrix (split w) (split w) := by
  have join (u) (y : ι → Bool) : (split w).symm (u, (split w y).2) = extend w u y :=
    (split w).symm_apply_eq.2
      (Prod.ext (overwrite_comp w u y).symm (funext fun i => (overwrite_of_notMem w u y i.2).symm))
  ext y z
  simp only [onQubits, onLeft, of_apply, submatrix_apply, join]
  rfl

variable [Fintype ι] [DecidableEq ι]

theorem inputDensity_eq_tensor (x : ι → Bool) (advice : Op (κ → Bool)) :
    inputDensity x advice = (ketbra (ket x) (ket x) ⊗ₖ advice).submatrix (Equiv.sumArrowEquivProdArrow ι κ Bool)
      (Equiv.sumArrowEquivProdArrow ι κ Bool) := by
  ext y z
  simp only [inputDensity, of_apply, submatrix_apply, kroneckerMap_apply, ketbra_def, Complex.star_def, star_ket_apply]
  congr!

/-- A gate is a channel on the whole register. -/
theorem isChannel_gate {gate} (h : IsChannelOn (ι := ι) k gate) : IsChannel gate := by
  classical
  obtain ⟨m, -, w, Φ, channel, rfl⟩ := h
  exact ((isChannel_submatrix (split w)).comp (channel.onLeft.comp (isChannel_submatrix (split w).symm))).congr
    fun ρ => (onQubits_eq_tensor w Φ ρ).symm

theorem isDensity_after (gates : List (Op (ι → Bool) → Op (ι → Bool))) (small : ∀ gate ∈ gates, IsChannelOn k gate) {ρ}
    (density : IsDensity ρ) : IsDensity (gates.foldl (fun ρ gate => gate ρ) ρ) := by
  induction gates generalizing ρ with
  | nil => exact density
  | cons gate gates ih =>
    exact ih (fun later mem => small later (List.mem_cons_of_mem _ mem))
      ((isChannel_gate (small gate List.mem_cons_self)).isDensity density)

/-- Every circuit has an output distribution, provided that every pattern of output bits stands for a value. -/
theorem every_circuit_counts {α β : Type} [Bits α] [Bits β] (onto : Surjective (bitsOf : β → _)) {a : ℕ}
    {advice : Op (Fin a → Bool)} (density : IsDensity advice)
    (gates : List (Op (Idx α ⊕ Fin a → Bool) → Op (Idx α ⊕ Fin a → Bool))) (small : ∀ gate ∈ gates, IsChannelOn k gate)
    (output : Idx β → Idx α ⊕ Fin a) [DecidableEq (Idx α)] :
    letI := Fintype.ofFinite (Idx α)
    ∃ f : α → Law β, ∀ (x : α) (E : (Idx β → Bool) → Prop), (f x).pr (fun y => E (bitsOf y)) =
      expectation (proj fun z => E (z ∘ output))
        (gates.foldl (fun ρ gate => gate ρ) (inputDensity (bitsOf x) advice)) := by
  classical
  letI := Fintype.ofFinite (Idx α)
  choose decode decodes using onto
  let final (x : α) : Op (Idx α ⊕ Fin a → Bool) := gates.foldl (fun ρ gate => gate ρ) (inputDensity (bitsOf x) advice)
  have state (x : α) : IsDensity (final x) := isDensity_after gates small <| by
    rw [inputDensity_eq_tensor]
    exact ((isState_ket _).isDensity.kronecker density).submatrix _
  -- The probabilities are the diagonal entries of the final state.
  let outcome (x : α) : Law (Idx α ⊕ Fin a → Bool) := .ofMass (fun z => (final x z z).re)
    (fun _ => (Complex.nonneg_iff.1 (state x).posSemidef.diag_nonneg).1)
    ((Complex.re_sum _ _).symm.trans (state x).re_trace)
  refine ⟨fun x => (outcome x).map fun z => decode (z ∘ output), fun x E => ?_⟩
  rw [expectation_proj, Law.pr_map, Law.pr_eq, Law.ex_ofMass]
  simp [decodes, final]

end Superlinear.Sanity
