import TwoWeak.Circuits.Substitution
import Shared.Complexity.Circuit.Bool
import Shared.Quantum.Circuits.Phases

/-!
# Composing standard oracles

To answer a standard query to `f ∘ h`, compute `h` into fresh qubits, query `f` there, and erase the value of `h`.
-/

noncomputable section
namespace TwoWeak.Access
open Function Matrix Shared.Quantum
open Complexity (HasCirc)
open Fintype (card)
variable {Name G ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  {A : Access Name G} {δ : ℝ} {s s' q q' : ℕ}

/-- With `s` gates and ancillas and `q` queries to `g`, a circuit answers a standard query to the function `f g`. -/
structure Computes (A : Access Name G) (δ : ℝ) (f : G → (ι → Bool) → κ → Bool) (s q : ℕ) : Prop where
  realizes : A.Realizes δ (fun g => xorOracle (f g)) s q

theorem computes_iff {a b : ℕ} {f : G → Block a → Block b} :
    A.Computes δ f s q ↔ A.Realizes δ (fun g => onQubits (standardOracle (f g))) s q := by
  simp only [onQubits_standardOracle]
  exact ⟨fun h => h.realizes.onWires _,
    fun h => ⟨(h.onWires finSumFinEquiv.symm.toEmbedding).congr fun _ => onWires_symm_onWires _ _⟩⟩

namespace Computes

theorem mono {f : G → (ι → Bool) → κ → Bool} (h : A.Computes δ f s q) (size : s ≤ s') (few : q ≤ q') : A.Computes δ f s' q' :=
  ⟨h.realizes.mono size few⟩

theorem of_hasCirc {f : (ι → Bool) → κ → Bool} (h : HasCirc f s) : A.Computes δ (fun _ => f) (153 * s + 19 * card κ) 0 :=
  ⟨(Realizes.const ((implementable_xorOracle toffoliHadamard_subset_standardGates h).translate
    expresses_standardGates_gatesOn_two)).mono (by omega) le_rfl⟩

/-- Some of the input qubits are ignored. -/
theorem restrict {f : G → (μ → Bool) → κ → Bool} (h : A.Computes δ f s q) (w : μ ↪ ι) :
    A.Computes δ (fun g x => f g (x ∘ w)) s q := by
  refine ⟨(h.realizes.onWires (w.sumMap (.refl κ))).congr fun g => ?_⟩
  refine (onWires_basisMap _ _).trans (congrArg basisMap (funext fun z => ((eq_overwrite_iff ..).2 ⟨?_, ?_⟩).symm))
  · rintro (i | k) out
    exacts [rfl, (out ⟨.inr k, rfl⟩).elim]
  · ext (_ | _) <;> rfl

/-- Compute `h`, use its value beside the input, and erase it. -/
theorem share {h : G → (ι → Bool) → μ → Bool} {f : G → (ι ⊕ μ → Bool) → κ → Bool} (inner : A.Computes δ h s q)
    (outer : A.Computes δ f s' q') : A.Computes δ (fun g x => f g (Sum.elim x (h g x))) (s' + (2 * s + card μ)) (q' + 2 * q) := by
  let swap : (ι ⊕ μ) ⊕ κ ↪ (ι ⊕ κ) ⊕ μ :=
    ⟨Sum.elim (Sum.map .inl id) (.inl ∘ .inr), by rintro ((_ | _) | _) ((_ | _) | _) <;> simp⟩
  have compute := (inner.restrict (.inl : ι ↪ ι ⊕ κ)).realizes
  have use (g : G) (x : ι → Bool) (y : κ → Bool) (v : μ → Bool) :
      onWires swap (xorOracle (f g)) *ᵥ ket (Sum.elim (Sum.elim x y) v) =
        ket (Sum.elim (Sum.elim x fun k => xor (y k) (f g (Sum.elim x v) k)) v) := by
    have swapped (y : κ → Bool) : Sum.elim (Sum.elim x y) v ∘ swap = Sum.elim (Sum.elim x v) y := by ext ((_ | _) | _) <;> rfl
    rw [xorOracle, onWires_basisMap, basisMap_mulVec_ket, swapped]
    refine congrArg ket ((eq_overwrite_iff ..).2 ⟨?_, swapped _⟩).symm
    rintro ((_ | k) | _) out
    exacts [rfl, (out ⟨.inr k, rfl⟩).elim, rfl]
  refine ⟨(((compute.mul (outer.realizes.onWires swap)).mul compute).hide le_rfl (fun _ => isUnitary_xorOracle _)
    fun g => (Approximates.of_implements (implements_basisMap fun z => ?_)).mono (by positivity)).mono (by omega) (by omega)⟩
  have input (x : ι → Bool) (y : κ → Bool) : Sum.elim x y ∘ (.inl : ι ↪ ι ⊕ κ) = x := rfl
  rw [← Sum.elim_comp_inl_inr z]
  simp only [← mulVec_mulVec, xorOracle_mulVec_ket, use, input, Bool.false_xor, Bool.xor_self]
  rfl

theorem comp {f : G → (μ → Bool) → κ → Bool} {h : G → (ι → Bool) → μ → Bool} (outer : A.Computes δ f s' q')
    (inner : A.Computes δ h s q) : A.Computes δ (fun g x => f g (h g x)) (s' + (2 * s + card μ)) (q' + 2 * q) :=
  inner.share (f := fun g z => f g (z ∘ .inr)) (outer.restrict (.inr : μ ↪ ι ⊕ μ))

end Computes

end TwoWeak.Access
