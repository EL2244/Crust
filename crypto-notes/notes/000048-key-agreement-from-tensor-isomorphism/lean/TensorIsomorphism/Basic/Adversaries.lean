import Shared.Cryptography.Monotonic
import Shared.Quantum.Circuits.Indist
import TensorIsomorphism.Definitions.Conventions

/-!
# Rules that hold for classical and quantum adversaries alike

All that the proofs use about an adversary is that it can be run on the output of a Boolean circuit.
-/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography Shared.Quantum

variable {X Y Ω : Type} [Bits X] [Bits Y] {𝒜 : Adversaries} {S S' t : ℕ} {ε δ : ℝ} {μ ν π : Law X} {D : X → Law F2}

namespace Adversaries

/-- An adversary of size `S` computes the randomized test `D`. -/
def Computes (𝒜 : Adversaries) (D : X → Law F2) (S : ℕ) : Prop :=
  match 𝒜 with
  | .classical => ∃ d : X → F2, HasCirc d S ∧ D = fun x => .pure (d x)
  | .quantum gates _ advice => HasQCirc gates advice D S

theorem cannotTell_iff : μ ≈[𝒜, S, ε] ν ↔ ∀ D, 𝒜.Computes D S → advantage D μ ν ≤ ε := by
  cases 𝒜
  · exact ⟨by rintro h _ ⟨d, hd, rfl⟩; exact h d hd, fun h d hd => h _ ⟨d, hd, rfl⟩⟩
  · exact Iff.rfl

theorem cost_le (𝒜 : Adversaries) (gates outputs : ℕ) : 𝒜.cost gates outputs ≤ 9 * gates + 4 * outputs := by
  cases 𝒜 <;> simp only [cost] <;> omega

theorem Computes.mono (h : 𝒜.Computes D S) (le : S ≤ S') : 𝒜.Computes D S' := by
  cases 𝒜
  · obtain ⟨d, hd, rfl⟩ := h
    exact ⟨d, hd.mono le, rfl⟩
  · exact HasQCirc.mono h le

/-- An adversary can be run on the output of a Boolean circuit. -/
theorem Computes.comp (h : 𝒜.Computes D S) {f : Y → X} (hf : HasCirc f t) :
    𝒜.Computes (fun y => D (f y)) (S + 𝒜.cost t (len X)) := by
  cases 𝒜 with
  | classical =>
    obtain ⟨d, hd, rfl⟩ := h
    exact ⟨_, (hd.comp hf).mono (by simp only [cost]; omega), rfl⟩
  | quantum gates universal advice => exact (HasQCirc.comp universal h hf).mono (by simp only [cost]; omega)

/-- It can also add a bit that a Boolean circuit computes to its own output. -/
theorem Computes.add (h : 𝒜.Computes D S) {b : X → F2} (hb : HasCirc b t) :
    𝒜.Computes (fun x => (D x).map (b x + ·)) (S + 𝒜.cost (t + 1) (len X + 1)) := by
  cases 𝒜 with
  | classical =>
    obtain ⟨d, hd, rfl⟩ := h
    exact ⟨_, (HasCirc.op (· + ·) hb hd).mono (by simp only [cost]; omega), rfl⟩
  | quantum gates universal advice =>
    have sum := HasCirc.op (t := 0) (· + ·) (hb.comp_proj (IsProj.id (α := X × F2)).fst) IsProj.id.snd.hasCirc
    exact (HasQCirc.bind_withInput universal h (sum.hasQCirc universal)).mono (by simp only [cost, len_F2]; omega)

namespace CannotTell

theorem of_close (h : Close ε μ ν) : μ ≈[𝒜, S, ε] ν := cannotTell_iff.2 fun D _ => h.bind_left D _

theorem mono (h : μ ≈[𝒜, S, ε] ν) (hS : S' ≤ S) (hε : ε ≤ δ) : μ ≈[𝒜, S', δ] ν :=
  cannotTell_iff.2 fun D hD => (cannotTell_iff.1 h D (hD.mono hS)).trans hε

protected theorem symm (h : μ ≈[𝒜, S, ε] ν) : ν ≈[𝒜, S, ε] μ :=
  cannotTell_iff.2 fun D hD => (abs_sub_comm _ _).trans_le (cannotTell_iff.1 h D hD)

protected theorem trans (h : μ ≈[𝒜, S, ε] ν) (h' : ν ≈[𝒜, S, δ] π) : μ ≈[𝒜, S, ε + δ] π :=
  cannotTell_iff.2 fun D hD =>
    (abs_sub_le _ _ _).trans (add_le_add (cannotTell_iff.1 h D hD) (cannotTell_iff.1 h' D hD))

protected theorem bind (ω : Law Ω) {f g : Ω → Law X} (h : ∀ a, f a ≈[𝒜, S, ε] g a) : ω.bind f ≈[𝒜, S, ε] ω.bind g :=
  cannotTell_iff.2 fun D hD => ω.abs_ex_sub_le_const fun a => cannotTell_iff.1 (h a) D hD

protected theorem map (h : μ ≈[𝒜, S, ε] ν) {f : X → Y} (hf : HasCirc f t) (le : S' + (9 * t + 4 * len Y) ≤ S) :
    μ.map f ≈[𝒜, S', ε] ν.map f :=
  cannotTell_iff.2 fun D hD =>
    cannotTell_iff.1 h (fun x => D (f x)) ((hD.comp hf).mono (by have := 𝒜.cost_le t (len Y); omega))

/-- Every kind of adversary includes the Boolean circuits. -/
theorem indist (h : μ ≈[𝒜, S, ε] ν) (le : 9 * S' + 2 ≤ S) : Indist S' ε μ ν := by
  cases 𝒜 with
  | classical => exact Indist.mono h (by omega) le_rfl
  | quantum gates universal advice => exact QIndist.indist universal h le

theorem nonneg (h : μ ≈[𝒜, S, ε] ν) (le : 2 ≤ S) : 0 ≤ ε := (h.indist (S' := 0) le).nonneg

end CannotTell
end Adversaries

theorem monotonic_cannotTell {X : ℕ → Type} [∀ n, Bits (X n)] {μ ν : ∀ n, Law (X n)} :
    Monotonic fun n S ε => μ n ≈[𝒜, S, ε] ν n :=
  fun _ _ _ _ _ h => h.mono

theorem KeyAgreement.mono {R R' : ℕ → ℕ} (h : KeyAgreement 𝒜 R) (le : ∀ n, R n ≤ R' n) : KeyAgreement 𝒜 R' :=
  let ⟨a, b, m, P, efficient, few, secure⟩ := h
  ⟨a, b, m, P, efficient, fun n => (few n).trans (le n), secure⟩

end TensorIsomorphism
