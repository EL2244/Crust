import DecodingToLWE.Attackers.Model

/-! # The rules of indistinguishability, for any kind of attackers

These are the facts that Sections 6.1 and 13.2 use without comment: the triangle inequality, statistical closeness, random
advice, and (One-run), which says that a small Boolean circuit may be applied to both distributions. -/

noncomputable section
namespace DecodingToLWE.Attackers
open Complexity Cryptography
variable {𝒜 : Attackers} {X Y Ω : Type} [Bits X] [Bits Y] {μ ν μ' ν' ρ : Law X} {S S' t : ℕ} {δ δ' η η' : ℝ}

namespace Indist

theorem mono (h : 𝒜.Indist μ ν S δ) (size : S' ≤ S) (le : δ ≤ δ') : 𝒜.Indist μ ν S' δ' :=
  indist_iff.2 fun D hD => (indist_iff.1 h D (hD.mono size)).trans le

/-- The triangle inequality. -/
theorem trans (h : 𝒜.Indist μ ν S δ) (h' : 𝒜.Indist ν ρ S δ') : 𝒜.Indist μ ρ S (δ + δ') :=
  indist_iff.2 fun D hD => (abs_sub_le _ _ _).trans (add_le_add (indist_iff.1 h D hD) (indist_iff.1 h' D hD))

theorem congr (h : 𝒜.Indist μ ν S δ) (left : μ = μ') (right : ν = ν') : 𝒜.Indist μ' ν' S δ := left ▸ right ▸ h

/-- Statistically close laws cannot be told apart. -/
theorem of_close (h : Close δ μ ν) : 𝒜.Indist μ ν S δ := indist_iff.2 fun D _ => h.bind_left D _

theorem refl (μ : Law X) : 𝒜.Indist μ μ S 0 := of_close (.refl μ)

/-- Both laws may be replaced by close ones. -/
theorem close (h : 𝒜.Indist μ ν S δ) (left : Close η μ μ') (right : Close η' ν ν') : 𝒜.Indist μ' ν' S (η + δ + η') :=
  ((of_close left.symm).trans h).trans (of_close right)

/-- **Random advice.** Mixtures of indistinguishable laws are indistinguishable. -/
theorem bind (ρ : Law Ω) {f g : Ω → Law X} (h : ∀ ω, 𝒜.Indist (f ω) (g ω) S δ) : 𝒜.Indist (ρ.bind f) (ρ.bind g) S δ :=
  indist_iff.2 fun D hD => ρ.abs_ex_sub_le_const fun ω => indist_iff.1 (h ω) D hD

/-- **One-run.** A Boolean circuit may be applied to both laws. -/
theorem map (h : 𝒜.Indist μ ν S δ) {f : X → Y} (hf : HasCirc f t) (size : S' + 2000 * (t + len Y) ≤ S) :
    𝒜.Indist (μ.map f) (ν.map f) S' δ :=
  indist_iff.2 fun _ hD => indist_iff.1 h _ (((Computes.of_circ hf).comp hD).mono (by omega))

/-- The case of a map that only moves bits about and writes constants. -/
theorem map_proj (h : 𝒜.Indist μ ν S δ) {f : X → Y} (hf : IsProj f) (size : S' + 2000 * len Y ≤ S) :
    𝒜.Indist (μ.map f) (ν.map f) S' δ := h.map (hf.hasCirc (s := 0)) (by omega)

/-- What no quantum circuit can distinguish, no Boolean circuit can. -/
theorem classical (h : 𝒜.Indist μ ν (1200 * (S + 1)) δ) : μ ≈[S, δ] ν := fun _ hD =>
  indist_iff.1 h _ ((Computes.of_circ hD).mono (by rw [len_F2]))

end Indist

/-- The errors of noisy equations may be replaced by statistically close ones. -/
theorem DecisionHard.close_errors {R ι κ : Type} [Semiring R] [Finite R] [Bits R] [Finite ι] [Fintype κ]
    {matrix : Law (Matrix ι κ R)} {secret : Law (κ → R)} {χ χ' : Law (ι → R)} (h : 𝒜.DecisionHard ⟨matrix, secret, χ⟩ S δ)
    (close : Close η χ χ') : 𝒜.DecisionHard ⟨matrix, secret, χ'⟩ S (η + δ) :=
  Indist.trans (.of_close (Close.bind matrix fun A => Close.bind secret fun x => close.symm.map fun e => (A, A.mulVec x + e))) h

theorem Unpredictable.mono {μ : Law (X × Y)} (h : 𝒜.Unpredictable μ S δ) (size : S' ≤ S) (le : δ ≤ δ') :
    𝒜.Unpredictable μ S' δ' :=
  match 𝒜, h with
  | .classical, h => fun A hA => (h A (hA.mono size)).trans le
  | .quantum G gates advice, h => fun A hA => (h A (Computes.mono (𝒜 := quantum G gates advice) hA size)).trans le

/-- What no quantum circuit can find, no Boolean circuit can. -/
theorem Unpredictable.classical {μ : Law (X × Y)} (h : 𝒜.Unpredictable μ (1200 * (S + len Y)) δ) :
    Cryptography.Unpredictable μ S δ := fun _ hA => h.success_le (.of_circ hA)

end DecodingToLWE.Attackers
