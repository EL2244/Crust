import LpnObfuscation.Lpn.LooksUniform
import Shared.Cryptography.Noise.Basic

/-! # LPN samples (Definition 7.2) -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography

/-- LPN with a secret of `D` bits, `Q` samples and the noise rate `μ` is hard at level `L`. -/
def LpnHardWith (G : GateSet) (D Q : ℕ) (μ : ℝ) (L : ℕ) : Prop := LooksUniform G L (lpn D Q μ).sample

/-- The rate `μ` is at most 1/2, and its bias `1 - 2 μ` is at least `1 / √k`. -/
structure Biased (μ : ℝ) (k : ℕ) : Prop where
  nonneg : 0 ≤ μ
  le_half : μ ≤ 1 / 2
  bias : 1 ≤ k * (1 - 2 * μ) ^ 2

variable {G : GateSet} {D Q Q' L L' : ℕ} {μ : ℝ}

/-- The noisy answer to the equation `a`. -/
def answer (μ : ℝ) (σ a : Str D) : Law F2 := (bernoulliBit μ).map (a ⬝ᵥ σ + ·)

/-- The noisy answers to a list of equations, under one uniform secret. -/
def answers (μ : ℝ) {ι : Type} [Finite ι] (a : ι → Str D) : Law (ι → F2) :=
  (unif (Str D)).bind fun σ => Law.pi fun i => answer μ σ (a i)

/-- Uniform equations, indexed by `ι`, together with their answers. -/
def samples (D : ℕ) (μ : ℝ) (ι : Type) [Finite ι] : Law ((ι → Str D) × (ι → F2)) :=
  (unif (ι → Str D)).bind fun a => (answers μ a).map (a, ·)

theorem lpn_sample_eq : (lpn D Q μ).sample = samples D μ (Fin Q) := by
  simp only [samples, answers, answer, Law.pi_map]
  rfl

theorem samples_restrict {ι κ : Type} [Finite ι] [Finite κ] (e : ι ↪ κ) :
    ((samples D μ κ).map fun s => (fun i => s.1 (e i), fun i => s.2 (e i))) = samples D μ ι := by
  have fewer (a : κ → Str D) : answers μ (fun i => a (e i)) = (answers μ a).map fun y i => y (e i) := by
    simp only [answers, Law.bind_map, Law.pi_map_comp _ e.injective]
  rw [samples, samples, ← law_restrict e.injective, law_bind]
  simp only [fewer, Law.bind_map, Law.map_map]

namespace LpnHardWith

theorem samples (h : LpnHardWith G D Q μ L) (ι : Type) [Fintype ι] (few : Fintype.card ι ≤ Q) :
    LooksUniform G L (samples D μ ι) := by
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin Q) := Function.Embedding.nonempty_of_card_le (by simpa using few)
  have all : LooksUniform G L (LpnObfuscation.samples D μ (Fin Q)) := lpn_sample_eq (D := D) ▸ h
  rw [← samples_restrict e]
  exact all.map (by fun_prop) (law_pair_unif (law_restrict e.injective) fun _ => law_restrict e.injective)

theorem mono (h : LpnHardWith G D Q μ L) (hQ : Q' ≤ Q) (hL : L' ≤ L) : LpnHardWith G D Q' μ L' := by
  rw [LpnHardWith, lpn_sample_eq]
  exact (h.samples (Fin Q') (by simpa using hQ)).mono hL

end LpnHardWith
end LpnObfuscation
