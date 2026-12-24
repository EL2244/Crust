import LpnObfuscation.ExactStatements
import LpnObfuscation.Lpn.Samples
import Shared.Cryptography.Monotonic
import Shared.Quantum.Circuits.Indist

/-! # Weakening a claim about classical or quantum attackers -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography Shared.Quantum

variable {V : Attackers} {X Y : Type} [Bits X] [Bits Y] {S S' : ℕ} {ε ε' : ℝ}

theorem Attackers.Indist.mono {μ ν : Law X} (h : V.Indist S ε μ ν) (hS : S' ≤ S) (hε : ε ≤ ε') : V.Indist S' ε' μ ν := by
  cases V with
  | classical => exact Cryptography.Indist.mono h hS hε
  | quantum => exact QIndist.mono h hS hε

theorem Attackers.indist_one (V : Attackers) (μ ν : Law X) (S : ℕ) : V.Indist S 1 μ ν := by
  cases V <;> exact fun _ _ => close_one _ _ _

theorem Attackers.CCA.mono {p s c : ℕ} {E : Cryptography.Encryption (Str p) (Str s) F2 (Str c)} (h : V.CCA E S ε)
    (hS : S' ≤ S) (hε : ε ≤ ε') : V.CCA E S' ε' := by
  cases V with
  | classical => exact Cryptography.Encryption.CCA.mono h hS hε
  | quantum => exact fun A size allowed => (h A (size.trans hS) allowed).trans hε

/-- An attacker may ignore some of its input. -/
theorem Attackers.Indist.forget {μ ν : Law X} (h : V.Indist S ε μ ν) {f : X → Y} (e : Idx Y ↪ Idx X)
    (hf : ∀ j x, bit j (f x) = bit (e j) x) : V.Indist S ε (μ.map f) (ν.map f) := by
  cases V with
  | classical => exact fun D hD => h _ (hD.comp_proj fun j => .inl ⟨e j, funext fun x => (hf j x).symm⟩)
  | quantum => exact QIndist.select h f e e.injective fun x j => hf j x

theorem Attackers.LpnHard.mono {D Q Q' L L' : ℕ} {μ : ℝ} (h : V.LpnHard D Q μ L) (hQ : Q' ≤ Q) (hL : L' ≤ L) :
    V.LpnHard D Q' μ L' := by
  let e := Fin.castLEEmb hQ
  let first (s : (Fin Q → Str D) × Str Q) : (Fin Q' → Str D) × Str Q' := (fun i => s.1 (e i), fun i => s.2 (e i))
  have all : V.Indist (2 ^ L) (1 / 2 ^ L) (samples D μ (Fin Q)) (unif _) := lpn_sample_eq (D := D) ▸ h
  let rows (β : Type) : (Σ _ : Fin Q', β) ↪ Σ _ : Fin Q, β := e.sigmaMap fun _ => .refl β
  have fewer := all.forget (f := first) ((rows _).sumMap (rows _)) (by rintro (j | j) s <;> rfl)
  have uniform : (unif _).map first = unif _ := law_pair_unif (law_restrict e.injective) fun _ => law_restrict e.injective
  rw [uniform, samples_restrict e] at fewer
  rw [LpnHard, lpn_sample_eq]
  exact fewer.mono (two_pow_le hL) (inv_two_pow_le hL)

end LpnObfuscation
