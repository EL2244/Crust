import Shared.Cryptography.Monotonic
import Shared.Cryptography.Noise.Circuits
import Shared.Cryptography.Noise.UniformMatrices

/-! # Noisy linear equations: first properties -/

noncomputable section
namespace Cryptography
open Complexity Matrix

variable {R ι κ Ω : Type} [Ring R] [Fintype κ] {S S' : ℕ} {ε ε' α β γ : ℝ}

namespace NoisyEquations
variable {P P' : NoisyEquations R ι κ}

theorem sample_eq (P : NoisyEquations R ι κ) :
    P.sample = P.matrix.bind fun A => P.secret.bind fun s => P.error.map fun e => (A, A *ᵥ s + e) := rfl

theorem ex_sample (P : NoisyEquations R ι κ) (φ : _ → ℝ) :
    P.sample.ex φ = P.matrix.ex fun A => P.secret.ex fun s => P.error.ex fun e => φ (A, A *ᵥ s + e) := rfl

theorem ex_planted (P : NoisyEquations R ι κ) (φ : _ → ℝ) :
    P.planted.ex φ = P.matrix.ex fun A => P.secret.ex fun s => P.error.ex fun e => φ ((A, A *ᵥ s + e), s) := rfl

@[simp] theorem sample_map_fst (P : NoisyEquations R ι κ) : P.sample.map Prod.fst = P.matrix := by simp [sample_eq]

theorem close_planted (hA : Close α P.matrix P'.matrix) (hs : Close β P.secret P'.secret) (he : Close γ P.error P'.error) :
    Close (α + (β + γ)) P.planted P'.planted :=
  hA.bind_bind fun _ => hs.bind_bind fun _ => he.map _

/-- A mixture of error laws gives a mixture of instances. -/
theorem planted_mix (P : NoisyEquations R ι κ) (ρ : Law Ω) (χ : Ω → Law (ι → R)) :
    planted { P with error := ρ.bind χ } = ρ.bind fun ω => planted { P with error := χ ω } :=
  Law.ext' fun φ => by simp only [ex_planted, Law.ex_bind, Law.ex_comm _ ρ]

variable [Fintype ι] [Bits R]

theorem SearchHard.of_close (h : P.SearchHard S ε) (hA : Close α P.matrix P'.matrix) (hs : Close β P.secret P'.secret)
    (he : Close γ P.error P'.error) : P'.SearchHard S (ε + (α + (β + γ))) :=
  fun D hD => ((close_planted hA hs he).symm.pr_le _).trans (add_le_add (h D hD) le_rfl)

theorem SearchHard.mix (ρ : Law Ω) {χ : Ω → Law (ι → R)} {δ : Ω → ℝ}
    (h : ∀ ω, SearchHard { P with error := χ ω } S (δ ω)) : SearchHard { P with error := ρ.bind χ } S (ρ.ex δ) := by
  rw [SearchHard, planted_mix]
  exact fun D hD => ρ.ex_mono fun ω => h ω D hD

/-- Search stays hard under an error law that makes no event more than `C` times as likely. -/
theorem SearchHard.of_error_le (h : P.SearchHard S ε) {χ : Law (ι → R)} {C : ℝ} (hC : 0 ≤ C)
    (le : ∀ E, χ.pr E ≤ C * P.error.pr E) : SearchHard { P with error := χ } S (C * ε) := fun D hD => by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h D hD) hC)
  simp only [planted, Law.pr_bind, Law.pr_map, ← Law.ex_const_mul]
  exact Law.ex_mono _ fun A => Law.ex_mono _ fun s => le _

variable [Finite R]

theorem decisionHard_iff_pseudorandomGiven : P.DecisionHard S ε ↔ PseudorandomGiven P.sample S ε := by
  rw [PseudorandomGiven, sample_map_fst, DecisionHard]

theorem DecisionHard.of_close (h : P.DecisionHard S ε) (hA : Close α P.matrix P'.matrix) (hs : Close β P.secret P'.secret)
    (he : Close γ P.error P'.error) : P'.DecisionHard S (ε + (2 * α + β + γ)) :=
  ((((close_planted hA hs he).map Prod.fst).symm.indist.trans h).trans (hA.prod (.refl _)).indist).mono le_rfl
    (by linarith)

end NoisyEquations

/-! ## A uniform matrix -/

variable [Fintype ι] [Finite R]

/-- A uniform matrix, a uniform secret and independent errors. LPN and LWE are the cases of bits and of residues. -/
def iidEquations (ι κ : Type) [Fintype ι] [Fintype κ] (χ : Law R) : NoisyEquations R ι κ := ⟨unif _, unif _, χ.iid ι⟩

theorem lpn_eq (k m : ℕ) (η : ℝ) : lpn k m η = iidEquations (Fin m) (Fin k) (bernoulliBit η) := rfl

theorem lwe_eq (q : ℕ) [NeZero q] (k m : ℕ) (χ : Law (ZMod q)) : lwe q k m χ = iidEquations (Fin m) (Fin k) χ := rfl

/-- Syndrome decoding is the case in which the error takes the place of the secret and nothing is added. -/
theorem syndromeDecoding_eq {n : ℕ} (r : ℕ) (χ : Law (Str n)) :
    syndromeDecoding r χ = NoisyEquations.planted ⟨unif _, χ, .pure 0⟩ :=
  Law.ext' fun φ => by simp [NoisyEquations.ex_planted, syndromeDecoding]

/-- The pair `(A, A s + e)` for a uniform matrix `A`, when the secret and the error have any joint law. -/
def noisySample (ρ : Law Ω) (s : Ω → κ → R) (e : Ω → ι → R) : Law (Matrix ι κ R × (ι → R)) :=
  ρ.bind fun ω => law fun A : Matrix ι κ R => (A, A *ᵥ s ω + e ω)

theorem NoisyEquations.sample_eq_noisySample (σ : Law (κ → R)) (χ : Law (ι → R)) :
    sample ⟨unif _, σ, χ⟩ = noisySample (σ.prod χ) Prod.fst Prod.snd :=
  (unif (Matrix ι κ R)).bind_comm (σ.prod χ) fun A p => .pure (A, A *ᵥ p.1 + p.2)

theorem syndromeDecoding_map_fst {n : ℕ} (r : ℕ) (χ : Law (Str n)) :
    (syndromeDecoding r χ).map Prod.fst = noisySample χ id fun _ => 0 := by
  rw [syndromeDecoding_eq]
  exact NoisyEquations.sample_eq_noisySample χ (.pure 0)

theorem NoisyEquations.decisionHard_iff_noisySample [Bits R] {σ : Law (κ → R)} {χ : Law (ι → R)} :
    DecisionHard ⟨unif _, σ, χ⟩ S ε ↔ noisySample (σ.prod χ) Prod.fst Prod.snd ≈[S, ε] unif _ := by
  rw [DecisionHard, sample_eq_noisySample, unif_prod_unif]

end Cryptography
