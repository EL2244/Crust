import LinearLength.Definitions.Scheme

/-! # The numbered statements of Sections 3 to 5 -/

noncomputable section

namespace LinearLength
open Complexity Filter Finset Fintype Real

/-! ## Multipliers and the rank test -/

/-- **Lemma 3.2 (a).** A word that adds up the unknowns of many edges, with all coefficients `1`, has a large corank. -/
def CorankOfSums : Prop :=
  ∀ (F : Type) [Field F] [CharP F 2] (n k : ℕ) (H : Hypergraph k) (T : LinearCode F H.Edge) (γ σ : ℝ),
    H.HasMultipliers T γ σ → ∀ (C : Finset H.Edge) (z : H.Edge → GF n) (x : H.Unknown → GF n), ∀ S ⊆ C,
      (∀ e ∈ S, z e = ∑ i, x (H.unknown e i)) → #S - σ * H.M ≤ corank T C z

/-- **Lemma 3.2 (b).** If a field element has enough bits, a uniform word has a small corank. -/
def CorankOfUniform : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k : ℕ) (H : Hypergraph k) (T : LinearCode F H.Edge) (γ σ : ℝ),
    H.HasMultipliers T γ σ → ∀ (C : Finset H.Edge), ∀ τ > 0, 2 * logb 2 (card F) ≤ n * γ * τ →
      (unif (H.Edge → GF n)).pr (fun z => τ * H.M ≤ corank T C z) ≤ 1 / card F ^ H.M

/-- **Proposition 3.3,** for `h = 2 ^ j`. It holds for the hypergraphs `H (q, 15, m)` with any distinct directions. -/
def BlocksWithMultipliers : Prop :=
  ∀ j ≥ 2, ∀ θ : Fin 15 ↪ GF (15 * j),
    let h : ℕ := 2 ^ j
    let q := h ^ 15
    let H := blocks θ
    (∀ m, (H m).IsPartite ∧ ∀ v, #((H m).edgesAt v) = q) ∧
    (∀ m ≥ 2, 2 ^ m ≤ (H m).M ∧ (H m).M ≤ q ^ (3 * m + 15)) ∧
    (∃ δ > (0 : ℝ), ∀ᶠ m in atTop, (H m).IsSparse ((H m).M ^ δ)) ∧
    ∃ T : ∀ m, LinearCode (GF (15 * j)) (H m).Edge,
      (∀ m, (H m).HasMultipliers (T m) (1 / q) (60 / h)) ∧ AreExplicit H T

/-! ## The scheme -/

/-- **Lemma 4.1.** If the blocks are sparse, then both lists are expanders. -/
def TriplesExpand : Prop :=
  ∀ (H : Hypergraph 15) (D : ℕ) (R : ℝ), H.IsSparse R → H.DegreeAtMost D →
    IsExpander (Hkey H) (3 * D) R ∧ IsExpander (Hct H) (3 * D) R

/-- **Proposition 4.3, decryption.** The scheme errs with probability `exp (-Ω(M))`. -/
def DecryptionWorks : Prop :=
  ∀ (η : ℝ) (D : ℕ), 0 ≤ η → η < 1 → ∃ a > 0,
    ∀ (F : Type) [Field F] [Fintype F] [CharP F 2] (H : Hypergraph 15) (T : LinearCode F H.Edge), ∀ γ > 0,
      H.IsPartite → H.DegreeAtMost D → H.HasMultipliers T γ (ψ η / 2) →
      ∀ n : ℕ, 8 * logb 2 (card F) / (γ * ψ η) ≤ n → (scheme (GF n) η H T).Correct (exp (-(a * H.M)))

/-- **Proposition 4.3, security.** The reduction adds `O(M)` gates and loses a factor of `3`. The paper has
`ε = 1 / 4`. -/
def WeakSecurity : Prop :=
  ∀ n : ℕ, ∃ c : ℕ, ∀ (F : Type) [Field F] (H : Hypergraph 15) (T : LinearCode F H.Edge) (η : ℝ) (S : ℕ) (ε : ℝ),
    LooksRandom (Hkey H) (nonzero (GF n)) η (S + c * H.M) ε → LooksRandom (Hct H) (nonzero (GF n)) η (S + c * H.M) ε →
      (scheme (GF n) η H T).Hides S (3 * ε)

/-! ## Attacks -/

/-- **Theorem 5.1.** If there are more multipliers than errors, and the local codes have rate below `1 / 3`, then a test
in polynomial time tells noisy equations from random ones. The codes are over `GF f`, and the equations over `GF n`. -/
def LowNoiseTest : Prop :=
  ∀ (f : ℕ) (ρ η γ : ℝ), ρ < 1 / 3 → 0 ≤ η → η < γ → ∃ a > 0, ∀ᶠ n in atTop,
    ∃ accepted : Set (TestInput (GF f) (GF n)), PolyDecidable accepted ∧
    ∀ (M N : ℕ) (triple : Fin M → Fin 3 → Fin N) (distinct : ∀ e, (triple e).Injective)
      (T : Matrix (Fin M) (Fin M) (GF f)) (L : Fin N → Matrix (Fin M) (Fin M) (GF f)),
      let H : Triples := { Edge := Fin M, Unknown := Fin N, unknown := triple, distinct }
      let accepts equations := ⟨M, N, triple, T, L, equations⟩ ∈ accepted
      H.HasLocalCodes (.ofGenerator T) (fun v => .ofGenerator (L v)) γ ρ →
        1 - exp (-(a * M)) ≤ (noisyEquations H (nonzero (GF n)) η).pr accepts ∧
        (randomEquations H (nonzero (GF n))).pr accepts ≤ exp (-(a * M))

/-- **The scheme itself is broken at low noise** (Section 5.1). Circuits of polynomial size tell the encryptions of `0`
and `1` apart with advantage `1 - exp (-Ω(M))`. -/
def SchemeBrokenAtLowNoise : Prop :=
  ∀ η : ℝ, 0 ≤ η → η ≤ 1 / 27 - 1 / 10 ^ 6 → ∀ θ : Directions η, ∀ n ≥ n₀ η, ∃ c : ℕ, ∃ a > 0, ∀ᶠ m in atTop,
    let H := blocks θ m
    ∀ T : LinearCode (GF (logq η)) H.Edge, ¬(scheme (GF n) η H T).Hides (H.M ^ c) (1 - exp (-(a * H.M)))

end LinearLength
