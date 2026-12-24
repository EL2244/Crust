import LpnToLwe.Basic.Instances

/-!
# Hard systems with small errors

What the reduction of Section 10 delivers, and what Section 11 turns into LWE. The matrix is uniform, but the secret
has an arbitrary distribution. The error has two parts: that of the pads, whose entries may be correlated, and that of
the gates, whose entries are independent but may be larger.
-/

noncomputable section
namespace LpnToLwe
open Filter Real

/-- There is a pseudorandom system with a uniform matrix, at most `L` unknowns, and the error `e' + e''`. Here `e'`
has noise level `η`, and `e''` has independent entries from a law `χ` in which bits are counted at most `j` times. -/
def HasSmallErrors (Q : ℕ) [NeZero Q] (ι : Type) [Fintype ι] (S : ℕ) (ε : ℝ) (L j : ℕ) (η : ℝ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (ρ : Law ((κ → ZMod Q) × (ι → ZMod Q))) (e' : Law (ι → ZMod Q)) (χ : Law (ZMod Q)),
    Fintype.card κ ≤ L ∧ system ρ ≋[S, ε] unif _ ∧ ρ.map Prod.snd = e' + χ.iid ι ∧ NoiseLevel η e' ∧ SmallError j η χ

/-- **The hypothesis of Proposition 11.1.** For every polynomial number of equations there is such a system with fewer
than `n` unknowns, noise level `n ^ (-α)`, and `j` below any given multiple of `√(log n)`. -/
def SmallErrorsAreHard (Q : ℕ → ℕ) [∀ n, NeZero (Q n)] : Prop :=
  ∃ α : ℝ, 0 < α ∧ ∀ δ : ℝ, 0 < δ → ∀ c : ℕ, ∀ᶠ n : ℕ in atTop, ∃ j : ℕ, j ≤ δ * √(logb 2 n) ∧
    HasSmallErrors (Q n) (Fin (n ^ c)) (n ^ c) (1 / (n : ℝ) ^ c) (n - 1) j ((n : ℝ) ^ (-α))

/-- The hypothesis holds for every power of two up to the bound, and these moduli are at most `n`. -/
def SmallErrorsAreHardUpTo (bound : ℕ → ℝ) : Prop := ∀ J : ℕ → ℕ, (∀ᶠ n in atTop, 2 ^ J n ≤ bound n) →
  SmallErrorsAreHard (fun n => 2 ^ J n) ∧ ∀ᶠ n in atTop, 2 ^ J n ≤ n

theorem HasSmallErrors.mono {Q S S' L j : ℕ} [NeZero Q] {ι : Type} [Fintype ι] {ε ε' η : ℝ}
    (h : HasSmallErrors Q ι S ε L j η) (hS : S' ≤ S) (hε : ε ≤ ε') : HasSmallErrors Q ι S' ε' L j η :=
  let ⟨κ, _, ρ, e', χ, length, hard, errors⟩ := h
  ⟨κ, _, ρ, e', χ, length, hard.mono hS hε, errors⟩

/-- The case `e'' = 0`. -/
theorem HasHardSystem.hasSmallErrors {Q S L : ℕ} [NeZero Q] {ι : Type} [Fintype ι] {ε η : ℝ} {γ : ℕ∞}
    (h : HasHardSystem Q ι S ε L η γ) (hη : 0 ≤ η) : HasSmallErrors Q ι S ε L 0 η := by
  obtain ⟨κ, _, ρ, length, hard, noise, -⟩ := h
  have zero : (0 : Law (ZMod Q)).iid ι = 0 := map_zero (iidHom ι)
  exact ⟨κ, _, ρ, _, 0, length, hard, by rw [zero, add_zero], noise, SmallError.zero.mono hη⟩

end LpnToLwe
