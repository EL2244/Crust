import QuantumEvenMansour.Basic.Computable

/-! # What the hybrid argument for two segments needs

The swap rounds of each segment are a set `R` of 2s + 1 rounds. -/

noncomputable section
namespace QuantumEvenMansour
open Equiv Finset Matrix
open Fintype (card)
open scoped BigOperators
variable {X Key : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Key] {ℓ : ℕ}

/-- The amplitude `f`, which is about to query the point `x`, has seen the paths around `x` in `s` other swap rounds with
weight at most `p`. The sum of these weights over all amplitudes is the paper's Inf. -/
def InfluenceAtMost (k : Key → Bool → ℕ → X) (R : Finset (Fin ℓ)) (s : ℕ) (f : Key → (Bool × Fin ℓ → Perm X) → ℝ)
    (x : Point (Bool × Fin ℓ) X) (p : ℝ) : Prop :=
  0 ≤ p ∧ (x.1.2 ∈ R → ∀ U : Finset X, #U ≤ 4 →
    ∑ A ∈ (R.erase x.1.2).powersetCard s, 𝔼 K : Key, 𝔼 other : Fin ℓ → Perm X,
      influence (k K x.1.1) (fun own => f K (join x.1.1 own other)) (x.1.2, x.2) A U ≤ #U / card X * p)

/-- A class of key-dependent states that follows any attacker through `q` queries, with an error of `ε` for each, and whose
members have influence at most `γ`. -/
structure Approximation (k : Key → Bool → ℕ → X) (R : Finset (Fin ℓ)) (s q : ℕ) (ε γ : ℝ) : Type 1 where
  /-- The members after `t` queries. -/
  Mem : (t : ℕ) → {ι : Type} → [Fintype ι] → (Key → (Bool × Fin ℓ → Perm X) → ι → ℝ) → Prop
  start : ∀ t {ι : Type} [Fintype ι] (v : ι → ℝ), sqLen v ≤ 1 → Mem t fun _ _ => v
  map : ∀ {t} {ι κ : Type} [Fintype ι] [Fintype κ] {f} (M : Matrix κ ι ℝ),
    IsContraction M → Mem t f → Mem t fun K P => M *ᵥ f K P
  query : ∀ {t} {ι : Type} [Fintype ι] {f} (x) (φ : ι → X → ℝ), t < q → (∀ i y, |φ i y| ≤ 1) → Mem t f →
    ∃ f', Mem (t + 1) f' ∧ √(𝔼 K : Key, 𝔼 P : Bool × Fin ℓ → Perm X, sqLen (f' K P - query x φ (f K) P)) ≤ ε
  influence : ∀ {t} {ι : Type} [Fintype ι] {f} (x : ι → Point (Bool × Fin ℓ) X), t < q → Mem t f →
    ∃ p : ι → ℝ, ∑ i, p i ≤ γ ∧ ∀ i, InfluenceAtMost k R s (fun K P => f K P i) (x i) (p i)

end QuantumEvenMansour
