import Shared.Algebra.MvPolynomial.Multiplicity
import Tanner.Hypergraph
import Tanner.Series.Excess
import Tanner.Series.Jets

/-!
# Taylor expansions on a hypergraph

On the grid `F ^ s`, a polynomial has a Taylor series at every point, and a step by `t` in direction `i` substitutes
`xᵢ + t` for `xᵢ` in it. A *Taylor expansion* on a hypergraph imitates this. It has a power series at every edge, and
to any precision, the series around a vertex are the translates of one polynomial of bounded excess.

The bounds on the rate and on the distance both rest on one fact about the hypergraph: that every function on it is the
constant term of a Taylor expansion.
-/

namespace Tanner
open Finset
open MvPolynomial (taylor taylor_C)

variable {F Ω Ω' : Type} [Field F] {s : ℕ}

/-- `ψ` is a Taylor expansion on `H`, with excess at most `D` in every variable. Here `taylor τ p` is `p (x + τ)`. -/
def IsTaylor (H : Hypergraph F s Ω) (b : Fin s → Fin s → ℕ) (D : ℕ) (ψ : Ω → MvPowerSeries (Fin s) F) : Prop :=
  ∀ i ω P, ∃ p, HasExcess b i D p ∧ ∀ t, jet P (ψ (H.line i ω t)) = jet P (toSeries (taylor (Pi.single i t) p))

/-- `φ` is the constant term of a Taylor expansion. The excess `D` may be enormous, but the slopes `b` are fixed. -/
def HasTaylor (H : Hypergraph F s Ω) (b : Fin s → Fin s → ℕ) (φ : Ω → F) : Prop :=
  ∃ D ψ, IsTaylor H b D ψ ∧ ∀ ω, MvPowerSeries.constantCoeff (ψ ω) = φ ω

variable {H : Hypergraph F s Ω} {b : Fin s → Fin s → ℕ} {D E : ℕ} {ψ ψ' : Ω → MvPowerSeries (Fin s) F}

theorem isTaylor_const (c : F) : IsTaylor H b 0 fun _ => toSeries (.C c) := fun _ _ _ =>
  ⟨.C c, hasExcess_C c, fun t => by rw [taylor_C]⟩

theorem isTaylor_zero : IsTaylor H b D fun _ => 0 := fun _ _ _ => ⟨0, hasExcess_zero, fun t => by simp only [map_zero]⟩

namespace IsTaylor

theorem mono (h : IsTaylor H b D ψ) (hD : D ≤ E) : IsTaylor H b E ψ := fun i ω P =>
  let ⟨p, hp, h⟩ := h i ω P
  ⟨p, hp.mono (by omega), h⟩

theorem add (h : IsTaylor H b D ψ) (h' : IsTaylor H b D ψ') : IsTaylor H b D fun ω => ψ ω + ψ' ω := fun i ω P =>
  let ⟨p, hp, h⟩ := h i ω P
  let ⟨p', hp', h'⟩ := h' i ω P
  ⟨p + p', hp.add hp', fun t => by simp only [map_add, h, h']⟩

theorem mul (h : IsTaylor H b D ψ) (h' : IsTaylor H b E ψ') : IsTaylor H b (D + E) fun ω => ψ ω * ψ' ω := fun i ω P =>
  let ⟨p, hp, h⟩ := h i ω P
  let ⟨p', hp', h'⟩ := h' i ω P
  ⟨p * p', hp.mul hp', fun t => by simp only [map_mul, h, h']⟩

theorem sum {ι : Type} (I : Finset ι) {ψ : ι → Ω → MvPowerSeries (Fin s) F} (h : ∀ k, IsTaylor H b D (ψ k)) :
    IsTaylor H b D fun ω => ∑ k ∈ I, ψ k ω := fun i ω P => by
  choose p hp h using fun k => h k i ω P
  exact ⟨∑ k ∈ I, p k, .sum fun k _ => hp k, fun t => by simp only [map_sum, h]⟩

/-- Expansions pull back along maps that respect the steps. -/
theorem comp (h : IsTaylor H b D ψ) {H' : Hypergraph F s Ω'} (π : Ω' → Ω)
    (hπ : ∀ i ω t, π (H'.line i ω t) = H.line i (π ω) t) : IsTaylor H' b D fun ω => ψ (π ω) := fun i ω P => by
  simpa only [hπ] using h i (π ω) P

end IsTaylor

variable {φ φ' : Ω → F}

theorem hasTaylor_const (c : F) : HasTaylor H b fun _ => c :=
  ⟨0, _, isTaylor_const c, fun _ => (coeff_toSeries _ 0).trans (MvPolynomial.coeff_zero_C c)⟩

theorem HasTaylor.add : HasTaylor H b φ → HasTaylor H b φ' → HasTaylor H b (φ + φ')
  | ⟨D, _, h, hφ⟩, ⟨D', _, h', hφ'⟩ =>
    ⟨max D D', _, (h.mono (le_max_left ..)).add (h'.mono (le_max_right ..)), fun ω => by simp [hφ, hφ']⟩

theorem HasTaylor.mul : HasTaylor H b φ → HasTaylor H b φ' → HasTaylor H b (φ * φ')
  | ⟨_, _, h, hφ⟩, ⟨_, _, h', hφ'⟩ => ⟨_, _, h.mul h', fun ω => by simp [hφ, hφ']⟩

/-- **Interpolation.** If the functions that have expansions tell the edges apart, then every function has one. -/
theorem hasTaylor_of_separating [Finite Ω] (h : ∀ ω ω', ω ≠ ω' → ∃ φ, HasTaylor H b φ ∧ φ ω ≠ φ ω') (φ : Ω → F) :
    HasTaylor H b φ := by
  classical
  have := Fintype.ofFinite Ω
  have twoPoints (ω ω' : Ω) : ∃ χ, HasTaylor H b χ ∧ χ ω = 1 ∧ (ω ≠ ω' → χ ω' = 0) := by
    by_cases hne : ω = ω'
    · exact ⟨_, hasTaylor_const 1, rfl, absurd hne⟩
    obtain ⟨χ, hχ, ne⟩ := h ω ω' hne
    refine ⟨_, (hχ.add (hasTaylor_const (-χ ω'))).mul (hasTaylor_const (χ ω - χ ω')⁻¹), ?_, fun _ => by simp⟩
    simp [← sub_eq_add_neg, sub_ne_zero.2 ne]
  choose χ hχ one zero using twoPoints
  have : φ = ∑ ω, (fun _ => φ ω) * ∏ ω', χ ω ω' := funext fun x => by
    rw [Finset.sum_apply, sum_eq_single_of_mem x (mem_univ x)]
    · simp [one]
    · intro ω _ hne
      rw [Pi.mul_apply, Finset.prod_apply]
      exact mul_eq_zero_of_right _ (prod_eq_zero (f := (χ ω · x)) (mem_univ x) (zero ω x hne))
  rw [this]
  refine sum_induction _ _ (fun _ _ => HasTaylor.add) (hasTaylor_const 0) fun ω _ => (hasTaylor_const _).mul ?_
  exact prod_induction _ _ (fun _ _ => HasTaylor.mul) (hasTaylor_const 1) fun ω' _ => hχ ω ω'

end Tanner
