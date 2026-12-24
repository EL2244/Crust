import SparseSearchToDecision.Background.Circuits
import SparseSearchToDecision.Estimator.PlugIn
import SparseSearchToDecision.Samples

/-!
# Statistics that depend on the key

A statistic is useful if its mean varies from key to key by more than its standard deviation. The statistics used here
are plug-in estimators of a component, with the samples arranged in lists.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Finset

variable {k : ℕ}

/-- The conclusion of Proposition 7.2. A randomized circuit of size `s` computes in expectation a function of `M`
samples. As the key is drawn from `ρ`, the mean of this function varies by much more than its standard deviation, with a
margin of `1 / T`. The density of `ρ` depends on at most `d` bits of the key. -/
def HasStatistic (model : Positions) (P : Predicate k) (n M d s T : ℕ) [NeZero n] : Prop :=
  ∃ (V : Finset (Fin n)) (ρ : Law (Str n)) (A : (Fin M → Sample n k) → Law F2),
    #V ≤ d ∧ DependsOn ρ.mass V ∧ RandomCirc A s ∧
    64 * (ρ.ex fun x => ((model.sample P x).iid (Fin M)).variance fun W => meanSign (A W)) + 1 / T ≤
      ρ.variance fun x => ((model.sample P x).iid (Fin M)).ex fun W => meanSign (A W)

/-- A randomized circuit of size `s` computes `h / R` in expectation. -/
def ComputedInMean {X : Type} [Bits X] (h : X → ℝ) (R : ℝ) (s : ℕ) : Prop :=
  ∃ A : X → Law F2, RandomCirc A s ∧ ∀ x, h x = R * meanSign (A x)

variable {model : Positions} {P : Predicate k} {n M d d' s s' T T' : ℕ} [NeZero n]

theorem HasStatistic.mono (h : HasStatistic model P n M d s T) (bits : d ≤ d') (size : s ≤ s') (pos : 0 < T)
    (margin : T ≤ T') : HasStatistic model P n M d' s' T' := by
  obtain ⟨V, ρ, A, few, density, circuit, varies⟩ := h
  have smaller : 1 / (T' : ℝ) ≤ 1 / T := one_div_le_one_div_of_le (Nat.cast_pos.2 pos) (Nat.cast_le.2 margin)
  exact ⟨V, ρ, A, few.trans bits, density, circuit.mono size, by linarith⟩

/-- If a component of `h`, at the written samples `z`, varies with the key by more than the error of its plug-in
estimator, then that estimator is a statistic. -/
theorem HasStatistic.of_lists {ι K : Type} [Fintype ι] [DecidableEq ι] [Fintype K] [Nonempty K]
    {h : (ι → Sample n k) → ℝ} {R : ℝ} {S : Finset ι} {z : ι → Sample n k} {V : Finset (Fin n)} {ρ : Law (Str n)}
    (computed : ComputedInMean h R s) (R_pos : 0 < R) (enough : Fintype.card ι * Fintype.card K ≤ M) (few : #V ≤ d)
    (density : DependsOn ρ.mass V)
    (varies : 64 * (ρ.ex fun x => (lists (model.sample P x) ι K).variance (plugIn h S z)) + (2 ^ #S * R) ^ 2 / T ≤
      ρ.variance fun x => component (model.sample P x) h S z) :
    HasStatistic model P n M d (s + 1) T := by
  obtain ⟨A, circuit, computes⟩ := computed
  obtain ⟨place⟩ : Nonempty (ι × K ↪ Fin M) := Function.Embedding.nonempty_of_card_le (by simpa using enough)
  have one_run : RandomCirc (fun W : ι → K → Sample n k => estimate A S z W) (s + 1) :=
    .coins (unif (ι → F2)) fun drop => .coins (unif (ι → K)) fun pick =>
      (circuit.comp_proj (f := fun (W : ι → K → Sample n k) i => if i ∈ S ∧ drop i = 0 then z i else W i (pick i))
        (by fun_prop)).map (IsProj.op (· + ·) .id (.const (∑ i ∈ S, drop i)))
  have value (W : ι → K → Sample n k) : meanSign (estimate A S z W) = plugIn h S z W / (2 ^ #S * R) := by
    rw [meanSign_estimate, show h = _ from funext computes, plugIn, plugIn, EfronStein.component_const_mul,
      mul_comm _ R, mul_div_mul_left _ _ R_pos.ne']
  have arranged (x : Str n) : lists (model.sample P x) ι K =
      ((model.sample P x).iid (Fin M)).map fun Z i j => Z (place (i, j)) := (iid_map_array _ place.injective).symm
  refine ⟨V, ρ, fun Z => estimate A S z fun i j => Z (place (i, j)), few, density,
    one_run.comp_proj (f := fun (Z : Fin M → Sample n k) i j => Z (place (i, j))) (by fun_prop), ?_⟩
  have scale_pos : 0 < (2 ^ #S * R) ^ 2 := pow_pos (mul_pos (pow_pos two_pos _) R_pos) 2
  simp only [← ex_plugIn (K := K), arranged, Law.variance_map, Law.ex_map] at varies
  simp only [value, Law.variance_div_const, Law.ex_div_const]
  rwa [le_div_iff₀ scale_pos, add_mul, mul_assoc, div_mul_cancel₀ _ scale_pos.ne', one_div_mul_eq_div]

end SparseSearchToDecision
