import Tanner.Series.Taylor
import Shared.Algebra.Fields.Basic

/-!
# A root lowers the degree

Let `P` be a power of `q`. The *root* of a polynomial keeps the terms whose exponents are multiples of `P`, and divides
those exponents by `P`. Its value at a point `a` can be read off from the Taylor series at `a`: discard the monomials
with an exponent of `P` or more, and substitute `x = -a`. The same recipe applies to a Taylor expansion on a hypergraph.
It preserves the values over the origin, and it divides the degree by `P`, which makes the excess `D` disappear.
-/

noncomputable section

namespace Tanner
open Finset MvPolynomial LinearCode

variable {F Ω : Type} [Field F] {s P : ℕ}

/-- The monomials with all exponents below `P`. -/
def lowMonomials (s P : ℕ) : Finset (Fin s →₀ ℕ) :=
  (Fintype.piFinset fun _ => range P).map Finsupp.equivFunOnFinite.symm.toEmbedding

theorem mem_lowMonomials {m : Fin s →₀ ℕ} : m ∈ lowMonomials s P ↔ ∀ j, m j < P := by
  simp [lowMonomials]

/-- The value at `a` of the root, computed from the series at `a`. -/
def rootAt (P : ℕ) (a : Fin s → F) : MvPowerSeries (Fin s) F →ₗ[F] F :=
  ∑ m ∈ lowMonomials s P, (∏ j, (-a j) ^ m j) • MvPowerSeries.coeff m

theorem rootAt_apply (a : Fin s → F) (ψ : MvPowerSeries (Fin s) F) :
    rootAt P a ψ = ∑ m ∈ lowMonomials s P, MvPowerSeries.coeff m ψ * ∏ j, (-a j) ^ m j := by
  simp [rootAt, mul_comm]

theorem rootAt_congr {ψ ψ' : MvPowerSeries (Fin s) F} (h : jet P ψ = jet P ψ') (a : Fin s → F) :
    rootAt P a ψ = rootAt P a ψ' := by
  rw [rootAt_apply, rootAt_apply]
  exact sum_congr rfl fun m hm => by rw [jet_eq_iff.1 h m (mem_lowMonomials.1 hm)]

theorem rootAt_toSeries {p : MvPolynomial (Fin s) F} (hp : ∀ j, degreeOf j p < P) (a : Fin s → F) :
    rootAt P a (toSeries p) = eval (-a) p := by
  have low : p.support ⊆ lowMonomials s P := fun m hm =>
    mem_lowMonomials.2 fun j => (monomial_le_degreeOf j hm).trans_lt (hp j)
  rw [rootAt_apply, eval_eq', sum_subset low fun m _ hm => by rw [notMem_support_iff.1 hm, zero_mul]]
  simp

/-- The root preserves the value at the origin. -/
theorem rootAt_zero (hP : 0 < P) (ψ : MvPowerSeries (Fin s) F) : rootAt P 0 ψ = MvPowerSeries.constantCoeff ψ := by
  rw [rootAt_apply, sum_eq_single_of_mem 0 (mem_lowMonomials.2 fun _ => hP)]
  · simp
  · intro m _ hm
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hm
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j) (by simpa using hj))

theorem degreeOf_prod_le_exponent (τ : Fin s → F) (r : Fin s → ℕ) (i : Fin s) :
    degreeOf i (∏ j, (X j + C (τ j)) ^ r j) ≤ r i := by
  have factor (j : Fin s) : degreeOf i (X j + C (τ j)) ≤ if i = j then 1 else 0 :=
    (degreeOf_add_le ..).trans (max_le (degreeOf_X_le i j) (by simp))
  refine (degreeOf_prod_le ..).trans ((sum_le_sum fun j _ =>
    (degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ (factor j))).trans ?_)
  simp

variable [Fintype F] {k : ℕ} (hP : P = Fintype.card F ^ k)
include hP

/-- Since `(x + τ) ^ P = x ^ P + τ`, the root of a translated monomial has its exponents divided by `P`. -/
theorem rootAt_taylor_monomial (a τ : Fin s → F) (m : Fin s →₀ ℕ) (c : F) :
    rootAt P (a + τ) (toSeries (taylor τ (monomial m c))) =
      (c * ∏ j, τ j ^ (m j / P)) * ∏ j, (-a j) ^ (m j % P) := by
  have pos : 0 < P := hP ▸ Nat.pow_pos Fintype.card_pos
  have frobenius (j : Fin s) :
      jet P (toSeries (F := F) (s := s) (X j + C (τ j))) ^ P = jet P (toSeries (C (τ j))) := by
    rw [← map_pow, ← map_pow, hP, FiniteField.add_pow_card_pow, ← map_pow, FiniteField.pow_card_pow, map_add, map_add,
      map_pow, map_pow, jet_X_pow, zero_add]
  have reduced : jet P (toSeries (taylor τ (monomial m c))) =
      jet P (toSeries ((c * ∏ j, τ j ^ (m j / P)) • ∏ j, (X j + C (τ j)) ^ (m j % P))) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, smul_eq_C_mul]
    simp only [map_mul, map_prod, map_pow, taylor_C, taylor_X, mul_assoc, ← prod_mul_distrib]
    exact congrArg _ (prod_congr rfl fun j _ => by rw [← frobenius, ← pow_mul, ← pow_add, Nat.div_add_mod])
  rw [rootAt_congr reduced, map_smul, map_smul,
    rootAt_toSeries fun i => (degreeOf_prod_le_exponent τ _ i).trans_lt (Nat.mod_lt _ pos)]
  simp [map_prod]

/-- Along a line, the root of a polynomial with excess less than `P` has degree at most the sum of the slopes. -/
theorem rootAt_mem_reedSolomon {b : Fin s → Fin s → ℕ} {i : Fin s} {D : ℕ} {p : MvPolynomial (Fin s) F}
    (hp : HasExcess b i D p) (hD : D < P) (a : Fin s → F) :
    (fun t : F => rootAt P (a + Pi.single i t) (toSeries (taylor (Pi.single i t) p))) ∈
      reedSolomon (id : F → F) (∑ j ∈ univ.erase i, b i j + 1) := by
  -- It suffices to look at one monomial.
  have term (m) (hm : m ∈ p.support) :
      (fun t : F => ∏ j, (Pi.single i t : Fin s → F) j ^ (m j / P)) ∈
        reedSolomon (id : F → F) (∑ j ∈ univ.erase i, b i j + 1) := by
    by_cases! low : ∀ j ≠ i, m j < P
    · -- The other exponents are below P, so mᵢ < P + P ∑ bᵢⱼ.
      have excess := hp m hm
      have others : ∑ j ∈ univ.erase i, b i j * m j ≤ P * ∑ j ∈ univ.erase i, b i j := by
        rw [mul_comm, sum_mul]
        exact sum_le_sum fun j hj => Nat.mul_le_mul_left _ (low j (ne_of_mem_erase hj)).le
      have single (t : F) : ∏ j, (Pi.single i t : Fin s → F) j ^ (m j / P) = t ^ (m i / P) := by
        rw [prod_eq_single_of_mem i (mem_univ i) fun j _ hj => by rw [Nat.div_eq_of_lt (low j hj), pow_zero],
          Pi.single_eq_same]
      simp only [single]
      exact pow_mem_reedSolomon (α := id) (Nat.div_lt_of_lt_mul (by rw [Nat.mul_succ]; omega))
    · -- A monomial with another exponent of P or more is discarded.
      obtain ⟨j, hj, high⟩ := low
      have zero (t : F) : ∏ j, (Pi.single i t : Fin s → F) j ^ (m j / P) = 0 :=
        prod_eq_zero (mem_univ j) (by rw [Pi.single_eq_of_ne hj, zero_pow (Nat.div_pos high (by omega)).ne'])
      simp only [zero]
      exact Submodule.zero_mem _
  convert Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ (p.coeff m * ∏ j, (-a j) ^ (m j % P)) (term m hm) using 1
  ext t
  conv_lhs => rw [as_sum p]
  simp only [map_sum, rootAt_taylor_monomial hP, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_right_comm]

/-- **The root of a Taylor expansion is a codeword on the cover**, with a degree that does not depend on the excess. -/
theorem IsTaylor.root_mem_code {H : Hypergraph F s Ω} {b : Fin s → Fin s → ℕ} {D : ℕ}
    {ψ : Ω → MvPowerSeries (Fin s) F} (hψ : IsTaylor H b D ψ) (hD : D < P) :
    (fun e => rootAt P e.2 (ψ e.1)) ∈ H.cover.code fun i => ∑ j ∈ univ.erase i, b i j := by
  refine Hypergraph.mem_code.2 fun i e => ?_
  obtain ⟨p, excess, translates⟩ := hψ i e.1 P
  simp only [Hypergraph.cover_line, fun t => rootAt_congr (translates t)]
  exact rootAt_mem_reedSolomon hP excess hD e.2

end Tanner
