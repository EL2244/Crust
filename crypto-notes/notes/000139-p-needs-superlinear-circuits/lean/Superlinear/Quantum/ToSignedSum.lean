import Superlinear.Quantum.Observable
import Superlinear.Quantum.Rounding
import Shared.Probability.Uniform

/-! # From a quantum circuit to a signed sum (Lemma 20.2)

The bias of a quantum circuit is not a small signed sum: the advice has no short description, and the gates have
arbitrary complex entries. Both obstacles can be removed if only one correlation has to be preserved. The loss is
exponential in the size of the circuit, but it is incurred only once for any number of independent copies of the
problem. -/

noncomputable section
namespace Superlinear.Quantum
open Complexity Shared.Quantum Matrix

variable {α Ω : Type} [Bits α] {k m s : ℕ}

/-- Steps 3 and 4 together. A bounded signed sum correlates with `φ` almost as well as an entry of a product of local
operators. -/
theorem IsLocalProduct.exists_signedSum {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] {T : α → Op (ι → Bool)}
    (h : IsLocalProduct k T m) (j : ℕ) (y : ι → Bool) (X : Ω → α) (φ : Ω → ℝ) :
    ∃ P : α → ℝ, IsSignedSum P (m * (pathCost k (j + k + 1) + 5) + Fintype.card ι + 2) ∧ (∀ x, |P x| ≤ 1) ∧
      (1 - 1 / 2 ^ j) ^ m * ∑ ω, φ ω * (T (X ω) y y).re ≤ ∑ ω, φ ω * P (X ω) := by
  let correlation : (α → Op (ι → Bool)) →ₗ[ℝ] ℝ :=
    { toFun := fun T => ∑ ω, φ ω * (T (X ω) y y).re
      map_add' := fun T T' => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c T => by simp [Finset.mul_sum, mul_left_comm] }
  obtain ⟨T', rounded, better⟩ :=
    (correlation.convexOn convex_univ).exists_ge_of_mem_convexHull (Set.subset_univ _) (h.mem_convexHull j)
  exact ⟨fun x => (T' x y y).re, rounded.paths.isSignedSum y y,
    fun x => (Complex.abs_re_le_norm _).trans ((norm_apply_le_opNorm _ y y).trans (rounded.norm x)),
    (correlation.map_smul _ T).ge.trans better⟩

/-- The constant of Lemma 20.2, for gates on `k` qubits. -/
def simulationConstant (k : ℕ) : ℕ := 5 * (4 ^ (k + 1) * (8 * k + 20) + k + 7)

/-- The size of the signed sum, for `q` copies of an observable of `m` local operators on `n` qubits. -/
theorem simulation_size {n q j : ℕ} (hs : 1 ≤ s) (hq : 1 ≤ q) (hm : m ≤ 5 * s) (hn : n ≤ k * m) :
    q * m * (pathCost k (j + 1 + k + 1) + 5) + n + 2 ≤ simulationConstant k * s * q * (j + 1) := by
  have perOperator : pathCost k (j + 1 + k + 1) + 5 ≤ (4 ^ (k + 1) * (8 * k + 20) + 5) * (j + 1) :=
    Nat.le.intro (k := (4 ^ (k + 1) * (8 * k + 14) + 5) * j) (by rw [pathCost]; ring)
  have qubits : n + 2 ≤ 5 * s * (k + 2) := by linarith [Nat.mul_le_mul_left k hm]
  calc _ = q * m * (pathCost k (j + 1 + k + 1) + 5) + (n + 2) * (1 * 1) := by ring
    _ ≤ q * (5 * s) * ((4 ^ (k + 1) * (8 * k + 20) + 5) * (j + 1)) + 5 * s * (k + 2) * (q * (j + 1)) := by
        gcongr
        omega
    _ = _ := by rw [simulationConstant]; ring

/-- **Lemma 20.2 (preserving one correlation).** If the bias of a quantum circuit of size `s` has correlation γ with
`φ`, then for `q = 2 ^ (j + 1)` copies a bounded signed sum of size O(s q log q) has correlation at least
γ^q / 2^O(s). The weights `φ` are given on any finite set `Ω`, whose points determine the inputs `X ω`. Unlike the
paper, we write down all input bits and not only those that are read, so `s` must also bound the input length. -/
theorem exists_signedSum [Fintype Ω] (hk : 1 ≤ k) {f : α → Law F2} (circuit : HasQuantumCirc k f s) (hs : 1 ≤ s)
    (inputs : len α ≤ s) (X : Ω → α) (φ : Ω → ℝ) (j : ℕ) :
    ∃ P : (Fin (2 ^ (j + 1)) → α) → ℝ, IsSignedSum P (simulationConstant k * s * 2 ^ (j + 1) * (j + 1)) ∧
      (∀ x, |P x| ≤ 1) ∧
      (∑ ω, φ ω * (f (X ω)).ex bitSign) ^ 2 ^ (j + 1) ≤
        2 ^ (simulationConstant k * s) * ∑ ω : Fin (2 ^ (j + 1)) → Ω, (∏ i, φ (ω i)) * P fun i => X (ω i) := by
  -- Step 1: the correlation is at most the norm of a weighted sum of observables.
  obtain ⟨ι, _, _, H, m, few, qubits, product, hermitian, le_norm⟩ := exists_small_observable hk circuit
  have hm : m ≤ 5 * s := by omega
  -- Step 2: a diagonal entry of the `q`-th power of that sum is large.
  obtain ⟨y, large⟩ := exists_large_diagonal (H := ∑ ω, (φ ω : ℂ) • H (X ω)) (by
    simp only [IsHermitian, conjTranspose_sum, conjTranspose_smul, (hermitian _).eq, Complex.star_def,
      Complex.conj_ofReal]) j
  simp only [sum_smul_pow, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.re_sum, ← Complex.ofReal_prod,
    Complex.re_ofReal_mul] at large
  have shrinking := quarter_le_shrinking j
  have hq : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
  generalize (2 ^ (j + 1) : ℕ) = q at *
  -- Steps 3 and 4: round the product of the `q` observables, and sum over its paths.
  have copies : IsLocalProduct k (fun x : Fin q → α => (List.ofFn fun i => H (x i)).prod) (q * m) :=
    .prod_ofFn fun i => product.comp_proj (IsProj.apply i)
  obtain ⟨P, signed, bounded, better⟩ :=
    copies.exists_signedSum (j + 1) y (fun (ω : Fin q → Ω) i => X (ω i)) fun ω => ∏ i, φ (ω i)
  refine ⟨P, signed.mono (simulation_size hs hq hm qubits), bounded, ?_⟩
  -- The losses are the dimension, and a factor 4 for each local operator of one observable.
  generalize ∑ ω : Fin q → Ω, (∏ i, φ (ω i)) * ((List.ofFn fun i => H (X (ω i))).prod y y).re = entry at large better
  generalize (∑ ω : Fin q → Ω, (∏ i, φ (ω i)) * P fun i => X (ω i)) = result at better ⊢
  rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat] at large
  have entry_nonneg : 0 ≤ entry :=
    nonneg_of_mul_nonneg_right ((pow_nonneg (opNorm_nonneg _) q).trans large) (by positivity)
  have rounding : (1 / 4) ^ m * entry ≤ result := by
    rw [pow_mul] at better
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) shrinking m) entry_nonneg).trans better
  have loss : Fintype.card ι + 2 * m ≤ simulationConstant k * s :=
    calc _ ≤ (k + 2) * m := by rw [Nat.add_mul]; omega
      _ ≤ (4 ^ (k + 1) * (8 * k + 20) + k + 7) * (5 * s) := Nat.mul_le_mul (by omega) hm
      _ = _ := by rw [simulationConstant]; ring
  calc _ ≤ |∑ ω, φ ω * (f (X ω)).ex bitSign| ^ q := (le_abs_self _).trans_eq (abs_pow _ _)
    _ ≤ 2 ^ Fintype.card ι * entry := (pow_le_pow_left₀ (abs_nonneg _) (le_norm Ω X φ) q).trans large
    _ = 2 ^ (Fintype.card ι + 2 * m) * ((1 / 4) ^ m * entry) := by
        rw [pow_add, pow_mul, mul_assoc, ← mul_assoc _ _ entry, ← mul_pow]
        norm_num
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ one_le_two loss) rounding (by positivity) (by positivity)

/-- The same, with means in place of sums. -/
theorem exists_signedSum_mean [Finite Ω] [Nonempty Ω] (hk : 1 ≤ k) {f : α → Law F2} (circuit : HasQuantumCirc k f s)
    (hs : 1 ≤ s) (inputs : len α ≤ s) (X : Ω → α) (φ : Ω → ℝ) (j : ℕ) :
    ∃ P : (Fin (2 ^ (j + 1)) → α) → ℝ, IsSignedSum P (simulationConstant k * s * 2 ^ (j + 1) * (j + 1)) ∧
      (∀ x, |P x| ≤ 1) ∧
      ((unif Ω).ex fun ω => φ ω * (f (X ω)).ex bitSign) ^ 2 ^ (j + 1) ≤
        2 ^ (simulationConstant k * s) *
          (unif (Fin (2 ^ (j + 1)) → Ω)).ex fun ω => (∏ i, φ (ω i)) * P fun i => X (ω i) := by
  have := Fintype.ofFinite Ω
  obtain ⟨P, signed, bounded, correlation⟩ := exists_signedSum hk circuit hs inputs X φ j
  refine ⟨P, signed, bounded, ?_⟩
  rw [ex_unif, ex_unif, div_pow, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right correlation (by positivity)

end Superlinear.Quantum
