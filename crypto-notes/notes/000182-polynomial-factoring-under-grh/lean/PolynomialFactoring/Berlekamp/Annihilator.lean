import PolynomialFactoring.Arithmetic.Coordinates

/-!
# An equation of low degree for an element modulo `f`

Modulo a polynomial of degree `n`, the powers `1, b, …, bⁿ` of any element are linearly dependent. Gaussian elimination,
one coordinate at a time, finds a dependence.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity Polynomial

section Field

open Classical Submodule

variable {K : Type} [Field K] {f : K[X]}

/-- A member of the list at which `φ` is not zero, if there is one. -/
def pivot (φ : K[X] → K) (l : List K[X]) : K[X] := (l.find? fun v => decide (φ v ≠ 0)).getD 0

/-- Subtracts multiples of the pivot so that `φ` vanishes on the whole list. -/
def eliminate (φ : K[X] → K) (l : List K[X]) : List K[X] := l.map fun v => v - C (φ v * (φ (pivot φ l))⁻¹) * pivot φ l

theorem pivot_cases (φ : K[X] → K) (l : List K[X]) :
    pivot φ l ∈ l ∧ φ (pivot φ l) ≠ 0 ∨ pivot φ l = 0 ∧ ∀ v ∈ l, φ v = 0 := by
  unfold pivot
  cases found : List.find? _ _ with
  | none => exact .inr ⟨rfl, by simpa using found⟩
  | some u => exact .inl ⟨List.mem_of_find?_eq_some found, by simpa using List.find?_some found⟩

theorem mem_span_list {v : K[X]} {l : List K[X]} (mem : v ∈ l) : v ∈ span K {v | v ∈ l} :=
  subset_span (s := {v | v ∈ l}) mem

/-- Elimination passes from the span of the list to its intersection with the kernel of `φ`. -/
theorem span_eliminate (φ : K[X] →ₗ[K] K) (l : List K[X]) :
    span K {v | v ∈ eliminate φ l} = span K {v | v ∈ l} ⊓ LinearMap.ker φ := by
  obtain ⟨mem, ne⟩ | ⟨zero, all⟩ := pivot_cases φ l
  · refine le_antisymm (span_le.2 fun v hv => ?_) fun v ⟨hv, killed⟩ => ?_
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      rw [← smul_eq_C_mul]
      exact ⟨Submodule.sub_mem _ (mem_span_list hu) (smul_mem _ _ (mem_span_list mem)), by simp [ne]⟩
    · let π : K[X] →ₗ[K] K[X] := LinearMap.id - φ.smulRight ((φ (pivot φ l))⁻¹ • pivot φ l)
      have : span K {v | v ∈ l} ≤ (span K {v | v ∈ eliminate φ l}).comap π := span_le.2 fun v hv =>
        subset_span (List.mem_map.2 ⟨v, hv, by rw [← smul_eq_C_mul]; simp [π, mul_smul]⟩)
      simpa [π, show φ v = 0 from killed] using this hv
  · have le : span K {v | v ∈ l} ≤ LinearMap.ker φ := span_le.2 fun v hv => all v hv
    rw [inf_eq_left.2 le]
    simp [eliminate, zero]

/-- Polynomials `μ` that span those of degree at most `n` for which the first `j` coordinates of `μ(b)` are zero. -/
def relations (b : AdjoinRoot f) : ℕ → List K[X]
  | 0 => (List.range (f.natDegree + 1)).map fun i => X ^ i
  | j + 1 => eliminate (fun μ => (remainder (μ.eval₂ (AdjoinRoot.of f) b)).coeff j) (relations b j)

theorem length_relations (b : AdjoinRoot f) (j : ℕ) : (relations b j).length = f.natDegree + 1 := by
  induction j <;> simp [relations, eliminate, *]

theorem mem_span_relations (monic : f.Monic) (b : AdjoinRoot f) (j : ℕ) (μ : K[X]) :
    μ ∈ span K {v | v ∈ relations b j} ↔ μ.natDegree ≤ f.natDegree ∧ ∀ i < j, (remainder (aeval b μ)).coeff i = 0 := by
  induction j with
  | zero =>
    have powers : {v | v ∈ relations b 0} = (Finset.range (f.natDegree + 1)).image fun i => (X : K[X]) ^ i := by
      ext
      simp [relations]
    rw [powers, ← degreeLE_eq_span_X_pow, mem_degreeLE, natDegree_le_iff_degree_le]
    simp
  | succ j ih =>
    let φ := lcoeff K j ∘ₗ AdjoinRoot.modByMonicHom monic ∘ₗ (aeval b).toLinearMap
    have hφ (μ : K[X]) : (remainder (aeval b μ)).coeff j = φ μ := by rw [remainder_eq monic]; rfl
    rw [show relations b (j + 1) = eliminate φ (relations b j) from congrArg (eliminate · _) (funext hφ),
      span_eliminate, mem_inf, ih, LinearMap.mem_ker, ← hφ, Nat.forall_lt_succ_right, and_assoc]

/-- A nonzero polynomial of degree at most `n` that vanishes at `b`. -/
def annihilator (b : AdjoinRoot f) : K[X] := pivot (fun μ => μ.leadingCoeff) (relations b (f.natDegree + 1))

theorem annihilator_spec (monic : f.Monic) (b : AdjoinRoot f) :
    annihilator b ≠ 0 ∧ (annihilator b).natDegree ≤ f.natDegree ∧ aeval b (annihilator b) = 0 := by
  obtain ⟨mem, ne⟩ | ⟨-, all⟩ := pivot_cases (fun μ => μ.leadingCoeff) (relations b (f.natDegree + 1))
  · obtain ⟨le, zero⟩ := (mem_span_relations monic b _ _).1 (subset_span mem)
    refine ⟨leadingCoeff_ne_zero.1 ne, le, by_contra fun ne => ?_⟩
    obtain ⟨j, hj, ne⟩ := exists_coeff_remainder_ne_zero monic ne
    exact ne (zero j (Nat.lt_succ_of_le hj))
  · -- The relations are not all zero, because they span the minimal polynomial.
    have := monic.finite_adjoinRoot
    have mem := (mem_span_relations monic b (f.natDegree + 1) (minpoly K b)).2
      ⟨(minpoly.natDegree_le b).trans_eq (AdjoinRoot.powerBasis' monic).finrank, by simp [remainder_eq monic]⟩
    exact absurd ((mem_bot K).1 (span_le.2 (fun v hv => (mem_bot K).2 (leadingCoeff_eq_zero.1 (all v hv))) mem))
      (minpoly.ne_zero_of_finite K b)

end Field

@[effective] protected theorem PTime.annihilator {α : Type} {e : α → Tree} {K : α → Type} [∀ a, Coded (K a)]
    [∀ a, Field (K a)] {f : ∀ a, (K a)[X]} {b : ∀ a, AdjoinRoot (f a)} (hK : Effective e K) (hf : Modulus e f)
    (hb : PTime e b) : PTime e fun a => annihilator (b a) := by
  have := hf.ptime
  have degree := PTime.natDegree hf.ptime
  have : PTime e fun a => relations (b a) ((f a).natDegree + 1) :=
    .recursion (σ := fun a => relations (b a))
      (fun a j l => eliminate (fun μ => (remainder (μ.eval₂ (AdjoinRoot.of (f a)) (b a))).coeff j) l) (fun _ _ => rfl)
      ((SmallIf.natDegree_le hK degree.pbound).list degree.succ.pbound)
      (fun a j _ => ⟨(length_relations ..).le,
        fun μ hμ => ((mem_span_relations (hf.monic a) (b a) j μ).1 (Submodule.subset_span hμ)).1⟩)
      degree.succ (by simp only [relations]; effective) (by effective)
  effective

end PolynomialFactoring
