import NumberPartitioning.Background.Quantum.BlockEncodings

/-!
# Real amplitudes suffice

One extra qubit tells the real part of an amplitude from its imaginary part. Every complex entry of an operator then becomes
a real two-by-two block.
-/

noncomputable section
namespace NumberPartitioning
open Matrix Function Shared.Quantum

variable {ι κ : Type}

/-- The real matrix of multiplication by a complex number, with `false` for `1` and `true` for `i`. -/
def realBlock : ℂ →ₐ[ℝ] Matrix Bool Bool ℝ := Algebra.leftMulMatrix (Complex.basisOneI.reindex finTwoEquiv)

theorem realBlock_apply (z : ℂ) (row column : Bool) :
    realBlock z row column = if row = column then z.re else if row then z.im else -z.im := by
  cases row <;> cases column <;> simp [realBlock, Algebra.leftMulMatrix_eq_repr_mul,
    show finTwoEquiv.symm false = 0 from rfl, show finTwoEquiv.symm true = 1 from rfl]

/-- The operator `U` with real entries, on one more qubit. -/
def realify (U : Op (ι → Bool)) : Op (ι ⊕ Fin 1 → Bool) :=
  of fun y x => (realBlock (U (y ∘ .inl) (x ∘ .inl)) (y (.inr 0)) (x (.inr 0)) : ℝ)

theorem realify_apply (U : Op (ι → Bool)) (y x : ι ⊕ Fin 1 → Bool) :
    realify U y x = realBlock (U (y ∘ .inl) (x ∘ .inl)) (y (.inr 0)) (x (.inr 0)) := rfl

theorem realify_conjTranspose (U : Op (ι → Bool)) : realify Uᴴ = (realify U)ᴴ := by
  ext y x
  simp only [conjTranspose_apply, realify_apply]
  cases y (.inr 0) <;> cases x (.inr 0) <;> simp [realBlock_apply]

theorem realify_onWires (w : κ ↪ ι) (U : Op (κ → Bool)) :
    realify (onWires w U) = onWires (w.sumMap (.refl _)) (realify U) := by
  ext y x
  have coe : ⇑(w.sumMap (.refl (Fin 1))) = Sum.map w id := rfl
  have agree : (∀ i, i ∉ Set.range (w.sumMap (.refl _)) → y i = x i) ↔
      ∀ i, i ∉ Set.range w → (y ∘ .inl) i = (x ∘ .inl) i := by
    simp [coe]
  rw [realify_apply]
  by_cases h : ∀ i, i ∉ Set.range w → (y ∘ .inl) i = (x ∘ .inl) i
  · rw [onWires_of_agree _ _ (agree.2 h), onWires_of_agree w _ h]
    rfl
  · rw [onWires_of_not_agree _ _ (mt agree.1 h), onWires_of_not_agree w _ h, map_zero]
    rfl

variable [Fintype ι]

theorem realify_one : realify (1 : Op (ι → Bool)) = 1 := by
  ext y x
  have same : y = x ↔ y ∘ .inl = x ∘ .inl ∧ y (.inr 0) = x (.inr 0) := by simp [funext_iff]
  simp only [realify_apply, Matrix.one_apply, same]
  by_cases h : y ∘ .inl = x ∘ .inl <;> simp [h, Matrix.one_apply, apply_ite Complex.ofReal]

variable [DecidableEq ι]

theorem realify_mul (U V : Op (ι → Bool)) : realify (U * V) = realify U * realify V := by
  ext y x
  simp only [Matrix.mul_apply, realify_apply, sum_sumElim, sum_oneQubit, Sum.elim_comp_inl, Sum.elim_inr,
    ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_sum, Complex.ofReal_inj]
  simp [Matrix.sum_apply, Matrix.mul_apply, add_comm]

theorem isUnitary_realify {U : Op (ι → Bool)} (h : IsUnitary U) : IsUnitary (realify U) := by
  rw [IsUnitary, IsIsometry, ← realify_conjTranspose, ← realify_mul, h.conjTranspose_mul, realify_one]

/-- The extra qubit does not change the result of a measurement. -/
theorem outcomeProb_realify (U : Op (ι → Bool)) (x : ι → Bool) (E : (ι → Bool) → Prop) :
    outcomeProb (realify U *ᵥ ket (Sum.elim x fun _ => false)) (fun z => E (z ∘ .inl)) = outcomeProb (U *ᵥ ket x) E := by
  classical
  rw [outcomeProb_eq, outcomeProb_eq, sum_sumElim]
  refine Finset.sum_congr rfl fun y _ => ?_
  have parts : ‖U y x‖ ^ 2 = (U y x).re ^ 2 + (U y x).im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  by_cases h : E y <;> simp [h, sum_oneQubit, realify_apply, realBlock_apply, parts]

end NumberPartitioning
