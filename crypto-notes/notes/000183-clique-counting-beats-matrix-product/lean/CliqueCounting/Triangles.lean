import CliqueCounting.Operations

/-!
# No saving for triangles (Section 2.5)

The `3`-clique sum is the tensor of matrix multiplication. The paper appeals to the theorem of Baur and Strassen. Since `ω` is
defined here by rank, it is shorter to show that the third derivatives at `0` of a circuit of size `s` form a tensor of rank at most
`6 s`. The second derivatives show in the same way that circuits cannot multiply matrices with an exponent below `ω`.
-/

noncomputable section

namespace CliqueCounting

open Complexity Finset MvPolynomial Shared

variable {ι : Type} {s : ℕ}

/-- The derivative of `p` at `0` with respect to a list of variables. -/
def derivativeAtZero (xs : List ι) (p : MvPolynomial ι ℚ) : ℚ := eval 0 (xs.foldr (pderiv ·) p)

local notation "∂" => derivativeAtZero

/-- The second derivatives of the product of the linear parts of two polynomials. They form a matrix of rank at most two. -/
def quadraticPart (g : MvPolynomial ι ℚ × MvPolynomial ι ℚ) (x y : ι) : ℚ := ∂ [x] g.1 * ∂ [y] g.2 + ∂ [y] g.1 * ∂ [x] g.2

/-- The parts of `p` of degree two and three are combinations, with constant and with linear coefficients, of the quadratic forms
that arise in the gates with the operands `g`. -/
def Spanned (g : Fin s → MvPolynomial ι ℚ × MvPolynomial ι ℚ) (p : MvPolynomial ι ℚ) : Prop :=
  ∃ (c : Fin s → ℚ) (ℓ : Fin s → ι → ℚ), (∀ x y, ∂ [x, y] p = ∑ t, c t * quadraticPart (g t) x y) ∧ ∀ x y z, ∂ [x, y, z] p =
    ∑ t, (ℓ t x * quadraticPart (g t) y z + ℓ t y * quadraticPart (g t) x z + ℓ t z * quadraticPart (g t) x y)

/-- Leibniz's rule, in a form that covers all three operations. -/
private theorem leibniz (o : ArithOp) (a b : MvPolynomial ι ℚ) : ∃ u v w : ℚ,
    (∀ x y, ∂ [x, y] (o.eval a b) = u * ∂ [x, y] a + v * ∂ [x, y] b + w * quadraticPart (a, b) x y) ∧
    ∀ x y z, ∂ [x, y, z] (o.eval a b) = u * ∂ [x, y, z] a + v * ∂ [x, y, z] b +
      w * (∂ [x] a * ∂ [y, z] b + ∂ [y] a * ∂ [x, z] b + ∂ [z] a * ∂ [x, y] b +
        ∂ [x] b * ∂ [y, z] a + ∂ [y] b * ∂ [x, z] a + ∂ [z] b * ∂ [x, y] a) := by
  cases o
  · exact ⟨1, 1, 0, by simp [ArithOp.eval, derivativeAtZero]⟩
  · exact ⟨1, -1, 0, by simp [ArithOp.eval, derivativeAtZero, sub_eq_add_neg]⟩
  · refine ⟨eval 0 b, eval 0 a, 1, fun _ _ => ?_, fun _ _ _ => ?_⟩ <;>
      simp only [ArithOp.eval, derivativeAtZero, quadraticPart, List.foldr, pderiv_mul, map_add, map_mul] <;> ring

theorem Computes.spanned {T : Set (MvPolynomial ι ℚ)} (h : Computes (given ℚ X) s [] T) :
    ∃ g : Fin s → _, ∀ p ∈ T, Spanned g p := by
  classical
  generalize none : ([] : List ℕ) = calls at h
  induction h with
  | call => cases none
  | start =>
    refine ⟨Fin.elim0, fun p mem => ⟨0, 0, ?_⟩⟩
    have linear (x y : ι) : pderiv x (pderiv y p) = 0 := by
      obtain ⟨i, rfl⟩ | ⟨c, rfl⟩ := mem
      · rw [pderiv_X, Pi.single_apply]; split_ifs <;> simp
      · exact (congrArg _ pderiv_C).trans (map_zero _)
    simp [derivativeAtZero, linear]
  | @op s _ T a b o _ ha hb ih =>
    obtain ⟨g, spanned⟩ := ih none
    refine ⟨Fin.cons (a, b) g, ?_⟩
    rintro p (rfl | old)
    · obtain ⟨ca, ℓa, a₂, a₃⟩ := spanned a ha
      obtain ⟨cb, ℓb, b₂, b₃⟩ := spanned b hb
      obtain ⟨u, v, w, second, third⟩ := leibniz o a b
      refine ⟨Fin.cons w fun t => u * ca t + v * cb t,
        Fin.cons 0 fun t x => u * ℓa t x + v * ℓb t x + w * (∂ [x] a * cb t + ∂ [x] b * ca t), fun x y => ?_, fun x y z => ?_⟩
      all_goals simp only [second, third, a₂, a₃, b₂, b₃, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, zero_mul,
        zero_add, mul_sum, ← sum_add_distrib]
      · exact (add_comm ..).trans (congrArg _ (sum_congr rfl fun _ _ => by ring))
      · exact sum_congr rfl fun _ _ => by ring
    · obtain ⟨c, ℓ, h⟩ := spanned p old
      exact ⟨Fin.cons 0 c, Fin.cons 0 ℓ, by simpa [Fin.sum_univ_succ] using h⟩

/-- Over `ℚ`, a circuit that has the values of a polynomial computes that polynomial. -/
theorem spanned_of_circuit {κ : Type} (C : ArithCircuit ℚ ι κ) (p : κ → MvPolynomial ι ℚ)
    (computes : ∀ e k, C.eval e k = eval e (p k)) : ∃ g : Fin C.size → _, ∀ k, Spanned g (p k) := by
  obtain ⟨T, h, outputs⟩ := computes_eval C (X (R := ℚ))
  have formal (k) : C.eval X k = p k := MvPolynomial.funext fun e =>
    (map_eval (aeval e) C X k).trans (by simpa [Function.comp_def] using computes e k)
  exact h.spanned.imp fun g spanned k => spanned _ (formal k ▸ outputs k)

theorem matMulRank_le_of_triangles {n : ℕ} (C : ArithCircuit ℚ (VertexPair 3 n) Unit)
    (computes : ∀ e : VertexPair 3 n → ℚ, C.eval e () = cliqueSum e) : matMulRank ℚ n n n ≤ 6 * C.size := by
  obtain ⟨g, spanned⟩ := spanned_of_circuit C
    (fun _ => ∑ a : Fin n × Fin n × Fin n, X ((0, a.1), (1, a.2.1)) * X ((0, a.1), (2, a.2.2)) * X ((1, a.2.1), (2, a.2.2)))
    fun e _ => by
      rw [computes, map_sum]
      exact Fintype.sum_equiv ⟨fun a => (a 0, a 1, a 2), fun a => ![a.1, a.2.1, a.2.2], fun a => by ext i; fin_cases i <;> rfl,
        fun _ => rfl⟩ _ _ fun a => by simp [← filter_lt_eq_Ioi, prod_filter, Fin.prod_univ_three]; rfl
  obtain ⟨-, ℓ, -, third⟩ := spanned ()
  let a (t x) := ∂ [x] (g t).1
  let b (t x) := ∂ [x] (g t).2
  refine (tensorRank_le_card (σ := Fin 6 × Fin C.size) (fun t x => ![ℓ, ℓ, a, b, a, b] t.1 t.2 ((0, x.1), (1, x.2)))
    (fun t y => ![a, b, ℓ, ℓ, b, a] t.1 t.2 ((1, y.1), (2, y.2))) (fun t z => ![b, a, b, a, ℓ, ℓ] t.1 t.2 ((0, z.2), (2, z.1)))
    fun x y z => Eq.trans ?_ ((third ((0, x.1), (1, x.2)) ((1, y.1), (2, y.2)) ((0, z.2), (2, z.1))).trans ?_)).trans (by simp)
  · simp [derivativeAtZero, Pi.single_apply, apply_ite (pderiv _), apply_ite constantCoeff, Fintype.sum_prod_type, ite_and,
      matMulTensor, -sum_boole]
    grind
  · rw [Fintype.sum_prod_type_right]
    exact sum_congr rfl fun t _ => by simp [Fin.sum_univ_succ, quadraticPart, a, b]; ring

theorem matMulRank_le_of_product {n : ℕ} (C : ArithCircuit ℚ (Fin n × Fin n ⊕ Fin n × Fin n) (Fin n × Fin n))
    (computes : ∀ A B : Matrix (Fin n) (Fin n) ℚ, C.eval (Sum.elim A.vec B.vec) = (A * B).vec) :
    matMulRank ℚ n n n ≤ 2 * C.size := by
  obtain ⟨g, spanned⟩ := spanned_of_circuit C (fun p => ∑ j, X (.inl (j, p.2)) * X (.inr (p.1, j))) fun e p => by
    obtain ⟨A, B, rfl⟩ : ∃ A B : Matrix (Fin n) (Fin n) ℚ, e = Sum.elim A.vec B.vec :=
      ⟨.of fun i j => e (.inl (j, i)), .of fun i j => e (.inr (j, i)), (Sum.elim_comp_inl_inr e).symm⟩
    simp [computes, Matrix.mul_apply]
  choose c _ second _ using spanned
  let a (t x) := ∂ [x] (g t).1
  let b (t x) := ∂ [x] (g t).2
  refine (tensorRank_le_card (σ := Fin 2 × Fin C.size) (fun t x => ![a, b] t.1 t.2 (.inl x.swap))
    (fun t y => ![b, a] t.1 t.2 (.inr y.swap)) (fun t z => c z t.2)
    fun x y z => Eq.trans ?_ ((second z (.inl x.swap) (.inr y.swap)).trans ?_)).trans (by simp)
  · simp [derivativeAtZero, Pi.single_apply, apply_ite (pderiv _), apply_ite constantCoeff, Prod.ext_iff, ite_and, matMulTensor,
      -sum_boole]
    grind
  · rw [Fintype.sum_prod_type_right]
    exact sum_congr rfl fun t _ => by simp [Fin.sum_univ_succ, quadraticPart, a, b]; ring

theorem no_saving_for_triangles : NoSavingForTriangles := fun _ ⟨C, small, computes⟩ =>
  small.le_exponent 6 (.of_forall fun n =>
    (rpow_matMulExponent_le ℚ n).trans (Nat.cast_le.2 (matMulRank_le_of_triangles (C n) (computes n))))

theorem exponent_by_circuits : ExponentByCircuits :=
  ⟨fun _ _ _ => multipliesMatrices_of_lt,
    fun _ ⟨C, small, computes⟩ => small.le_exponent 2 (.of_forall fun n =>
      (rpow_matMulExponent_le ℚ n).trans (Nat.cast_le.2 (matMulRank_le_of_product (C n) (computes n)))),
    fun _ lower => le_of_not_gt fun lt =>
      let ⟨_, above, below⟩ := _root_.exists_between lt
      below.not_ge (lower (multipliesMatrices_of_lt above))⟩

end CliqueCounting
