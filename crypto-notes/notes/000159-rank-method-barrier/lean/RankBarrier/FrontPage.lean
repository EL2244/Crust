import RankBarrier.Circuits.Inhomogeneous
import RankBarrier.Introduction
import RankBarrier.Limits

/-!
# The claims of the front page

They concern linear matrices and targets that need not be homogeneous. Such a target is a form in one more variable, which
is then set to 1.
-/

namespace RankBarrier

open MvPolynomial Complexity

/-- Take `a = 1` and `δ = 1/100`. -/
theorem ninety_nine_percent : Statements.NinetyNinePercent := by
  obtain ⟨C, barrier⟩ := all_polynomials
  refine ⟨C * (64 * 100 ^ 4), fun F _ _ n d _ _ hn hd Ψ target degree => ?_⟩
  obtain ⟨N, same⟩ := exists_polyMatrix_of_linear Ψ d
  obtain ⟨f, hf, ⟨circuit, size, computes⟩, attains⟩ := barrier F n d 1 (1 / 100) ⟨hn, hd, le_rfl, by norm_num, by norm_num⟩ N
  have large : (1 - 1 / 100 : ℝ) * (Ψ target).rank ≤ (Ψ f).rank := same _ degree ▸ same f hf ▸ attains target degree
  refine ⟨f, hf, ⟨circuit, size.trans ?_, computes⟩, (Nat.cast_le (α := ℝ)).1 (by push_cast; linarith)⟩
  rw [Nat.cast_mul]
  gcongr
  exact (kappa_le le_rfl (by norm_num) (by norm_num)).trans (by norm_num)

private theorem logb_sq_le {x : ℝ} (hx : 1 ≤ x) : Real.logb 2 x ^ 2 ≤ 4 * x := by
  have root := Real.sq_sqrt (zero_le_one.trans hx)
  have : Real.logb 2 x ≤ 2 * √x := by
    conv_lhs => rw [← root, Real.logb_pow]
    simpa using Real.logb_two_le_self (Real.sqrt_nonneg x)
  exact (pow_le_pow_left₀ (Real.logb_nonneg one_lt_two hx) this 2).trans_eq (by linear_combination 4 * root)

/-- Take `q = 2`, `a = 1` and `δ = 1/100` in Theorem 8.5. Its factor `log² d` fits into the exponent of `d`. -/
theorem forty_nine_percent_of_form : ∃ C : ℕ, ∀ n d rows cols : ℕ, 1 ≤ n → 2 ≤ d →
    ∀ Ψ : MvPolynomial (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin rows) (Fin cols) (ZMod 2), ∀ target ∈ forms n d (ZMod 2),
      ∃ f ∈ forms n d (ZMod 2), HasCircuit (C * n ^ 3 * d ^ 6) f ∧ 49 * (Ψ target).rank ≤ 100 * (Ψ f).rank := by
  obtain ⟨C, barrier⟩ := finite_fields
  refine ⟨C ^ 2 * 400 * (64 * 100 ^ 4), fun n d _ _ hn hd Ψ target form => ?_⟩
  obtain ⟨N, same⟩ := exists_polyMatrix_of_linear Ψ d
  obtain ⟨f, hf, ⟨circuit, size, computes, -⟩, attains⟩ :=
    (barrier (ZMod 2) n d 1 (1 / 100) ⟨hn, hd, le_rfl, by norm_num, by norm_num⟩ (by simp)).2.1 N
  have large := attains _ (IsHomogeneous.map form (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))))
  have extended : N.rank (AddMonoidAlgebra.coeff (map (algebraMap _ (AlgebraicClosure (ZMod 2))) target)) =
      N.rank (AddMonoidAlgebra.coeff target) :=
    (congrArg N.rank (_root_.funext (coeff_map _ target))).trans (N.rank_algebraMap _)
  rw [extended, same _ (IsHomogeneous.totalDegree_le form), same f (IsHomogeneous.totalDegree_le hf)] at large
  refine ⟨f, hf, ⟨circuit, size.trans ?_, computes⟩, (Nat.cast_le (α := ℝ)).1 ?_⟩
  · have κ : kappa (ZMod 2) 1 (1 / 100) = 64 * 100 ^ 4 := by norm_num [kappa, ringChar.eq (ZMod 2) 2]
    have log := logb_sq_le (x := d * 100) (by exact_mod_cast (by omega : 1 ≤ d * 100))
    rw [κ, show ((1 : ℕ) * d / (1 / 100) : ℝ) = d * 100 by simp, mul_pow]
    calc _ ≤ (C ^ 2 * (4 * (d * 100)) * (64 * 100 ^ 4) * n ^ 3 * d ^ 5 : ℝ) := by gcongr
      _ = _ := by push_cast; ring
  · norm_num at large ⊢
    linarith [Nat.cast_nonneg (α := ℝ) (Ψ target).rank]

/-- Setting a variable to 1 costs no gates. -/
theorem hasCircuit_dehomogenize {F : Type} [Field F] {n : ℕ} {s : ℝ} {f : MvPolynomial (Fin (n + 1)) F}
    (h : HasCircuit s f) : HasCircuit s (dehomogenize f) := by
  obtain ⟨C, size, rfl⟩ := h
  let wire {t : ℕ} : Fin (n + 1) ⊕ F ⊕ Fin t → Fin n ⊕ F ⊕ Fin t := Sum.elim (Fin.cases (.inr (.inl 1)) .inl) .inr
  let C' : ArithCircuit F (Fin n) Unit :=
    ⟨C.size, C.op, fun j => wire (C.left j), fun j => wire (C.right j), fun u => wire (C.out u)⟩
  have operand {t : ℕ} (v : Fin t → MvPolynomial (Fin (n + 1)) F) (v' : Fin t → MvPolynomial (Fin n) F)
      (e : ∀ i, v' i = dehomogenize (v i)) (o) : Sum.elim X (Sum.elim (algebraMap F _) v') (wire o) =
        dehomogenize (Sum.elim X (Sum.elim (algebraMap F _) v) o) := by
    rcases o with i | c | j
    · induction i using Fin.cases <;> simp [wire, dehomogenize]
    · exact (dehomogenize.commutes c).symm
    · exact e j
  have gates (j : Fin C.size) : C'.value (X (R := F)) j = dehomogenize (C.value X j) := by
    induction j using WellFoundedLT.induction with | _ j ih
    rw [ArithCircuit.value, ArithCircuit.value]
    have e := operand (t := j) (fun i => C.value X ⟨i, i.2.trans j.2⟩) (fun i => C'.value X ⟨i, i.2.trans j.2⟩)
      fun i => ih ⟨i, i.2.trans j.2⟩ i.2
    refine (congrArg₂ (C.op j).eval (e (C.left j)) (e (C.right j))).trans ?_
    cases C.op j
    exacts [(map_add _ _ _).symm, (map_sub _ _ _).symm, (map_mul _ _ _).symm]
  exact ⟨C', size, operand _ _ gates (C.out ())⟩

/-- Take the program of Theorem 1.1 in one more variable. -/
theorem all_polynomials_determinant : Statements.AllPolynomialsDeterminant := by
  intro F _ _ n d a δ h w
  have cone := isEasyCone_programs (F := F) (n := n + 1) { h with n_pos := n.succ_pos }
  have hκ := four_le_kappa (F := F) h.a_pos h.δ_pos h.δ_lt_one
  have hn : ((n + 1 : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast (by have := h.n_pos; omega : n + 1 ≤ 2 * n)
  refine IsEasyCone.barrier (X := dehomogenize.toLinearMap '' _) (v := 3)
    { subspace := ⟨restrictTotalDegree (Fin n) F d, inferInstance, Set.ext fun _ => (mem_restrictTotalDegree ..).symm⟩
      isCone := cone.isCone.image _
      subset := Set.image_subset_iff.2 fun _ hf => totalDegree_dehomogenize_le (cone.subset hf)
      one_le := cone.one_le
      ratio := (cone.ratio.image _).mono subset_rfl (fun _ => exists_dehomogenize_eq) le_rfl
      easy := fun f hf => ?_ } h.a_pos h.δ_pos h.δ_lt_one
  obtain ⟨g, hg, rfl⟩ := (image_sums _).superset hf
  have width : 96 * kappa F a δ * (n + 1 : ℕ) * d ^ 6 ≤ w :=
    calc _ ≤ 96 * kappa F a δ * (2 * n) * d ^ 6 := by gcongr
      _ = _ := by ring
  obtain ⟨circuit, det⟩ := circuit_and_determinant F (n + 1) d w g n.succ_pos (one_le_two.trans h.two_le_d)
    ((cone.easy g hg).mono width)
  refine ⟨(hasCircuit_dehomogenize circuit).mono ?_, fun k hk => ?_⟩
  · calc _ ≤ (6 * (2 * n) * d * w ^ 2 : ℝ) := by gcongr
      _ = _ := by ring
  · obtain ⟨L, degree, rfl⟩ := det k hk
    exact ⟨dehomogenize.mapMatrix L, fun i j => (totalDegree_bind₁_le (e := 1) (Fin.cases (by simp) (by simp)) (L i j)).trans
      (by simpa using degree i j), (AlgHom.map_det _ _).symm⟩

theorem forty_nine_percent_modulo_two : Statements.FortyNinePercentModuloTwo := by
  obtain ⟨C, onForms⟩ := forty_nine_percent_of_form
  refine ⟨C * 8, fun n d _ _ hn hd Ψ target degree => ?_⟩
  obtain ⟨target, form, rfl⟩ := exists_dehomogenize_eq degree
  obtain ⟨f, hf, easy, large⟩ := onForms (n + 1) d _ _ n.succ_pos hd (Ψ ∘ₗ dehomogenize.toLinearMap) target form
  refine ⟨dehomogenize f, totalDegree_dehomogenize_le hf, (hasCircuit_dehomogenize easy).mono ?_, large⟩
  calc _ ≤ (C * (2 * n : ℕ) ^ 3 * d ^ 6 : ℝ) := by gcongr; omega
    _ = _ := by push_cast; ring

/-- Take `q = 2` and `a = 1` in the matrix that shows Theorem 8.5 to be sharp. -/
theorem half_modulo_two : Statements.HalfModuloTwo := by
  intro n d s room
  obtain ⟨_, index, N, zero, target, form, pos, drop⟩ := exists_sharp_matrix (F := ZMod 2) le_rfl (by simp) room
  obtain ⟨Ψ, rank⟩ := N.exists_linear zero
  simp only [← rank] at pos drop
  refine ⟨_, _, Ψ ∘ₗ .pi fun i => lcoeff _ (index i), target, form, pos, fun f easy => (Nat.cast_le (α := ℝ)).1 ?_⟩
  have := drop f easy
  norm_num at this ⊢
  change (2 * (Ψ fun i => f.coeff (index i)).rank : ℝ) ≤ (Ψ fun i => target.coeff (index i)).rank
  linarith

/-- Since `g h = h g`, the columns of `g` and `h` are parallel. So all products share one column, and products span the
forms. -/
theorem column_times_row : Statements.ColumnTimesRow := by
  intro F _ n l _ _ Ψ column row product f form
  obtain ⟨u, shared⟩ : ∃ u, ∀ g ∈ forms n l F, ∀ h ∈ forms n l F, ∃ v, Ψ (g * h) = Matrix.vecMulVec u v := by
    by_cases! nonzero : ∃ h₀ ∈ forms n l F, ∃ j₀, row h₀ j₀ ≠ 0
    · obtain ⟨h₀, mem, j₀, ne⟩ := nonzero
      refine ⟨column h₀, fun g hg h hh => ⟨(row g j₀ / row h₀ j₀) • row h, Matrix.ext fun i j => ?_⟩⟩
      have swap : Ψ (g * h₀) i j₀ = Ψ (h₀ * g) i j₀ := by rw [mul_comm]
      simp only [product, hg, hh, mem, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul] at swap ⊢
      rw [eq_div_of_mul_eq ne swap]
      ring
    · exact ⟨0, fun g hg h hh => ⟨0, Matrix.ext fun i j => by simp [product g hg h hh, Matrix.vecMulVec_apply, nonzero h hh]⟩⟩
  have spanned : f ∈ homogeneousSubmodule (Fin n) F l * homogeneousSubmodule (Fin n) F l := by
    rwa [← homogeneousSubmodule_one_pow, ← pow_add, homogeneousSubmodule_one_pow]
  refine Matrix.rank_le_one_iff.2 ⟨u, Submodule.mul_induction_on spanned shared ?_⟩
  rintro g h ⟨v, hv⟩ ⟨v', hv'⟩
  exact ⟨v + v', by rw [map_add, hv, hv', Matrix.vecMulVec_add]⟩

theorem one_product_any_target : Statements.OneProductAnyTarget := by
  intro F _ _ n d _ _ hd Ψ target degree
  obtain ⟨target, form, rfl⟩ := exists_dehomogenize_eq degree
  obtain ⟨g, hg, h, hh, large⟩ := one_product F (n + 1) d _ _ hd (Ψ ∘ₗ dehomogenize.toLinearMap) target form
  exact ⟨_, _, totalDegree_dehomogenize_le hg, totalDegree_dehomogenize_le hh, by rwa [← map_mul]⟩

end RankBarrier
