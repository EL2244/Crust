import AC0OfParities.ExplicitBounds
import AC0OfParities.Asymptotics
import Shared.Algebra.MvPolynomial.Quadratic
import Shared.LinearAlgebra.RankBlocks

/-!
# Quadratic polynomials (Section 8.2)

By Dickson's theorem, a quadratic polynomial is `∑ j, a j * b j + l`, where the `a j`, `b j` and `l` are affine, and the
`2m` functions `a j` and `b j` can be set freely without changing `l`. So the inputs fall into parallel affine subspaces, on each
of which the polynomial is inner product or its negation. A parity is still a parity on such a subspace, and a circuit does as
well on one of them as it does on average.
-/

namespace AC0OfParities

open Filter Finset Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {m s h : ℕ}

section Dickson

variable {f l : (V → ZMod 2) → ZMod 2} {a b : Fin m → (V → ZMod 2) → ZMod 2}

/-- Through each point `x` there is an affine subspace `Φ x` on which `f` is inner product plus a constant. A uniform point
of the subspace through a uniform point is uniform. -/
theorem exists_subspaces (form : DicksonForm f a b l) :
    ∃ Φ : (V → ZMod 2) → (Fin m ⊕ Fin m → ZMod 2) → V → ZMod 2,
      (∀ x i, HasDegreeLE (Φ x · i) 1) ∧ (∀ x z, f (Φ x z) = IP m z + l x) ∧
      ∀ φ, (unif _).ex φ = (unif _).ex fun x => (unif _).ex fun z => φ (Φ x z) := by
  -- The direction `u k` flips the `k`-th of the `2m` functions, and changes neither the others nor `l`.
  choose u au bu lu using fun k : Fin m ⊕ Fin m =>
    form.free 0 (fun j => a j 0 + if k = .inl j then 1 else 0) fun j => b j 0 + if k = .inr j then 1 else 0
  refine ⟨fun x z => x + ∑ k, (z k - Sum.elim a b k x) • u k, fun x i => ?_, fun x z => ?_, fun φ => ?_⟩
  · simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (HasDegreeLEIn.const _).add (.sum fun k _ => ((hasDegreeLE_apply k).sub (.const _)).mul_const _)
  · simp [form.eq, IP, (form.affine_left _).apply_add_sum, (form.affine_right _).apply_add_sum, form.affine.apply_add_sum,
      au, bu, lu, -Fintype.sum_sum_type]
  calc (unif _).ex φ
      = (unif (Fin m ⊕ Fin m → ZMod 2)).ex fun z => (unif _).ex fun x => φ (x + ∑ k, z k • u k) := by
        simp only [ex_unif_comp (law_add_right _) φ, Law.ex_const]
    _ = _ := (Law.ex_comm ..).trans <| Law.ex_congr _ fun x =>
        (ex_unif_equiv (Equiv.subRight (Sum.elim a b · x)) fun z => φ (x + ∑ k, z k • u k)).symm

/-- A circuit for `f` gives one for inner product that is at least as good. -/
theorem exists_circuit_for_IP (form : DicksonForm f a b l) {C : (V → ZMod 2) → ZMod 2} (hC : HasCircuit (parities V) C s h) :
    ∃ C', HasCircuit (parities _) C' s h ∧ advantage C f ≤ advantage C' (IP m) := by
  obtain ⟨Φ, affine, restricts, uniform⟩ := exists_subspaces form
  obtain ⟨x, best⟩ := (unif _).exists_ex_le fun x => |(unif _).ex fun z => bitSign (C (Φ x z)) * bitSign (f (Φ x z))|
  refine ⟨_, hC.comp (Φ x) fun p hp => HasDegreeLEIn.comp_affine hp (affine x), ?_⟩
  rw [advantage_eq, advantage_eq, uniform]
  refine div_le_div_of_nonneg_right (((Law.abs_ex_le _ _).trans best).trans_eq ?_) zero_le_two
  simp only [restricts, bitSign_add, ← mul_assoc, Law.ex_mul_const, abs_mul, abs_bitSign, mul_one]

/-- Theorem 6.1 holds for a Dickson form with `m` products. -/
theorem hard_of_dicksonForm (form : DicksonForm f a b l) (pos : 1 ≤ m) : Hard (parities V) f (2 * m) := by
  intro C ℓ h w hℓ hw hC
  obtain ⟨C', hC', le⟩ := exists_circuit_for_IP form hC
  obtain ⟨mask, matching, vote⟩ := hard_for_parities m pos C' ℓ h w hℓ hw hC'
  exact ⟨le.trans mask, le.trans matching, fun t two ht => le.trans (vote t two ht)⟩

/-- Each product adds at most 2 to the rank. -/
theorem rank_le_of_dicksonForm (form : DicksonForm f a b l) : (symplecticMatrix f).rank ≤ 2 * m := by
  let slope (p : (V → ZMod 2) → ZMod 2) (i : V) := p (Pi.single i 1) - p 0
  refine (rank_le_card_of_eq_sum univ (slope ∘ Sum.elim a b) (slope ∘ Sum.elim b a) fun i j => ?_).trans (by simp [two_mul])
  have linear : ∀ p q r t u v w : ZMod 2, p + (u + (v - w)) + (q + u) + (r + v) + (t + w) = p + q + r + t := by decide
  have product : ∀ p q r u v w : ZMod 2,
      (p + (q - r)) * (u + (v - w)) + p * u + q * v + r * w = (p - r) * (v - w) + (u - w) * (q - r) := by decide
  simp only [symplecticMatrix, of_apply, form.eq, form.affine.apply_add, linear, Fintype.sum_sum_type, ← sum_add_distrib,
    (form.affine_left _).apply_add, (form.affine_right _).apply_add, product]
  rfl

/-- The Fourier coefficient at the linear part of `l` has magnitude `2 ^ -m`. -/
theorem exists_coeffAt_of_dicksonForm (form : DicksonForm f a b l) :
    ∃ y, |Cube.coeffAt (fun z => bitSign (f z)) y| = 1 / 2 ^ m := by
  have sum : (2 : ℝ) ^ m * ∑ z, bitSign (f z) * bitSign (l z) = 2 ^ Fintype.card V := by
    simpa [bitSign_mul_bitSign] using congrArg (Int.cast : ℤ → ℝ) form.correlation
  have correlation : ((unif _).ex fun z => bitSign (f z) * bitSign (l z)) = 1 / 2 ^ m := by
    rw [Cube.sum_eq_two_pow_mul_ex] at sum
    field_simp at sum ⊢
    linarith
  obtain ⟨y, c, eq⟩ := hasDegreeLEIn_one_iff.1 form.affine
  refine ⟨y, ?_⟩
  rw [← abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ m), ← correlation]
  simp only [eq, bitSign_add, ← mul_assoc, Law.ex_mul_const, abs_mul, abs_bitSign, mul_one, Cube.coeffAt, dotProduct]

end Dickson

/-- The first claim of Corollary 8.2, for any set of variables. -/
theorem hard_of_rank_pos {f : (V → ZMod 2) → ZMod 2} (quadratic : f ∈ polynomials V 2) (pos : 0 < (symplecticMatrix f).rank) :
    Hard (parities V) f (symplecticMatrix f).rank := by
  obtain ⟨m, a, b, l, form⟩ := HasDegreeLE.exists_dicksonForm quadratic
  have rank := rank_le_of_dicksonForm form
  exact (hard_of_dicksonForm form (by omega)).mono (Nat.cast_pos.2 pos) (by exact_mod_cast rank)

/-- **Corollary 8.2**, first claim. -/
theorem quadratics_are_hard : QuadraticsAreHard := fun _ _ => hard_of_rank_pos

/-- **Corollary 8.2**, second claim. -/
theorem large_fourier_coefficient : LargeFourierCoefficient := by
  intro N ℓ h hℓ f quadratic circuit
  obtain ⟨m, a, b, l, form⟩ := HasDegreeLE.exists_dicksonForm quadratic
  obtain ⟨y, coefficient⟩ := exists_coeffAt_of_dicksonForm form
  refine ⟨y, (one_div_pow_le_one_div_pow_of_le one_le_two ?_).trans coefficient.ge⟩
  obtain rfl | pos := m.eq_zero_or_pos
  · exact Nat.zero_le _
  have few : 2 * m ≤ 16 * (10 * ℓ ^ 2) ^ (2 * h) := by exact_mod_cast (hard_of_dicksonForm form pos).le_of_hasCircuit hℓ circuit
  omega

theorem fourier_conjecture_for_quadratics : FourierConjectureForQuadratics := by
  refine fun h => ⟨8 * h + 1, fun k => ?_⟩
  have large : ∀ᶠ N : ℕ in atTop, 8 * (10 * (Nat.log 2 N ^ 2) ^ 2) ^ (2 * h) ≤ Nat.log 2 N ^ (8 * h + 1) := by growth
  filter_upwards [eventually_size_le k, large] with N size large f quadratic circuit
  obtain ⟨y, coefficient⟩ := large_fourier_coefficient N _ h size.1 f quadratic (circuit.mono size.2 le_rfl)
  exact ⟨y, (one_div_pow_le_one_div_pow_of_le one_le_two large).trans coefficient⟩

/-! ## Multiplication in a finite field -/

/-- The bilinear form `xᵀ M y`, as a function of all the bits. -/
def bilinearForm (M : Matrix V V (ZMod 2)) (z : V ⊕ V → ZMod 2) : ZMod 2 := z ∘ .inl ⬝ᵥ M *ᵥ z ∘ .inr

omit [DecidableEq V] in
theorem bilinearForm_mem (M : Matrix V V (ZMod 2)) : bilinearForm M ∈ polynomials _ 2 :=
  HasDegreeLEIn.sum fun i _ => (hasDegreeLE_apply _).mul (.sum fun j _ => (hasDegreeLE_apply (Sum.inr j)).const_mul (M i j))

/-- As a quadratic polynomial, a bilinear form has twice the rank of its matrix. -/
theorem rank_bilinearForm (M : Matrix V V (ZMod 2)) : (symplecticMatrix (bilinearForm M)).rank = 2 * M.rank := by
  have blocks : symplecticMatrix (bilinearForm M) = fromBlocks 0 M Mᵀ 0 := by
    ext (i | i) (j | j) <;> simp [symplecticMatrix, bilinearForm, dotProduct, mulVec, Pi.single_apply]
  have swap : (fromBlocks 0 M Mᵀ 0).submatrix (Equiv.refl _) (Equiv.sumComm V V) = fromBlocks M 0 0 Mᵀ :=
    fromBlocks_submatrix_sum_swap_right ..
  rw [blocks, ← rank_submatrix _ (.refl _) (.sumComm V V), swap, rank_fromBlocks_zero_zero, rank_transpose, two_mul]

/-- Inner product itself has rank `2m`. -/
theorem rank_IP (m : ℕ) : (symplecticMatrix (IP m)).rank = 2 * m := by
  have : IP m = bilinearForm 1 := funext fun z => by simp [IP, bilinearForm, dotProduct]
  rw [this, rank_bilinearForm, rank_one, Fintype.card_fin]

/-- In any coordinates `e` on a field with `2 ^ m` elements, every output bit of multiplication has rank `2m`, and so is
as hard as inner product. An output bit is any nonzero linear function `φ` of the product. -/
theorem field_multiplication_is_hard {K : Type} [Field K] [Algebra (ZMod 2) K] (e : (Fin m → ZMod 2) ≃ₗ[ZMod 2] K)
    (φ : K →ₗ[ZMod 2] ZMod 2) (hφ : φ ≠ 0) (pos : 1 ≤ m) :
    let f (z : Fin m ⊕ Fin m → ZMod 2) := φ (e (z ∘ .inl) * e (z ∘ .inr))
    (symplecticMatrix f).rank = 2 * m ∧ Hard (parities _) f (2 * m) := by
  let M := LinearMap.BilinForm.toMatrix' (((LinearMap.mul (ZMod 2) K).compl₁₂ e.toLinearMap e.toLinearMap).compr₂ φ)
  have bilinear (x y) : φ (e x * e y) = x ⬝ᵥ M *ᵥ y := by rw [← toBilin'_apply', toBilin'_toMatrix']; rfl
  -- The products with a nonzero element fill the field, and `φ` does not vanish on all of them.
  have full : M.rank = Fintype.card (Fin m) := rank_eq_card_width_iff.2 fun y zero => by
    by_contra ne
    refine hφ (LinearMap.ext fun c => ?_)
    simpa [zero, div_mul_cancel₀ c (e.map_ne_zero_iff.2 ne)] using bilinear (e.symm (c / e y)) y
  intro f
  have rank : (symplecticMatrix (bilinearForm M)).rank = 2 * m := by rw [rank_bilinearForm, full, Fintype.card_fin]
  rw [show f = bilinearForm M from funext fun z => bilinear _ _]
  exact ⟨rank, by simpa [rank] using hard_of_rank_pos (bilinearForm_mem M) (by omega)⟩

end AC0OfParities
