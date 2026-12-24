import Nechiporuk.RankBound
import Nechiporuk.Models.AlgebraicPrograms
import Nechiporuk.Polynomials.Minors
import Nechiporuk.Polynomials.Products
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Permanent

/-!
# The determinant (Theorems 7.1 and 1.2)

The block is a diagonal. Its assignments give all the principal minors, and products of 2κ - 1 minors span 2^(κ²)
dimensions. The proof is written for `weightedDet ε` with any non-zero coefficients `ε`. That covers the determinant and the
permanent, and a permutation of the columns only changes `ε`.
-/

noncomputable section

namespace Nechiporuk

open Finset MvPolynomial Submodule Real Filter

variable {K ι V W : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

namespace Determinant

/-- The matrix `M` with the bits `y` written on its diagonal. -/
def withDiagonal (M : Matrix V V K) (y : V → Bool) : Matrix V V K :=
  .of fun i j => if i = j then (if y i then 1 else 0) else M i j

/-- **Step 2: principal minors.** By Möbius inversion, each is a combination of the determinants for the various
diagonals. -/
theorem minor_eq_combination (ε : Equiv.Perm V → K) (L : Set V) : ∃ c : (V → Bool) → K, ∀ M : Matrix V V K,
    weightedDet ε (selectRows (withDiagonal M fun _ => false) L) = ∑ y, c y * weightedDet ε (withDiagonal M y) := by
  classical
  -- A row of the identity matrix is the difference of the two rows that a bit of the diagonal can produce.
  let c (i : V) (b : Bool) : K := if i ∈ L then (if b then 0 else 1) else (if b then 1 else -1)
  refine ⟨fun y => ∏ i, c i (y i), fun M => ?_⟩
  have row (i j) : selectRows (withDiagonal M fun _ => false) L i j = ∑ b, c i b * withDiagonal M (fun _ => b) i j := by
    by_cases hi : i ∈ L <;> by_cases h : i = j <;> simp_all [selectRows, withDiagonal, c]
  simp only [weightedDet, row, Fintype.prod_sum, smul_eq_mul, mul_sum, prod_mul_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun σ _ => mul_left_comm _ _ _

variable {κ κ' : ℕ}

/-- The entries that `S` marks among the first κ columns of a κ × κ' matrix. -/
def marked (S : Fin κ × Fin κ → Bool) : Set (Fin κ × Fin κ') := {e | ∃ h : e.2.1 < κ, S (e.1, ⟨e.2, h⟩)}

/-- Those of them that lie on one of the 2κ - 1 diagonals. -/
def markedOn (S : Fin κ × Fin κ → Bool) (δ : Fin (2 * κ - 1)) : Set (Fin κ × Fin κ') :=
  {e ∈ marked S | e.2.1 + (κ - 1) = e.1 + δ}

/-- **Step 3: a family of products.** φ_S is a product of principal minors, one for each diagonal of `S`. -/
def product {A : Type} [CommRing A] [Algebra K A] (ε : Equiv.Perm (Fin κ ⊕ Fin κ') → K) (S : Fin κ × Fin κ → Bool)
    (M : Matrix (Fin κ ⊕ Fin κ') (Fin κ ⊕ Fin κ') A) : A :=
  ∏ δ, weightedDet ε (selectRows M (touched (markedOn S δ)))

/-- Every marked entry lies on exactly one diagonal. -/
theorem sum_mirrorMonomial (S : Fin κ × Fin κ → Bool) :
    ∑ δ, mirrorMonomial (markedOn (κ' := κ') S δ) = mirrorMonomial (marked S) := by
  classical
  have once (e : Fin κ × Fin κ') : ∑ δ, (if e ∈ markedOn S δ then 1 else 0) = if e ∈ marked S then 1 else 0 := by
    split_ifs with h
    · have := h.1
      rw [Fintype.sum_eq_single ⟨e.2 + (κ - 1) - e.1, by omega⟩, ite_eq_left ⟨h, by dsimp only; omega⟩]
      exact fun δ ne => ite_eq_right fun on => ne (Fin.ext (by have := on.2; dsimp only; omega))
    · exact sum_eq_zero fun δ _ => ite_eq_right fun on => h on.1
  ext ⟨a | b, a' | b'⟩ <;> simp only [Finsupp.finsetSum_apply, mirrorMonomial_apply]
  exacts [by simp, once (a, b'), once (a', b), by simp]

/-- **Step 4: independence.** The leading monomial of φ_S spells out `S`, and is square-free. -/
theorem products_independent {ε : Equiv.Perm (Fin κ ⊕ Fin κ') → K} (hε : ∀ σ, ε σ ≠ 0) (le : κ ≤ κ') :
    LinearIndependent K fun S x => eval (cubePoint x) (product ε S (bipartiteMatrix K (Fin κ) (Fin κ'))) := by
  let w := entryWeight (fun a : Fin κ => (a.1 : ℤ)) (fun b : Fin κ' => (b.1 : ℤ)) (κ' ^ 2)
  have nonneg (e) : 0 ≤ w e := by
    refine sub_nonneg.2 (sq_le_sq' ?_ ?_) <;> rcases e with ⟨a | b, a' | b'⟩ <;>
      simp only [Sum.elim_inl, Sum.elim_inr] <;> omega
  have leading (S) : IsLeadingMonomial w (product ε S (bipartiteMatrix K _ _)) (mirrorMonomial (marked S)) := by
    rw [← sum_mirrorMonomial]
    exact .prod fun δ _ => isLeadingMonomial_minor hε (fun _ _ h => Fin.ext (Int.ofNat_inj.1 h))
      (fun _ _ h => Fin.ext (Int.ofNat_inj.1 h)) _ (δ := δ - (κ - 1)) fun a b h => by have := h.2; dsimp only at this; omega
  refine linearIndependent_on_cube nonneg leading fun S S' (h : mirrorMonomial _ = mirrorMonomial _) => funext fun e => ?_
  have := DFunLike.congr_fun h (.inl e.1, .inr (e.2.castLE le))
  simp [mirrorMonomial_apply, marked] at this
  grind

/-- **Many edges read the diagonal.** The variable of the program that holds the entry (i, j) is `entry (i, j)`. -/
theorem le_reads_diagonal [Fintype ι] {ε : Equiv.Perm (Fin κ ⊕ Fin κ') → K} (hε : ∀ σ, ε σ ≠ 0) (le : κ ≤ κ')
    (entry : (Fin κ ⊕ Fin κ') × (Fin κ ⊕ Fin κ') ≃ ι) (P : ArithmeticProgram K ι)
    (computes : ∀ x, P.value x = weightedDet ε (bitMatrix K (x ∘ entry))) :
    edgesNeeded (κ ^ 2) (2 * κ - 1 : ℕ) ≤ P.reads (Set.range fun i => entry (i, i)) := by
  classical
  set Y := Set.range fun i => entry (i, i) with hY
  have value (ρ y) : P.value (combine Y ρ fun v => y (entry.symm v).1) =
      weightedDet ε (withDiagonal (bitMatrix K (ρ ∘ entry)) y) := by
    refine (computes _).trans (congrArg _ (Matrix.ext fun i j => ?_))
    by_cases h : i = j <;> simp [bitMatrix, withDiagonal, combine_apply, hY, h]
  have minor (L) : (fun ρ => weightedDet ε (selectRows (withDiagonal (bitMatrix K (ρ ∘ entry)) fun _ => false) L)) ∈
      span K (Set.range fun y ρ => P.value (combine Y ρ y)) := by
    obtain ⟨c, hc⟩ := minor_eq_combination ε L
    refine span_mono (Set.range_comp_subset_range (fun (y : _ → Bool) v => y (entry.symm v).1) _) ?_
    exact (mem_span_range_iff_exists_fun K).2 ⟨c, funext fun ρ => by simp [hc, value]⟩
  have := P.le_reads Y (J := Fin (2 * κ - 1))
    (v := fun S ρ => product ε S (withDiagonal (bitMatrix K (ρ ∘ entry)) fun _ => false)) (fun S => ?_) ?_
  · simpa [sq] using this
  · -- The products of minors lie in the column space of M_r.
    simpa only [Finset.prod_fn, product] using prod_mem_span_prod fun δ => minor (touched (markedOn S δ))
  · -- They are independent already on the matrices (0 B; C 0).
    refine .of_comp (LinearMap.funLeft K K fun (x : _ → Bool) v =>
      (entry.symm v).1.isLeft != (entry.symm v).2.isLeft && x (entry.symm v)) ?_
    convert products_independent hε le using 1
    ext S x
    simp only [Function.comp_apply, LinearMap.funLeft_apply, product, weightedDet, map_prod, map_sum, smul_eval,
      smul_eq_mul]
    refine prod_congr rfl fun δ _ => sum_congr rfl fun σ _ => congrArg _ (prod_congr rfl fun i _ => ?_)
    generalize σ i = j
    simp only [selectRows, withDiagonal, bitMatrix, bipartiteMatrix, Matrix.of_apply, Function.comp_apply,
      Equiv.symm_apply_apply, apply_ite (eval _), map_zero, map_one, eval_X, cubePoint]
    grind

/-- Permuting the rows and the columns only permutes the coefficients. -/
theorem weightedDet_submatrix (ε : Equiv.Perm W → K) (M : Matrix W W K) (rows columns : V ≃ W) :
    weightedDet (ε ∘ Equiv.equivCongr rows columns) (M.submatrix rows columns) = weightedDet ε M :=
  Fintype.sum_equiv (Equiv.equivCongr rows columns) _ _ fun _ => congrArg _ (Fintype.prod_equiv rows _ _ (by simp))

/-- **Step 1: blocks.** The `k` cyclic diagonals are disjoint, and each is the main diagonal for some order of the
columns. -/
theorem le_size {k : ℕ} (hk : 2 ≤ k) {ε : Equiv.Perm (Fin k) → K} (hε : ∀ σ, ε σ ≠ 0)
    (P : ArithmeticProgram K (Fin k × Fin k)) (computes : ∀ x, P.value x = weightedDet ε (bitMatrix K x)) :
    k * edgesNeeded ((k / 2 : ℕ) ^ 2) (2 * (k / 2 : ℕ) - 1) ≤ P.size := by
  have : NeZero k := ⟨by omega⟩
  let rows : Fin (k / 2) ⊕ Fin (k - k / 2) ≃ Fin k := Fintype.equivOfCardEq (by simp; omega)
  let columns (d : Fin k) := rows.trans (Equiv.addRight d)
  have := P.card_mul_le_size (fun d : Fin k => Set.range fun i => (rows i, rows i + d)) ?_ fun d =>
    le_reads_diagonal (fun _ => hε _) (by omega) (rows.prodCongr (columns d)) P fun x =>
      (computes x).trans (weightedDet_submatrix ε _ rows (columns d)).symm
  · rwa [Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_one] at this
  · rintro d d' _ ⟨i, rfl⟩ ⟨i', h⟩
    obtain ⟨row, column⟩ := Prod.mk.inj h
    exact (add_left_cancel (row ▸ column)).symm

end Determinant

/-- **Theorem 7.1.** -/
theorem determinant_exactly : DeterminantExactly := by
  rintro K _ k P hk (det | per)
  · refine Determinant.le_size hk (ε := fun σ => ((Equiv.Perm.sign σ : ℤ) : K)) (fun σ => ?_) P fun x => ?_
    · obtain h | h := Int.units_eq_one_or (Equiv.Perm.sign σ) <;> simp [h]
    · rw [det, ← Matrix.det_transpose, Matrix.det_apply']
      rfl
  · refine Determinant.le_size hk (ε := fun _ => 1) (fun _ => one_ne_zero) P fun x => ?_
    simp [per, Matrix.permanent_apply', weightedDet]

/-- **Theorem 1.2.** On matrices of zeros and ones, an algebraic program is an arithmetic program with one labelled edge for
each occurrence. -/
theorem determinant_is_hard : DeterminantIsHard := by
  have large : ∀ᶠ k : ℕ in atTop, 2 ≤ k ∧
      1 / 20 * (k : ℝ) ^ (5 / 2 : ℝ) ≤ k * (0.27 * ((k / 2 : ℕ) : ℝ) ^ 2 / √(2 * (k / 2 : ℕ) - 1) - 1) := by growth
  refine ⟨1 / 20, by norm_num, large.mono fun k ⟨hk, bound⟩ K _ P computes => bound.trans ?_⟩
  rw [← P.size_toArithmetic]
  refine determinant_exactly K k P.toArithmetic hk (.inl fun x => ?_)
  rw [P.value_toArithmetic, computes, AlgHom.map_det]
  exact congrArg _ (Matrix.ext fun i j => by simp [bitMatrix, cubePoint])

end Nechiporuk
