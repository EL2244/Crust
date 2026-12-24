import LogDepthKeys.Programs.Basic

/-!
# The determinant has a small program

The paper cites this from Mahajan and Vinay. Here it comes from a recurrence without division. Switch on the rows of `A`
one at a time, and follow the determinant and the adjugate of `1 + X A`. Each of their coefficients is a sum of lower
coefficients times entries of `A`, so these coefficients can be the nodes of a program. The last of them is `det A`.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Finset Polynomial

namespace Determinant

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) F2)

/-- `1 + X A`, with only the first `k` rows of `A` switched on. -/
def pencil (k : ℕ) : Matrix (Fin n) (Fin n) F2[X] :=
  .of fun i j => (if i = j then 1 else 0) + if i.val < k then X * C (A i j) else 0

/-- An entry of `X A` times the adjugate of the pencil. -/
def shifted (k : ℕ) (i j : Fin n) : F2[X] := if i.val < k then X * ∑ l, C (A i l) * (pencil A k).adjugate l j else 0

theorem pencil_zero : pencil A 0 = 1 := Matrix.ext fun i j => by simp [pencil, Matrix.one_apply]

/-- A matrix times its adjugate is its determinant. -/
theorem adjugate_pencil (k : ℕ) (i j : Fin n) :
    (pencil A k).adjugate i j = (if i = j then (pencil A k).det else 0) - shifted A k i j := by
  have product := congrFun (congrFun (Matrix.mul_adjugate (pencil A k)) i) j
  have entry (l) : pencil A k i l = (if i = l then 1 else 0) + if i.val < k then X * C (A i l) else 0 := rfl
  simp only [Matrix.mul_apply, entry, add_mul, sum_add_distrib] at product
  rw [eq_sub_iff_add_eq, shifted]
  by_cases on : i.val < k <;> simpa [on, Matrix.one_apply, mul_sum, mul_assoc, mul_left_comm X] using product

/-- A diagonal entry of the adjugate is the determinant with that row switched off. -/
theorem det_pencil_succ (k : Fin n) : (pencil A (k + 1)).det = (pencil A k).det + shifted A (k + 1) k k := by
  have off : (pencil A (k + 1)).adjugate k k = (pencil A k).det := by
    rw [Matrix.adjugate_apply]
    refine congrArg _ (Matrix.ext fun i j => ?_)
    by_cases hi : i = k
    · simp [pencil, hi, Pi.single_apply, eq_comm]
    · have : i.val < k + 1 ↔ i.val < k := by have := Fin.val_ne_of_ne hi; omega
      simp only [Matrix.updateRow_apply, ite_eq_right hi, pencil, Matrix.of_apply, this]
  rw [← off, adjugate_pencil, ite_eq_left rfl, sub_add_cancel]

/-- The top coefficient of `det (1 + X A)` is `det A`. -/
theorem coeff_det_pencil : (pencil A n).det.coeff n = A.det := by
  have all : pencil A n = (X : F2[X]) • A.map C + (1 : Matrix (Fin n) (Fin n) F2).map C :=
    Matrix.ext fun i j => by simp [pencil, Matrix.one_apply, add_comm]
  simpa only [all, Fintype.card_fin] using coeff_det_X_add_C_card A 1

variable {Y : Type} {A : Y → Matrix (Fin n) (Fin n) F2} {V : Submodule F2 (Y → F2)} {t : ℕ}

/-- A coefficient of the determinant is a sum of the same coefficient of shifted entries. -/
theorem coeff_det_mem (const : ∀ c, (fun _ => c) ∈ V)
    (h : ∀ k ≤ n, ∀ i j, (fun y => (shifted (A y) k i j).coeff t) ∈ V) {k : ℕ} (hk : k ≤ n) :
    (fun y => (pencil (A y) k).det.coeff t) ∈ V := by
  induction k with
  | zero => simpa only [pencil_zero] using const _
  | succ k ih =>
    simp only [det_pencil_succ _ ⟨k, hk⟩, coeff_add]
    exact V.add_mem (ih (by omega)) (h _ hk _ _)

/-- So is a coefficient of the adjugate. -/
theorem coeff_adjugate_mem (const : ∀ c, (fun _ => c) ∈ V)
    (h : ∀ k ≤ n, ∀ i j, (fun y => (shifted (A y) k i j).coeff t) ∈ V) {k : ℕ} (hk : k ≤ n) (i j : Fin n) :
    (fun y => ((pencil (A y) k).adjugate i j).coeff t) ∈ V := by
  simp only [adjugate_pencil, coeff_sub]
  refine V.sub_mem ?_ (h k hk i j)
  by_cases hij : i = j
  · simpa only [ite_eq_left hij] using coeff_det_mem const h hk
  · simpa only [ite_eq_right hij] using const _

/-- One layer of nodes for each power of `X`. -/
theorem exists_nodes {S : Set (Y → F2)} {N : ℕ} (hA : ∀ i j, HasProgram S N fun y => A y i j) (t : ℕ) :
    ∃ V, Nodes S (t * ((n + 1) * n ^ 3 * N)) V ∧ ∀ k ≤ n, ∀ i j, (fun y => (shifted (A y) k i j).coeff t) ∈ V := by
  induction t with
  | zero =>
    refine ⟨_, Nodes.start.mono (Nat.zero_le _), fun k _ i j => ?_⟩
    have zero (y : Y) : (shifted (A y) k i j).coeff 0 = 0 := by rw [shifted]; split_ifs <;> simp
    simp only [zero]
    exact zero_mem _
  | succ t ih =>
    obtain ⟨V, nodes, old⟩ := ih
    obtain ⟨V', nodes', -, new⟩ := nodes.layer (univ : Finset (Fin (n + 1) × Fin n × Fin n × Fin n))
      (fun p _ => coeff_adjugate_mem nodes.const_mem old p.1.is_le p.2.2.1 p.2.2.2) fun p => hA p.2.1 p.2.2.1
    refine ⟨V', nodes'.mono (le_of_eq ?_), fun k hk i j => ?_⟩
    · simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
      ring
    by_cases on : i.val < k
    · simp only [shifted, ite_eq_left on, coeff_X_mul, finsetSum_coeff, coeff_C_mul, mul_comm (A _ _ _)]
      exact fun_sum_mem fun l _ => new (⟨k, Nat.lt_succ_of_le hk⟩, i, l, j) (mem_univ _)
    · simp only [shifted, ite_eq_right on]
      exact nodes'.const_mem _

end Determinant

/-- The determinant of a matrix with fewer than `m` rows has a program of size `m ^ 5` in its entries. -/
theorem HasProgram.det {Y : Type} {S : Set (Y → F2)} {n m N : ℕ} {A : Y → Matrix (Fin n) (Fin n) F2} (hn : n < m)
    (hA : ∀ i j, HasProgram S N fun y => A y i j) : HasProgram S (m ^ 5 * N) fun y => (A y).det := by
  obtain ⟨V, nodes, mem⟩ := Determinant.exists_nodes hA n
  refine ⟨V, nodes.mono ?_, ?_⟩
  · calc _ ≤ m * (m * m ^ 3 * N) := by gcongr; omega
      _ = _ := by ring
  · simpa only [Determinant.coeff_det_pencil] using Determinant.coeff_det_mem nodes.const_mem mem le_rfl

end LogDepthKeys
