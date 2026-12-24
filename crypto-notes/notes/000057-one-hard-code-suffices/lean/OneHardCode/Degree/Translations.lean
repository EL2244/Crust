import OneHardCode.Degree.Lines
import OneHardCode.Degree.Monomials
import Shared.LinearAlgebra.Rank

/-!
# Evaluation by translations

Put the symbols of a smooth code on the diagonal of a matrix. Translating the diagonal by `π`, and summing over the queries, gives
entry `π` of the table times the identity matrix. This depends on `π` only through two translation matrices. Their entries are
polynomials in `π`, and the terms of high degree add up to a matrix of low rank. So any table has low degree, up to low rank.

The paper proves this twice, for square matrices (Lemma 10.3) and for tall ones (Lemma 17.3). Here one statement serves both,
since it keeps the column space and the row space of the remainder apart.
-/

noncomputable section
namespace OneHardCode
open Complexity Fintype Matrix
open scoped Kronecker

/-! ## Families that stay of low rank in every combination -/

section
variable {Y U N Z : Type} [Fintype Y] [Fintype U] [Fintype N] {a b a' b' : ℕ}

/-- The family `Δ` behaves as if each member were the sum of one matrix in a fixed column space of dimension `a`, and one in a
fixed row space of dimension `b`. -/
def IsThin (Δ : Y → Matrix U U F2) (a b : ℕ) : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n] (f : Y → Matrix m n F2), (∑ y, f y ⊗ₖ Δ y).rank ≤ card m * a + card n * b

theorem IsThin.add {Δ Δ' : Y → Matrix U U F2} (h : IsThin Δ a b) (h' : IsThin Δ' a' b') :
    IsThin (fun y => Δ y + Δ' y) (a + a') (b + b') := fun m n _ _ f => by
  simp only [kronecker_add, Finset.sum_add_distrib]
  exact (rank_add_le _ _).trans ((Nat.add_le_add (h m n f) (h' m n f)).trans_eq (by ring))

theorem IsThin.sum (s : Finset Z) {Δ : Z → Y → Matrix U U F2} (h : ∀ ζ, IsThin (Δ ζ) a b) :
    IsThin (fun y => ∑ ζ ∈ s, Δ ζ y) (s.card * a) (s.card * b) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun m n _ _ f => by simp [rank_zero]
  | insert ζ s new ih =>
    simpa only [Finset.sum_insert new, Finset.card_insert_of_notMem new, Nat.succ_mul, Nat.add_comm (s.card * _)]
      using (h ζ).add ih

theorem IsThin.left {L : Matrix U N F2} (low : L.rank ≤ a) (A : Y → Matrix N U F2) : IsThin (fun y => L * A y) a 0 := by
  classical
  obtain ⟨B, C, rfl⟩ := rank_le_iff_exists_mul.1 low
  intro m n _ _ f
  refine (rank_le_card_iff_exists_mul.2 ⟨(1 : Matrix m m F2) ⊗ₖ B, ∑ y, f y ⊗ₖ (C * A y), ?_⟩).trans (by simp)
  simp only [Matrix.mul_sum, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]

theorem IsThin.right {R : Matrix N U F2} (low : R.rank ≤ b) (A : Y → Matrix U N F2) : IsThin (fun y => A y * R) 0 b := by
  classical
  obtain ⟨B, C, rfl⟩ := rank_le_iff_exists_mul.1 low
  intro m n _ _ f
  refine (rank_le_card_iff_exists_mul.2 ⟨∑ y, f y ⊗ₖ (A y * B), (1 : Matrix n n F2) ⊗ₖ C, ?_⟩).trans (by simp)
  simp only [Matrix.sum_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc]

/-- A few vectors can be sent to zero by a map onto a space that is not much smaller. -/
theorem exists_quotient [DecidableEq U] (L : Matrix Y N F2) (room : card U + card N ≤ card Y) :
    ∃ (P : Matrix U Y F2) (Q : Matrix Y U F2), P * L = 0 ∧ P * Q = 1 := by
  obtain ⟨v, independent⟩ := exists_linearIndependent_of_le_finrank (R := F2) (M := LinearMap.ker Lᵀ.mulVecLin) (n := card U)
    (by have := rank_le_card_height Lᵀ; rw [finrank_ker_mulVecLin]; omega)
  let P : Matrix U Y F2 := of fun u => (v (equivFin U u)).1
  have rows := (independent.map' _ (LinearMap.ker Lᵀ.mulVecLin).ker_subtype).comp _ (equivFin U).injective
  obtain ⟨Q, inverse⟩ := rank_eq_card_height_iff_exists_right_inverse.1 (LinearIndependent.rank_matrix (M := P) rows)
  refine ⟨P, Q, Matrix.ext fun u i => ?_, inverse⟩
  exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (congrFun (LinearMap.mem_ker.1 (v _).2) i)

end

namespace Translations
variable {ι V W N N' m n o : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {a b k k' : ℕ}

/-! ## Translation matrices -/

/-- All entries are polynomials of degree at most `k`. -/
def EntriesOfDegree (A : (ι → F2) → Matrix m n F2) (k : ℕ) : Prop := ∀ i j, HasDegreeLE (fun π => A π i j) k

omit [Fintype ι] [DecidableEq ι] in
theorem EntriesOfDegree.const (A : Matrix m n F2) : EntriesOfDegree (fun _ : ι → F2 => A) 0 := fun _ _ => HasDegreeLEIn.const _

omit [Fintype ι] [DecidableEq ι] in
theorem EntriesOfDegree.mul [Fintype n] {A : (ι → F2) → Matrix m n F2} {B : (ι → F2) → Matrix n o F2} (hA : EntriesOfDegree A k)
    (hB : EntriesOfDegree B k') : EntriesOfDegree (fun π => A π * B π) (k + k') :=
  fun i j => HasDegreeLEIn.sum (f := fun l π => A π i l * B π l j) fun l _ => HasDegreeLEIn.mul (hA i l) (hB l j)

/-- The permutation matrix of the translation by `π`. -/
def shift (π : ι → F2) : Matrix (ι → F2) (ι → F2) F2 := (Equiv.addRight π).permMatrix F2

omit [DecidableEq ι] in
theorem shift_apply (π u u' : ι → F2) : shift π u u' = if u + π = u' then 1 else 0 := by simp [shift]

/-- The columns are the truth tables of the monomials of degree at most `a`. -/
def lowMonomials (ι : Type) (a : ℕ) : Matrix (ι → F2) (Small ι a) F2 := of fun u A => ∏ i ∈ A.1, u i

/-- Expand the entry `∏ (π i + u i + (u' i + 1))`. A term of high degree in `π` has low degree in `u` or in `u'`. -/
theorem exists_truncated_shift (split : card ι ≤ a + b + k) : ∃ T, EntriesOfDegree T k ∧ ∀ π : ι → F2,
    ∃ (R : Matrix (Small ι a) (ι → F2) F2) (L : Matrix (ι → F2) (Small ι b) F2) (R' : Matrix (Small ι b) (ι → F2) F2),
      shift π + T π = lowMonomials ι a * R + L * R' := by
  let term (π : ι → F2) (J A : Finset ι) : Matrix (ι → F2) (ι → F2) F2 :=
    of fun u u' => (∏ i ∈ J, π i) * ((∏ i ∈ A, u i) * ∏ i ∈ (Finset.univ \ J) \ A, (u' i + 1))
  have expand (π) : shift π = ∑ J ∈ Finset.univ.powerset, ∑ A ∈ (Finset.univ \ J).powerset, term π J A := by
    ext u u'
    simp only [Matrix.sum_apply, term, of_apply, ← Finset.mul_sum, ← Finset.prod_add, shift_apply, ← F2.prod_add_add_one]
    exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply]; ring
  refine ⟨fun π => ∑ J ∈ Finset.univ.powerset.filter (·.card ≤ k), ∑ A ∈ (Finset.univ \ J).powerset, term π J A,
    fun u u' => ?_, fun π => ?_⟩
  · simp only [Matrix.sum_apply, term, of_apply]
    exact HasDegreeLEIn.sum fun J hJ => .sum fun A _ => ((HasDegreeLEIn.prod_coord J).mono (Finset.mem_filter.1 hJ).2).mul_const _
  let R' : Matrix (Small ι b) (ι → F2) F2 := of fun B u' => ∏ i ∈ B.1, (u' i + 1)
  let Low (M : Matrix (ι → F2) (ι → F2) F2) : Prop :=
    ∃ (R : Matrix (Small ι a) (ι → F2) F2) (L : Matrix (ι → F2) (Small ι b) F2), M = lowMonomials ι a * R + L * R'
  have sum (s : Finset (Finset ι)) (M) := Finset.sum_induction (s := s) M Low
    (fun _ _ ⟨R, L, e⟩ ⟨R₂, L₂, e₂⟩ => ⟨R + R₂, L + L₂, by rw [e, e₂, Matrix.mul_add, Matrix.add_mul, add_add_add_comm]⟩)
    ⟨0, 0, by simp⟩
  suffices Low _ from let ⟨R, L, e⟩ := this; ⟨R, L, R', e⟩
  rw [expand, ← Finset.sum_filter_add_sum_filter_not _ (fun J : Finset ι => J.card ≤ k), add_add_cancel_middle]
  refine sum _ _ fun J hJ => sum _ _ fun A hA => ?_
  have high := (Finset.mem_filter.1 hJ).2
  have one := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J)
  have two := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.1 hA)
  rw [Finset.card_univ] at one
  by_cases small : A.card ≤ a
  · refine ⟨of fun A' u' => if A' = ⟨A, small⟩ then (∏ i ∈ J, π i) * ∏ i ∈ (Finset.univ \ J) \ A, (u' i + 1) else 0, 0, ?_⟩
    ext u u'
    simp [term, Matrix.mul_apply, lowMonomials, mul_left_comm]
  · have other : ((Finset.univ \ J) \ A).card ≤ b := by omega
    refine ⟨0, of fun u B => if B = ⟨_, other⟩ then (∏ i ∈ J, π i) * ∏ i ∈ A, u i else 0, ?_⟩
    ext u u'
    simp [term, Matrix.mul_apply, R', mul_assoc]

/-- The matrix `M`, acting on the first part of the coordinates `σ`. -/
def spread (σ : V → (ι → F2) × W) (M : Matrix (ι → F2) N F2) : Matrix V (N × W) F2 := (M ⊗ₖ (1 : Matrix W W F2)).submatrix σ id

omit [Fintype ι] [DecidableEq ι] [Fintype W] in
theorem spread_add (σ : V → (ι → F2) × W) (M M' : Matrix (ι → F2) N F2) : spread σ (M + M') = spread σ M + spread σ M' := by
  rw [spread, add_kronecker]; rfl

omit [Fintype ι] [DecidableEq ι] in
theorem spread_mul [Fintype N] (σ : V → (ι → F2) × W) (M : Matrix (ι → F2) N F2) (M' : Matrix N N' F2) :
    spread σ (M * M') = spread σ M * M' ⊗ₖ (1 : Matrix W W F2) := by
  have product := mul_kronecker_mul M M' (1 : Matrix W W F2) (1 : Matrix W W F2)
  rw [Matrix.one_mul] at product
  rw [spread, product]
  rfl

/-- Conjugation by a translation matrix translates a diagonal. -/
theorem conjugate_diagonal [DecidableEq V] {σ : V → (ι → F2) × W} (injective : Function.Injective σ) (π : ι → F2)
    (w : (ι → F2) × W → F2) :
    spread σ (shift π) * diagonal w * (spread σ (shift π))ᵀ = diagonal fun v => w ((σ v).1 + π, (σ v).2) := by
  have entry (v z) : spread σ (shift π) v z = if ((σ v).1 + π, (σ v).2) = z then 1 else 0 := by
    by_cases e : (σ v).2 = z.2 <;> simp [spread, shift_apply, Matrix.one_apply, Prod.ext_iff, e]
  ext v v'
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply, entry, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases same : v = v'
  · simp [same]
  · rw [diagonal_apply_ne _ same, ite_eq_right, mul_zero]
    exact fun e => same (injective (Prod.ext (add_right_cancel (congrArg Prod.fst e)) (Prod.ext_iff.1 e).2)).symm

end Translations

open Translations in
/-- The indicator of `π = y`, times the identity, has degree `k + k'` in `π` up to a thin family. Passing to the quotient `U`
removes the part of the left remainder that lies in a fixed space. -/
theorem exists_low_degree_indicator {ι : Type} [Fintype ι] [DecidableEq ι] (code : SmoothCode (ι → F2)) (U : Type) [Fintype U]
    [DecidableEq U] {a b k k' e : ℕ} (left : card ι ≤ a + b + k) (right : card ι ≤ a + a + k')
    (room : card U + card code.Query * (card (Small ι a) * (card code.Point * e)) ≤ 2 ^ card ι * (card code.Point * e)) :
    ∃ T : (ι → F2) → (ι → F2) → Matrix U U F2, (∀ y u u', HasDegreeLE (fun π => T π y u u') (k + k')) ∧
      ∀ π, IsThin (fun y => (if π = y then 1 else 0) + T π y) (card code.Query * (card (Small ι b) * (card code.Point * e)))
        (card code.Query * (2 * (card (Small ι a) * (card code.Point * e)))) := by
  have := Classical.decEq code.Point
  let σ (ζ : code.Query) (v : (ι → F2) × code.Point × Fin e) := (v.1, code.scale ζ v.2.1 - code.place v.1, v.2.2)
  let D (y : ι → F2) := diagonal fun z : (ι → F2) × code.Point × Fin e => code.weight y (code.place z.1 + z.2.1)
  have injective (ζ) : Function.Injective (σ ζ) := Function.LeftInverse.injective
    (g := fun z => (z.1, (code.scale ζ).symm (z.2.1 + code.place z.1), z.2.2)) fun v => by simp [σ]
  -- With the full translation matrices the formula is exact.
  have decoded (π y) : ∑ ζ, spread (σ ζ) (shift π) * D y * (spread (σ ζ) (shift π))ᵀ = if π = y then 1 else 0 := by
    have point (u z) : code.place (u + π) + (z - code.place u) = code.place π + z := by rw [map_add]; abel
    ext v v'
    simp only [D, conjugate_diagonal (injective _), Matrix.sum_apply, diagonal_apply]
    by_cases same : v = v' <;> by_cases hit : π = y <;>
      simp only [σ, point, same, ite_true, ite_false, code.decodes, Finset.sum_const_zero] <;> simp [hit, same]
  -- Divide out the monomials of low degree, and truncate both translations.
  obtain ⟨P, Q, kills, inverse⟩ := exists_quotient (U := U)
    (of fun v (i : code.Query × Small ι a × code.Point × Fin e) => spread (σ i.1) (lowMonomials ι a) v i.2) (by simpa using room)
  replace kills (ζ) : P * spread (σ ζ) (lowMonomials ι a) = 0 := Matrix.ext fun u i => congrFun (congrFun kills u) (ζ, i)
  obtain ⟨T, degree, low⟩ := exists_truncated_shift left
  obtain ⟨T', degree', low'⟩ := exists_truncated_shift right
  clear_value σ D
  refine ⟨fun π y => ∑ ζ, P * spread (σ ζ) (T π) * D y * (spread (σ ζ) (T' π))ᵀ * Q, fun y u u' => ?_, fun π => ?_⟩
  · simp only [Matrix.sum_apply]
    refine HasDegreeLEIn.sum fun ζ _ => ?_
    have one : EntriesOfDegree (fun π => spread (σ ζ) (T π)) k := fun _ _ => HasDegreeLEIn.mul_const (degree _ _) _
    have two : EntriesOfDegree (fun π => (spread (σ ζ) (T' π))ᵀ) k' := fun _ _ => HasDegreeLEIn.mul_const (degree' _ _) _
    exact HasDegreeLEIn.mono (((((EntriesOfDegree.const P).mul one).mul (.const (D y))).mul two).mul (.const Q) u u') (by omega)
  -- The left truncation leaves few columns, and the right one few rows.
  obtain ⟨R, L, R', low⟩ := low π
  obtain ⟨R₂, L₂, R₂', low'⟩ := low' π
  have narrow {c} (ζ) (L : Matrix _ (Small ι c) F2) (R : Matrix _ (ι → F2) F2) :
      (spread (σ ζ) (L * R)).rank ≤ card (Small ι c) * (card code.Point * e) :=
    (rank_le_card_iff_exists_mul.2 ⟨_, _, spread_mul _ L R⟩).trans (by simp)
  have first (ζ) : (P * spread (σ ζ) (shift π + T π)).rank ≤ card (Small ι b) * (card code.Point * e) := by
    rw [low, spread_add, Matrix.mul_add, spread_mul, ← Matrix.mul_assoc, kills, Matrix.zero_mul, zero_add]
    exact (rank_mul_le_right _ _).trans (narrow _ _ _)
  have second (ζ) : ((spread (σ ζ) (shift π + T' π))ᵀ * Q).rank ≤ 2 * (card (Small ι a) * (card code.Point * e)) := by
    refine (rank_mul_le_left _ _).trans ?_
    rw [rank_transpose, low', spread_add, two_mul]
    exact (rank_add_le _ _).trans (Nat.add_le_add (narrow _ _ _) (narrow _ _ _))
  have thin := IsThin.sum Finset.univ fun ζ => (IsThin.left (first ζ) fun y => D y * (spread (σ ζ) (shift π))ᵀ * Q).add
    (.right (second ζ) fun y => P * spread (σ ζ) (T π) * D y)
  rw [Finset.card_univ, add_zero, zero_add] at thin
  refine (congrArg (IsThin · _ _) (funext fun y => ?_)).mp thin
  have compress : (if π = y then 1 else 0) = P * (∑ ζ, spread (σ ζ) (shift π) * D y * (spread (σ ζ) (shift π))ᵀ) * Q := by
    rw [decoded]; split_ifs <;> simp [inverse]
  rw [compress, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  simp only [spread_add, transpose_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [add_assoc, add_add_cancel_left]

end OneHardCode
