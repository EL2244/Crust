import WalkingOut.Codes.Action
import WalkingOut.Runs.PolynomialTime

/-!
# A code can be computed from any generator matrix

A machine, like a circuit, holds a code as its matrix in reduced row echelon form. The library's Gaussian elimination
gives a square matrix, in which each row stands at the position of its pivot. It remains to leave out the zero rows.

The field may vary with the parameter. The notation is explained in `Runs/PolynomialTime`.
-/

noncomputable section
namespace WalkingOut
open Complexity Cryptography Finset
open LinearCode (ofGenerator)
open SearchToDecision (exists_pivots isLeading_iff_pivot)

section
variable {F : Type} [Field F] {n k : ℕ}

instance [Coded F] : Coded (Code F n k) := .comap Code.matrix Code.matrix_injective

/-- The bits of a code have the same positions as those of its matrix. -/
instance [Bits F] [Coded (Idx F)] : Coded (Idx (Code F n k)) :=
  (inferInstance : Coded (Idx (Matrix (Fin k) (Fin n) F)))

/-- The matrix of a code consists of the nonzero rows of the library's square echelon form. -/
theorem Code.matrix_eq_nonzero_rows (x : Code F n k) : ∃ pivot : Fin k → Fin n, StrictMono pivot ∧
    (∀ j, echelon x.words j j ≠ 0 ↔ ∃ i, pivot i = j) ∧ x.matrix = (echelon x.words).submatrix pivot id := by
  obtain ⟨pivot, increasing, identity, before⟩ := exists_pivots x.isReducedRowEchelon_matrix x.rank_matrix
  have spans := x.ofGenerator_matrix
  have row (i) : x.matrix i ∈ x.words := spans.le (Submodule.subset_span ⟨i, rfl⟩)
  have entry (i i') : x.matrix i (pivot i') = if i = i' then 1 else 0 := congrFun₂ identity i i'
  have pivots (j) : IsPivot x.words j ↔ ∃ i, pivot i = j := by
    constructor
    · rintro ⟨v, mem, first⟩
      exact (isLeading_iff_pivot identity before j).1
        ⟨v, spans.ge mem, by simp [first j le_rfl], fun l lt => (first l lt.le).trans (ite_eq_right lt.ne)⟩
    · rintro ⟨i, rfl⟩
      refine ⟨_, row i, fun l le => ?_⟩
      obtain rfl | lt := le.eq_or_lt
      · simp [entry]
      · exact (before i l lt).trans (ite_eq_right lt.ne).symm
  refine ⟨pivot, increasing, fun j => ?_, funext fun i => ?_⟩
  · rw [← pivots]
    by_cases h : IsPivot x.words j
    · simp [h, echelon_pivot _ j h]
    · simp [h, echelon_of_not_isPivot _ h]
  · -- Two words of the code that agree on the pivots are equal.
    refine eq_of_eq_on_pivots _ (row i) (echelon_mem _ (pivot i)) fun j h => ?_
    obtain ⟨i', rfl⟩ := (pivots j).1 h
    simp [entry, echelon_pivot _ _ h, increasing.injective.eq_iff, eq_comm]

end

universe u
variable {α : Type u} {e : α → Complexity.Tree} {F : α → Type} [∀ a, Field (F a)] [∀ a, Coded (F a)] {n k : α → ℕ}
  {x : ∀ a, Code (F a) (n a) (k a)}

/-- An increasing sequence can be computed from its set of values: term `i` is the one with `i` values below it. -/
theorem ptime_of_strictMono {f : ∀ a, Fin (k a) → Fin (n a)} {values : ∀ a, Finset (Fin (n a))} (hn : PTime e n)
    (hk : PTime e k) (hvalues : PTime e values) (increasing : ∀ a, StrictMono (f a))
    (range : ∀ a j, j ∈ values a ↔ ∃ i, f a i = j) : PTime e f := by
  have below (a i) : #{l ∈ values a | l < f a i} = i.val := by
    rw [show values a = univ.image (f a) by ext; simp [range], filter_image,
      card_image_of_injective _ (increasing a).injective]
    simp [(increasing a).lt_iff_lt, filter_gt_eq_Iio]
  refine .lam (.fin hk) <| .of_unique
    (p := fun (x : Σ a, Fin (k a)) j => j ∈ values x.1 ∧ #{l ∈ values x.1 | l < j} = x.2.val)
    (.fin hn.weaken) (by ptime) fun ⟨a, i⟩ j => ?_
  constructor
  · rintro ⟨mem, count⟩
    obtain ⟨i', rfl⟩ := (range a j).1 mem
    exact congrArg (f a) (Fin.ext ((below a i').symm.trans count))
  · rintro rfl
    exact ⟨(range a _).2 ⟨i, rfl⟩, below a i⟩

@[ptime] theorem ptime_codeMatrix (hx : PTime e x) : PTime e fun a => (x a).matrix := hx

@[ptime] theorem bounded_code (field : Bounded e F) (hn : PTime e n) (hk : PTime e k) :
    Bounded e fun a => Code (F a) (n a) (k a) :=
  (Bounded.matrix (.fin hk) (.fin hn) field).of_codes (fun _ => Code.matrix) fun _ _ => rfl

@[ptime] theorem pspace_code [∀ a, Bits (F a)] [∀ a, Coded (Idx (F a))] (written : PSpace e F) (hn : PTime e n)
    (hk : PTime e k) : PSpace e fun a => Code (F a) (n a) (k a) :=
  pspace_comap (fun _ => Code.matrix) (pspace_matrix (.fin hk) (.fin hn) written) (ptime_codeMatrix .var) PTree.self.snd

variable [∀ a, Finite (F a)]

attribute [ptime] PRing.listed PRing.add PRing.mul

@[ptime] theorem pField_of_pRing (field : PRing e F) : PField e F := .of_listed field.listed field.add field.mul

/-- **Row reduction takes polynomial time.** -/
theorem ptime_of_generator {G : ∀ a, Matrix (Fin (k a)) (Fin (n a)) (F a)} (field : PRing e F) (hn : PTime e n)
    (hG : PTime e G) (spans : ∀ a, (x a).words = ofGenerator (G a)) : PTime e x := by
  classical
  obtain ⟨E, hE, square⟩ :
      ∃ E : ∀ a, Matrix (Fin (n a)) (Fin (n a)) (F a), PTime e E ∧ ∀ a, echelon (x a).words = E a :=
    ⟨_, PTime.echelon (pField_of_pRing field) (.fin hn) (by ptime) hG.rows, fun a => congrArg echelon (spans a)⟩
  choose pivot increasing pivots rows using fun a => square a ▸ (x a).matrix_eq_nonzero_rows
  have hpivot : PTime e pivot := ptime_of_strictMono (values := fun a => {j | E a j j ≠ 0}) hn
    (.of_listed_fin hG.rows.listed) (by ptime) increasing fun a j => by simpa using pivots a j
  exact (hE.submatrix hpivot (.lam (.fin hn) .var)).congr rows

end WalkingOut
