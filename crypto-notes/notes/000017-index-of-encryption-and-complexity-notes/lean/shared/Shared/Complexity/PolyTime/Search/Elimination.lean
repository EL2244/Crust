import Shared.LinearAlgebra.Subspaces
import Shared.Complexity.PolyTime.Calculus.Matrix

/-! Gaussian elimination over any field with computed operations: solving linear systems, kernels, inverses and bases. -/

noncomputable section

namespace Complexity

universe u v

open Matrix

section Algorithm
variable {ι κ μ K : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Field K] (A : Matrix ι κ K)

/-- Improves the partial inverse `G` of `A` by a pivot at `(i, j)` in the remainder `A - A G A`. If that entry is zero,
nothing changes. -/
def pivotStep (j : κ) (G : Matrix κ ι K) (i : ι) : Matrix κ ι K :=
  G + (1 - G * A) * (Matrix.of fun j' i' => if j' = j then if i' = i then ((A - A * G * A) i j)⁻¹ else 0 else 0) * (1 - A * G)

theorem remainder_pivotStep (j : κ) (G : Matrix κ ι K) (i i' : ι) (j' : κ) :
    (A - A * pivotStep A j G i * A) i' j' =
      (A - A * G * A) i' j' - (A - A * G * A) i' j * ((A - A * G * A) i j)⁻¹ * (A - A * G * A) i j' := by
  have key (U : Matrix κ ι K) : A - A * (G + (1 - G * A) * U * (1 - A * G)) * A =
      (A - A * G * A) - (A - A * G * A) * U * (A - A * G * A) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_assoc]
    abel
  rw [pivotStep, key]
  generalize A - A * G * A = E
  simp [Matrix.mul_apply]

/-- After the pivots of column `j` at the rows `l`, which include all rows at which it is not zero, that column of the
remainder is zero. A column that was zero stays so. -/
private theorem column_cleared (j j' : κ) (l : List ι) (G : Matrix κ ι K)
    (h : ∀ i, (A - A * G * A) i j' ≠ 0 → j' = j ∧ i ∈ l) (i : ι) : (A - A * l.foldl (pivotStep A j) G * A) i j' = 0 := by
  induction l generalizing G with
  | nil => exact by_contra fun ne => nomatch (h i ne).2
  | cons k l ih =>
    refine ih _ fun i ne => ?_
    rw [remainder_pivotStep] at ne
    generalize A - A * G * A = E at h ne
    by_cases zero : E k j' = 0
    · rw [zero, mul_zero, sub_zero] at ne
      exact ⟨(h i ne).1, (List.mem_cons.1 (h i ne).2).resolve_left fun eq => ne (eq ▸ zero)⟩
    · obtain rfl := (h k zero).1
      simp [zero] at ne

variable [Coded ι] [Coded κ]

/-- A generalized inverse: it satisfies `A G A = A`, so that `G b` solves `A x = b` whenever anything does. -/
def genInverse : Matrix κ ι K := (allOf κ).foldl (fun G j => (allOf ι).foldl (fun G i => pivotStep A j G i) G) 0

theorem mul_genInverse_mul : A * genInverse A * A = A := by
  have all (j' : κ) (l : List κ) (G : Matrix κ ι K) (h : j' ∈ l ∨ ∀ i, (A - A * G * A) i j' = 0) (i) :
      (A - A * l.foldl (fun G j => (allOf ι).foldl (pivotStep A j) G) G * A) i j' = 0 := by
    induction l generalizing G with
    | nil => exact h.resolve_left nofun i
    | cons j l ih =>
      rw [List.mem_cons, or_right_comm] at h
      exact ih _ (h.symm.imp_right fun h => column_cleared A j j' _ G fun i ne =>
        ⟨h.resolve_right fun zero => ne (zero i), mem_allOf i⟩)
  exact (sub_eq_zero.1 (Matrix.ext fun i j => all j _ 0 (.inl (mem_allOf j)) i)).symm

theorem mulVec_genInverse {b : ι → K} (h : ∃ x, A *ᵥ x = b) : A *ᵥ (genInverse A *ᵥ b) = b := by
  obtain ⟨x, rfl⟩ := h
  rw [mulVec_mulVec, mulVec_mulVec, mul_genInverse_mul]

theorem vecMul_genInverse {b : κ → K} (h : ∃ x, x ᵥ* A = b) : (b ᵥ* genInverse A) ᵥ* A = b := by
  obtain ⟨x, rfl⟩ := h
  rw [vecMul_vecMul, vecMul_vecMul, ← Matrix.mul_assoc, mul_genInverse_mul]

theorem mul_genInverse {B : Matrix ι μ K} (h : ∃ X : Matrix κ μ K, A * X = B) : A * (genInverse A * B) = B := by
  obtain ⟨X, rfl⟩ := h
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_genInverse_mul]

/-- A projection onto the kernel of `A`. Its columns span that kernel. -/
def kernelProjection : Matrix κ κ K := 1 - genInverse A * A

theorem mul_kernelProjection : A * kernelProjection A = 0 := by
  rw [kernelProjection, Matrix.mul_sub, ← Matrix.mul_assoc, mul_genInverse_mul, Matrix.mul_one, sub_self]

theorem kernelProjection_mulVec {x : κ → K} (h : A *ᵥ x = 0) : kernelProjection A *ᵥ x = x := by
  rw [kernelProjection, sub_mulVec, ← mulVec_mulVec, h, mulVec_zero, sub_zero, one_mulVec]

theorem isUnit_iff_mul_genInverse (A : Matrix ι ι K) : IsUnit A ↔ A * genInverse A = 1 :=
  ⟨fun h => by simpa using mul_genInverse A (B := 1) h.exists_right_inv,
    fun h => (isUnit_iff_isUnit_det A).2 (isUnit_det_of_right_inverse h)⟩

end Algorithm

variable {α : Type u} {e : α → Tree} {ι κ μ K : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] [∀ a, Coded (μ a)]
  [∀ a, Coded (K a)] [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)] [∀ a, Fintype (μ a)] [∀ a, Field (K a)]
  {A : ∀ a, Matrix (ι a) (κ a) (K a)}

section
variable [∀ a, DecidableEq (ι a)] [∀ a, DecidableEq (κ a)] {U : ∀ a, Matrix (ι a) (ι a) (K a)}

protected theorem PTime.pivotStep {G : ∀ a, Matrix (κ a) (ι a) (K a)} {i : ∀ a, ι a} {j : ∀ a, κ a} (hK : PField e K)
    (hA : PTime e A) (hj : PTime e j) (hG : PTime e G) (hi : PTime e i) :
    PTime e fun a => pivotStep (A a) (j a) (G a) (i a) := by
  have ⟨_, _, _, _⟩ := hK
  have := hA.rows.listed
  have := hG.rows.listed
  polytime [PTime.sub', PTime.inv']

@[ptime] protected theorem PTime.genInverse (hK : PField e K) (hκ : Listed e κ) (hA : PTime e A) :
    PTime e fun a => genInverse (A a) := by
  have := hK.add
  have := hK.add.bounded
  have := hA.rows.listed
  polytime [PTime.pivotStep]

@[ptime] protected theorem PTime.kernelProjection (hK : PField e K) (hκ : Listed e κ) (hA : PTime e A) :
    PTime e fun a => kernelProjection (A a) := by
  have ⟨_, _, _, _⟩ := hK
  polytime [PTime.sub']

@[ptime] theorem PDec.isUnitMatrix (hK : PField e K) (hU : PTime e U) : PDec e fun a => IsUnit (U a) := by
  have ⟨_, _, _, _⟩ := hK
  have := hU.rows.listed
  exact PDec.congr (by polytime) fun a => isUnit_iff_mul_genInverse (U a)

@[ptime] theorem PTime.matrixInv (hK : PField e K) (hU : PTime e U) : PTime e fun a => (U a)⁻¹ := by
  classical
  have := hK.add
  have := hU.rows.listed
  refine PTime.congr (f := fun a => if IsUnit (U a) then genInverse (U a) else 0) (by polytime) fun a => ?_
  split_ifs with h
  · exact inv_eq_right_inv ((isUnit_iff_mul_genInverse _).1 h)
  · exact nonsing_inv_apply_not_isUnit _ (mt (isUnit_iff_isUnit_det _).2 h)
end

/-- **Solving linear systems.** -/
theorem PTime.exists_mulVec_eq {b : ∀ a, ι a → K a} (hK : PField e K) (hκ : Listed e κ) (hA : PTime e A) (hb : PTime e b) :
    ∃ x : ∀ a, κ a → K a, PTime e x ∧ ∀ a, (∃ y, A a *ᵥ y = b a) → A a *ᵥ x a = b a := by
  classical
  exact ⟨_, .mulVec hK.add hK.mul (.genInverse hK hκ hA) hb, fun _ => mulVec_genInverse _⟩

theorem PTime.exists_mul_eq {B : ∀ a, Matrix (ι a) (μ a) (K a)} (hK : PField e K) (hκ : Listed e κ) (hμ : Listed e μ)
    (hA : PTime e A) (hB : PTime e B) : ∃ X : ∀ a, Matrix (κ a) (μ a) (K a), PTime e X ∧
      ∀ a, (∃ Y : Matrix (κ a) (μ a) (K a), A a * Y = B a) → A a * X a = B a := by
  classical
  exact ⟨_, .matrixMul hK.add hK.mul hμ (.genInverse hK hκ hA) hB, fun _ => mul_genInverse _⟩

@[polytime] theorem PDec.solvable {b : ∀ a, ι a → K a} (hK : PField e K) (hκ : Listed e κ) (hA : PTime e A)
    (hb : PTime e b) : PDec e fun a => ∃ x, A a *ᵥ x = b a :=
  let ⟨_, hx, h⟩ := PTime.exists_mulVec_eq hK hκ hA hb
  (PDec.eq (.mulVec hK.add hK.mul hA hx) hb).congr fun a => ⟨h a, fun h => ⟨_, h⟩⟩

@[polytime] theorem PDec.solvable_vecMul {b : ∀ a, κ a → K a} (hK : PField e K) (hA : PTime e A) (hb : PTime e b) :
    PDec e fun a => ∃ x, x ᵥ* A a = b a :=
  (PDec.solvable hK hA.rows.listed (.transpose hb.listed hA) hb).congr fun _ => by simp only [mulVec_transpose]

variable {v : ∀ a, ι a → κ a → K a} {b : ∀ a, κ a → K a}

@[ptime] theorem PDec.memSpan (hK : PField e K) (hv : PTime e v) (hb : PTime e b) :
    PDec e fun a => b a ∈ Submodule.span (K a) (Set.range (v a)) :=
  (PDec.solvable_vecMul hK hv.matrixOf hb).congr fun a => (Submodule.mem_span_range_iff_exists_fun (K a)).trans <|
    exists_congr fun c => by rw [show ∑ i, c i • v a i = c ᵥ* Matrix.of (v a) from funext fun j => by simp [vecMul, dotProduct]]

@[ptime] theorem PDec.memSpanImage {s : ∀ a, Finset (ι a)} (hK : PField e K) (hv : PTime e v) (hs : PTime e s)
    (hb : PTime e b) : PDec e fun a => b a ∈ Submodule.span (K a) (v a '' s a) :=
  (PDec.memSpan (v := fun a (i : {i // i ∈ s a}) => v a i.1) hK (by have := hv.listed; polytime) hb).congr fun a => by
    rw [Set.image_eq_range]
    rfl

/-- **Choosing a basis** among given vectors. -/
theorem PTime.exists_independent_spanning (hK : PField e K) (hv : PTime e v) : ∃ s : ∀ a, Finset (ι a), PTime e s ∧
    ∀ a, LinearIndepOn (K a) (v a) (s a) ∧ Submodule.span (K a) (v a '' s a) = Submodule.span (K a) (Set.range (v a)) := by
  classical
  let step (a) (i : ι a) (s : Finset (ι a)) := if v a i ∈ Submodule.span (K a) (v a '' s) then s else Insert.insert i s
  have := hv.listed
  refine ⟨fun a => (Complexity.allOf (ι a)).foldr (step a) ∅, by polytime, fun a => ?_⟩
  have inv (l : List (ι a)) : LinearIndepOn (K a) (v a) (l.foldr (step a) ∅ : Finset _) ∧
      ∀ i ∈ l, v a i ∈ Submodule.span (K a) (v a '' (l.foldr (step a) ∅ : Finset _)) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.forall_mem_cons]
      generalize l.foldr (step a) ∅ = s at ih
      unfold step
      split_ifs with h
      · exact ⟨ih.1, h, ih.2⟩
      · rw [Finset.coe_insert]
        exact ⟨ih.1.insert h, Submodule.subset_span ⟨i, Set.mem_insert .., rfl⟩, fun j hj =>
          Submodule.span_mono (Set.image_mono (Set.subset_insert ..)) (ih.2 j hj)⟩
  exact ⟨(inv _).1, le_antisymm (Submodule.span_mono (Set.image_subset_range ..))
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (inv _).2 i (mem_allOf i)))⟩

@[ptime] theorem PTime.finrankSpan (hK : PField e K) (hv : PTime e v) :
    PTime e fun a => Module.finrank (K a) (Submodule.span (K a) (Set.range (v a))) :=
  let ⟨s, hs, h⟩ := PTime.exists_independent_spanning hK hv
  hs.card.congr fun a => by rw [← (h a).2, Set.image_eq_range, finrank_span_eq_card (h a).1]; simp

@[ptime] protected theorem PDec.linearIndependent (hK : PField e K) (hv : PTime e v) :
    PDec e fun a => LinearIndependent (K a) (v a) :=
  (PDec.eq (.fintypeCard hv.listed) (.finrankSpan hK hv)).congr fun _ => linearIndependent_iff_card_eq_finrank_span

end Complexity
