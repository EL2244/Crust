import Shared.Complexity.Math.F2
import Shared.Complexity.PolyTime.Search.Elimination

/-! # Solving linear equations over the field of two elements

The parties draw sharings, which are solutions of linear equations. Gaussian elimination gives them a projection onto the
space of solutions. -/

noncomputable section
namespace SymmetricActions.Cards
open Equiv Complexity

variable {ι κ M : Type} [AddCommGroup M]

/-- The sum of the listed entries of `c`. -/
def total (q : List ι) (c : ι → M) : M := (q.map c).sum

@[simp] theorem total_nil (c : ι → M) : total [] c = 0 := rfl
@[simp] theorem total_cons (i : ι) (q : List ι) (c : ι → M) : total (i :: q) c = c i + total q c := by simp [total]
@[simp] theorem total_append (q q' : List ι) (c : ι → M) : total (q ++ q') c = total q c + total q' c := by simp [total]
@[simp] theorem total_map (q : List κ) (f : κ → ι) (c : ι → M) : total (q.map f) c = total q fun k => c (f k) := by
  simp [total, Function.comp_def]
@[simp] theorem total_flatMap (q : List κ) (f : κ → List ι) (c : ι → M) :
    total (q.flatMap f) c = total q fun k => total (f k) c := by
  induction q <;> simp [*]
@[simp] theorem total_zero (q : List ι) : total q (0 : ι → M) = 0 := List.sum_map_zero
@[simp] theorem total_add (q : List ι) (c c' : ι → M) : total q (c + c') = total q c + total q c' := List.sum_map_add
@[simp] theorem total_smul (q : List ι) (s : F2) (c : ι → F2) : total q (s • c) = s * total q c := q.sum_map_mul_left c s
theorem total_apply (q : List ι) (c : ι → κ → M) (k : κ) : total q c k = total q fun i => c i k := by
  induction q <;> simp [*]
theorem total_sum (q : List ι) (s : Finset κ) (c : ι → κ → M) :
    (total q fun i => ∑ k ∈ s, c i k) = ∑ k ∈ s, total q fun i => c i k := by
  induction q <;> simp [*, Finset.sum_add_distrib]
theorem total_mul (q : List ι) (c : ι → F2) (s : F2) : (total q fun i => c i * s) = total q c * s := q.sum_map_mul_right c s
@[simp] theorem total_allOf [Fintype ι] [Coded ι] (c : ι → M) : total (allOf ι) c = ∑ i, c i := by
  rw [total, allOf_eq, sum_map_sorted]

/-- Each of the lists `E` adds up to zero. -/
def Solves (E : List (List ι)) (c : ι → M) : Prop := ∀ q ∈ E, total q c = 0

@[simp] theorem solves_cons {q : List ι} {E : List (List ι)} {c : ι → M} :
    Solves (q :: E) c ↔ total q c = 0 ∧ Solves E c := by simp [Solves]
@[simp] theorem solves_append {E E' : List (List ι)} {c : ι → M} : Solves (E ++ E') c ↔ Solves E c ∧ Solves E' c := by
  simp [Solves, or_imp, forall_and]

variable [Fintype ι] [DecidableEq ι]

/-- An additive function is determined by its values on the unit vectors. -/
theorem additive_eq_sum {f : (ι → F2) → F2} (add : ∀ c c', f (c + c') = f c + f c') (c : ι → F2) :
    f c = ∑ i, f (Pi.single i 1) * c i := by
  let φ := (AddMonoidHom.mk' f add).toZModLinearMap 2
  calc φ c = ∑ i, c i • φ (Pi.single i 1) := by simp only [← map_smul, ← map_sum, ← pi_eq_sum_univ']
    _ = _ := Finset.sum_congr rfl fun _ _ => mul_comm ..

variable [Coded ι] (E : List (List ι))

/-- The matrix of the equations. -/
def matrixOf : Matrix (Fin E.length) ι F2 := .of fun k i => total E[k.1] (Pi.single i 1)

omit [Coded ι] in
theorem matrixOf_mulVec_eq_zero (c : ι → F2) : (matrixOf E).mulVec c = 0 ↔ Solves E c := by
  have row (k) : (matrixOf E).mulVec c k = total E[k.1] c := (additive_eq_sum (total_add _) c).symm
  simp only [funext_iff, row, Solves, List.forall_mem_iff_getElem]
  exact ⟨fun h k lt => h ⟨k, lt⟩, fun h k => h k.1 k.2⟩

/-- A linear projection onto the solutions. -/
def project (r : ι → F2) : ι → F2 := (kernelProjection (matrixOf E)).mulVec r

theorem solves_project (r : ι → F2) : Solves E (project E r) := by
  rw [← matrixOf_mulVec_eq_zero, project, Matrix.mulVec_mulVec, mul_kernelProjection, Matrix.zero_mulVec]

theorem project_add (r r' : ι → F2) : project E (r + r') = project E r + project E r' := Matrix.mulVec_add ..

variable {E} in
theorem Solves.project_eq {c : ι → F2} (h : Solves E c) : project E c = c :=
  kernelProjection_mulVec _ ((matrixOf_mulVec_eq_zero E c).2 h)

/-- A solution whose entries `q` add up to 1, if there is one. -/
def particular (q : List ι) : ι → F2 :=
  (((allOf ι).map fun i => project E (Pi.single i 1)).find? fun c => total q c = 1).getD 0

theorem particular_spec {q : List ι} (h : ∃ c : ι → F2, Solves E c ∧ total q c = 1) :
    Solves E (particular E q) ∧ total q (particular E q) = 1 := by
  obtain ⟨c, solves, one⟩ := h
  unfold particular
  cases found : List.find? _ _ with
  | some d =>
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some found)
    exact ⟨solves_project E _, by simpa using List.find?_some found⟩
  | none =>
    have zero (i) : total q (project E (Pi.single i 1)) = 0 :=
      F2.ne_one_iff.1 (by simpa using List.find?_eq_none.1 found _ (List.mem_map_of_mem (mem_allOf i)))
    have := additive_eq_sum (f := fun r => total q (project E r)) (by simp [project_add]) c
    simp [zero, solves.project_eq, one] at this

end SymmetricActions.Cards
