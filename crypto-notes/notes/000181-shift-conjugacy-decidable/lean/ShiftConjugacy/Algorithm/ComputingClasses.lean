import ShiftConjugacy.Algorithm.ListsOfSteps
import ShiftConjugacy.DimensionModules
/-!
# Computing the class of an isomorphism

The program searches for signed steps whose product is the isomorphism, and for a bound on the missing periods. Then it
adds up the residues of the steps, for each period below the bound.
-/
namespace ShiftConjugacy.Algorithm
open Complexity

/-- What the program searches for. Any two vertices are joined by two paths of length `c`, which bounds the missing
periods, and the product of the steps is R, up to the power `k` of B. -/
def IsWorksheet {n m : ℕ} (A : IntMat n n) (B : IntMat m m) (R : IntMat n m) (c k : ℕ) (steps : List StepData) : Prop :=
  (∀ i j, 2 ≤ (A ^ c) i j) ∧ follow true A steps = some ⟨m, B, R * B ^ k⟩

variable {α : Type} {e : α → Tree} {n m c k : α → ℕ} {A : ∀ a, IntMat (n a) (n a)} {B : ∀ a, IntMat (m a) (m a)}

@[computable] theorem computable_integerForm {R : ∀ a, List (IntMat (n a) (m a))} (hn : CTime e n) (hm : CTime e m)
    (hB : CTime e B) (hR : CTime e R) : CTime e fun a => integerForm (B a) (R a) := by
  unfold integerForm; computable

@[computable] theorem decidable_isWorksheet {R : ∀ a, IntMat (n a) (m a)} {steps : α → List StepData} (hn : CTime e n)
    (hm : CTime e m) (hA : CTime e A) (hB : CTime e B) (hR : CTime e R) (hc : CTime e c) (hk : CTime e k)
    (hs : CTime e steps) : CDec e fun a => IsWorksheet (A a) (B a) (R a) (c a) (k a) (steps a) := by
  unfold IsWorksheet; computable

/-- **A program computes the class**, from any input that gives a mixing A, a matrix B and the matrix R of an
isomorphism. Its list of residues reaches past every missing period. -/
theorem exists_residue_program [Coded α] {R : ∀ a, IntMat (n a) (m a)} (mixing : ∀ a, Mixing (A a))
    (iso : ∀ a, ∃ k : ℕ, IsEquivalence (A a) (B a) (R a * B a ^ k))
    (hn : CTime enc n) (hm : CTime enc m) (hA : CTime enc A) (hB : CTime enc B) (hR : CTime enc R) :
    ∃ residues : α → List ℕ, TuringComputable residues ∧ ∀ a,
      (∀ j : Missing (orbits (A a)), j.1 < (residues a).length) ∧ ∃ k : ℕ, IsEquivalence (A a) (B a) (R a * B a ^ k) ∧
      Ob.mk (orbits (A a)) (residue (A a) (B a) (R a * B a ^ k)) = Ob.mk _ fun j => (residues a).getD j 0 := by
  have test : CDec (ext enc fun _ : α => ℕ × ℕ × List StepData) fun x =>
    IsWorksheet (A x.1) (B x.1) (R x.1) x.2.1 x.2.2.1 x.2.2.2 := by computable
  have succeeds (a) : ∃ x : ℕ × ℕ × List StepData, IsWorksheet (A a) (B a) (R a) x.1 x.2.1 x.2.2 :=
    let ⟨c, two⟩ := (mixing a).two_paths
    let ⟨k, e⟩ := iso a
    let ⟨steps, h⟩ := exists_signed_list e
    ⟨(c, k, steps), two, h⟩
  obtain ⟨found, computable_found, spec⟩ := IsDecidable.exists_computable
    (q := fun a (x : ℕ × ℕ × List StepData) => IsWorksheet (A a) (B a) (R a) x.1 x.2.1 x.2.2)
    (test.along (fun x : α × ℕ × ℕ × List StepData => ⟨x.1, x.2⟩) .self).isDecidable succeeds
  -- No period from 100 (c + 1)² on is missing.
  refine ⟨fun a => (List.range (100 * ((found a).1 + 1) ^ 2)).map fun j => totalResidue (found a).2.2 j,
    by computable, fun a => ?_⟩
  obtain ⟨two, steps⟩ := spec a
  obtain ⟨e, residues⟩ := residue_of_list steps
  have := (mixing a).nonempty
  have short {j} (missing : orbits (A a) j = 0) :=
    not_le.1 fun le => (orbits_pos_of_two_paths (k := j) (mixing a).nonneg two le).ne' missing
  exact ⟨fun j => by simpa using short j.2.2, _, e,
    Ob.mk_congr fun j _ missing => (congrFun residues j).trans (by simp [short missing])⟩

end ShiftConjugacy.Algorithm
