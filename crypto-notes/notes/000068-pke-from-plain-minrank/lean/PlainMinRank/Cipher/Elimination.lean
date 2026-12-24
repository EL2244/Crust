import PlainMinRank.Cipher.AndGates

/-!
# Recovering a matrix of low rank from a few rows and columns

Gaussian elimination with pivots in a small corner removes the matrix, one term of rank one at a time. Each term is the product
of a column and a row through the corner, so nothing else of the matrix is needed.
-/

noncomputable section
namespace PlainMinRank.Elimination
open Complexity Matrix

variable {n t : ℕ} (ρ : Fin t → Fin n)

/-- The chosen rows and columns. -/
def cross : Mat n n →+ Mat t n × Mat n t := .mk' (fun E => (E.submatrix ρ id, E.submatrix id ρ)) fun _ _ => rfl

/-- The chosen rows span all rows. -/
def RowsSpan (E : Mat n n) : Prop := ∃ A : Mat n t, ∀ a b, E a b = ∑ i, A a i * E (ρ i) b

/-- The chosen rows span all rows, and the chosen columns span all columns. -/
def Spans (E : Mat n n) : Prop := RowsSpan ρ E ∧ RowsSpan ρ Eᵀ

/-- One step of elimination. It does nothing if the pivot is zero. -/
def pivot (i j : Fin n) (E : Mat n n) : Mat n n := .of fun a b => E a b + E i j * (E a j * E i b)

variable {ρ}

theorem RowsSpan.pivot {E : Mat n n} (h : RowsSpan ρ E) (i j : Fin n) : RowsSpan ρ (pivot i j E) := by
  obtain ⟨A, h⟩ := h
  refine ⟨A, fun a b => ?_⟩
  simp only [Elimination.pivot, of_apply]
  rw [h a b, h a j, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Spans.eq_zero {E : Mat n n} (h : Spans ρ E) (corner : ∀ i j, E (ρ i) (ρ j) = 0) : E = 0 := by
  obtain ⟨⟨A, rows⟩, B, columns⟩ := h
  have (i : Fin t) (b : Fin n) : E (ρ i) b = 0 := (columns b (ρ i)).trans (by simp [corner])
  ext a b
  exact (rows a b).trans (by simp [this])

variable (ρ) in
/-- The map `f` removes a part of the matrix that can be computed from the chosen rows and columns. -/
structure Removes (g : ℕ) (f : Mat n n → Mat n n) : Prop where
  computes : Computes g (fun E => cross ρ E) fun E => E + f E
  spans : ∀ E, Spans ρ E → Spans ρ (f E)

theorem removes_id (g : ℕ) : Removes ρ g id :=
  ⟨.of_affine ((AffineIn.const 0).congr fun E => ZModModule.add_self E), fun _ h => h⟩

/-- One step of elimination takes two AND gates for each entry. -/
theorem removes_pivot (i j : Fin t) : Removes ρ (2 * n ^ 2) (pivot (ρ i) (ρ j)) := by
  refine ⟨?_, fun E h => ⟨h.1.pivot _ _, ?_⟩⟩
  · have row (b) : AffineIn (fun E => cross ρ E) fun E => E (ρ i) b :=
      (AffineIn.refl _).additive (fun x : Mat t n × Mat n t => x.1 i b) fun _ _ => rfl
    have column (a) : AffineIn (fun E => cross ρ E) fun E => E a (ρ j) :=
      (AffineIn.refl _).additive (fun x : Mat t n × Mat n t => x.2 a j) fun _ _ => rfl
    have entry (a b) : Computes 2 (fun E => cross ρ E) fun E => E (ρ i) (ρ j) * (E a (ρ j) * E (ρ i) b) :=
      ⟨_, _, column a, row b, _, _, (AffineIn.refl _).fst.trans (row (ρ j)), (AffineIn.refl _).snd, (AffineIn.refl _).snd⟩
    refine ((Computes.pi fun a => .pi (entry a)).finish (.entries fun a b => ?_)).mono (by simp; linarith)
    exact ((AffineIn.refl _).snd.additive (fun x : Fin n → Fin n → F2 => x a b) fun _ _ => rfl).congr fun E =>
      add_add_cancel_left (E a b) (E (ρ i) (ρ j) * (E a (ρ j) * E (ρ i) b))
  · convert h.2.pivot (ρ j) (ρ i) using 1
    ext a b
    simp [pivot, mul_comm]

theorem Removes.comp {g g' : ℕ} {f f' : Mat n n → Mat n n} (h' : Removes ρ g' f') (h : Removes ρ g f) :
    Removes ρ (g + g') (f' ∘ f) := by
  refine ⟨(h.computes.trans (((h'.computes.comap f).given ?_).finish ?_)).mono (by omega), fun E hE => h'.spans _ (h.spans E hE)⟩
  · exact AffineIn.congr (f := fun E => cross ρ E + cross ρ (E + f E)) (by affine) fun E => by rw [← map_add, add_add_cancel_left]
  · exact AffineIn.congr (f := fun E => (E + f E) + (f E + f' (f E))) (by affine) fun E => by
      rw [Function.comp]; cancel_pairs

/-- Trying each pivot of one row clears that row of the corner, and does not spoil the rows that are clear. -/
theorem exists_clears_row (i : Fin t) (S : Finset (Fin t)) : ∃ f, Removes ρ (S.card * (2 * n ^ 2)) f ∧ ∀ E,
    (∀ j ∈ S, f E (ρ i) (ρ j) = 0) ∧ ∀ a, (∀ j, E a (ρ j) = 0) → ∀ j, f E a (ρ j) = 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨id, removes_id _, by simp⟩
  | insert j S hj ih =>
    obtain ⟨f, hf, clears⟩ := ih
    rw [Finset.card_insert_of_notMem hj, Nat.succ_mul]
    refine ⟨_, (removes_pivot i j).comp hf, fun E => ⟨fun j' hj' => ?_, fun a ha j' => by simp [pivot, (clears E).2 a ha]⟩⟩
    rcases Finset.mem_insert.1 hj' with rfl | hj'
    · simp only [Function.comp, pivot, of_apply, F2.mul_self, ZModModule.add_self]
    · simp [pivot, (clears E).1 j' hj']

theorem exists_clears_rows (S : Finset (Fin t)) :
    ∃ f, Removes ρ (S.card * (t * (2 * n ^ 2))) f ∧ ∀ E, ∀ i ∈ S, ∀ j, f E (ρ i) (ρ j) = 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨id, removes_id _, by simp⟩
  | insert i S hi ih =>
    obtain ⟨f, hf, clears⟩ := ih
    obtain ⟨f', hf', clears'⟩ := exists_clears_row (ρ := ρ) i Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at hf'
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul]
    refine ⟨_, hf'.comp hf, fun E i' hi' j => ?_⟩
    rcases Finset.mem_insert.1 hi' with rfl | hi'
    exacts [(clears' _).1 j (Finset.mem_univ j), (clears' _).2 _ (clears E i' hi') j]

/-- A matrix that is spanned by the chosen rows and columns can be computed from them. -/
theorem exists_recovery (ρ : Fin t → Fin n) :
    ∃ f : Mat n n → Mat n n, Computes (t * (t * (2 * n ^ 2))) (fun E => cross ρ E) f ∧ ∀ E, Spans ρ E → f E = E := by
  obtain ⟨f, hf, clears⟩ := exists_clears_rows (ρ := ρ) Finset.univ
  refine ⟨_, hf.computes.mono (by simp), fun E hE => ?_⟩
  rw [(hf.spans E hE).eq_zero fun i => clears E i (Finset.mem_univ i), add_zero]

end PlainMinRank.Elimination
