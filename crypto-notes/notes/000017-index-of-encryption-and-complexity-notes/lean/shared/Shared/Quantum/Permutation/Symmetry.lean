import Shared.Quantum.Permutation.Construction

/-! # The embedding has all the symmetries of the oracle -/

noncomputable section
namespace Shared.Quantum.Kim
open Matrix Finset IdealOracle
variable {Φ Z A E : Type} {O : IdealOracle Φ Z A E}

/-- A renaming of the entries that turns oracles into oracles. -/
structure Symmetry (O : IdealOracle Φ Z A E) : Type where
  oracle : Φ ≃ Φ
  entry : E ≃ E
  has : ∀ φ e, O.Has (oracle φ) (entry e) ↔ O.Has φ e

/-- The operator that `Embedding.Close` bounds: pC_z W − W_z on the vectors of degree at most `t`. -/
def defect [Fintype Φ] [DecidableEq Φ] [Fintype E] [DecidableEq E] (O : IdealOracle Φ Z A E) (z : Z) (t : ℕ) :
    Matrix (Finset E) Φ ℂ :=
  (O.compress z * embed O (fun _ => True) - embed O (O.Defined z)) * ((1 : Op Φ) - above O (fun _ => True) (t + 1))

namespace Symmetry
variable (g : Symmetry O) {z z' : Z} {S S' : Finset E → Prop}

/-- Renames every entry of a database. -/
def database : Finset E ≃ Finset E := g.entry.finsetCongr

/-- `g` takes the entries at `z` to the entries at `z'`. -/
def Maps (z z' : Z) : Prop := ∃ α : A ≃ A, ∀ a, O.entry z' (α a) = g.entry (O.entry z a)

theorem mem_database (e : E) (I : Finset E) : g.entry e ∈ g.database I ↔ e ∈ I := mem_map' g.entry.toEmbedding

theorem card_database (I : Finset E) : #(g.database I) = #I := card_map _

theorem contains (φ : Φ) (I : Finset E) : O.Contains (g.oracle φ) (g.database I) ↔ O.Contains φ I := by
  rw [Contains, g.entry.surjective.forall]
  simp only [g.mem_database, g.has, Contains]

theorem isDatabase (I : Finset E) : O.IsDatabase (g.database I) ↔ O.IsDatabase I := by
  rw [IsDatabase, g.oracle.surjective.exists]
  simp only [g.contains, IsDatabase]

theorem completions (φ : Φ) (I : Finset E) : O.completions (g.database I) (g.oracle φ) = O.completions I φ := by
  by_cases h : O.Contains φ I <;> simp [IdealOracle.completions, g.contains, h]

variable {g}

theorem Maps.defined (h : g.Maps z z') (I : Finset E) : O.Defined z' (g.database I) ↔ O.Defined z I := by
  obtain ⟨α, h⟩ := h
  rw [Defined, α.surjective.exists]
  simp only [h, g.mem_database, Defined]

theorem Maps.forget (h : g.Maps z z') (I : Finset E) : O.forget z' (g.database I) = g.database (O.forget z I) := by
  obtain ⟨α, h⟩ := h
  by_cases hI : O.IsDatabase I
  · ext e
    obtain ⟨e, rfl⟩ := g.entry.surjective e
    rw [((g.isDatabase I).2 hI).mem_forget, α.surjective.forall]
    simp only [g.mem_database, hI.mem_forget, h, g.entry.injective.ne_iff]
  · rw [forget_of_not_isDatabase hI, forget_of_not_isDatabase (mt (g.isDatabase I).1 hI)]

theorem Maps.compress [Fintype E] [DecidableEq E] (h : g.Maps z z') :
    (O.compress z').submatrix g.database g.database = O.compress z := by
  ext I J
  have := compressAlong_mulVec_map (O.forget_forget z) (O.forget_forget z') g.database.toEmbedding h.forget
    (fun I' _ _ => g.database.surjective I') (ket (g.database J)) I
  rw [show (fun I => ket (g.database J) (g.database.toEmbedding I)) = ket J by ext; simp [ket_apply], mulVec_ket,
    mulVec_ket] at this
  exact this

variable (g) [Fintype Φ]

theorem marginal (ψ : Ket Φ) (I : Finset E) : marginal O ψ (g.database I) = marginal O (fun φ => ψ (g.oracle φ)) I := by
  rw [Kim.marginal, dotProduct, ← g.oracle.sum_comp]
  simp only [g.completions]
  rfl

variable [DecidableEq Φ] [Fintype E]

theorem above (hS : ∀ I, S' (g.database I) ↔ S I) (t : ℕ) : (above O S' t).submatrix g.oracle g.oracle = above O S t := by
  rw [Kim.above, ← kernelProjection_submatrix _ g.database]
  refine congrArg kernelProjection (Matrix.ext fun I φ => ?_)
  by_cases h : S I <;> simp [marginalsBelow, hS, g.card_database, g.completions, h]

theorem leading (hS : ∀ I, S' (g.database I) ↔ S I) : (leading O S').submatrix g.database g.oracle = leading O S := by
  ext I φ
  by_cases h : S I
  · refine (ite_eq_left ((hS I).2 h)).trans (Eq.trans ?_ (ite_eq_left h).symm)
    rw [← g.above hS, g.card_database, vecMul, dotProduct, ← g.oracle.sum_comp]
    simp only [g.completions]
    rfl
  · exact (ite_eq_right (mt (hS I).1 h)).trans (ite_eq_right h).symm

theorem gram (hS : ∀ I, S' (g.database I) ↔ S I) :
    ((Kim.leading O S')ᴴ * Kim.leading O S').submatrix g.oracle g.oracle = (Kim.leading O S)ᴴ * Kim.leading O S := by
  rw [← gram_submatrix _ g.database, g.leading hS]

theorem embed (hS : ∀ I, S' (g.database I) ↔ S I) : (embed O S').submatrix g.database g.oracle = embed O S := by
  rw [Kim.embed, ← polarPart_submatrix, g.leading hS, Kim.embed]

variable {g}

theorem Maps.defect [DecidableEq E] (h : g.Maps z z') (t : ℕ) : (defect O z' t).submatrix g.database g.oracle = defect O z t := by
  have all (I : Finset E) : (fun _ => True) (g.database I) ↔ (fun _ => True) I := Iff.rfl
  have sub {ι : Type} (P Q : Matrix ι Φ ℂ) (e : ι → ι) :
    (P - Q).submatrix e g.oracle = P.submatrix e g.oracle - Q.submatrix e g.oracle := rfl
  rw [Kim.defect, ← submatrix_mul_equiv _ _ _ g.oracle, sub, sub, ← submatrix_mul_equiv _ _ _ g.database, h.compress,
    g.embed (S' := fun _ => True) all, g.embed h.defined, g.above (S' := fun _ => True) all, submatrix_one_equiv]
  rfl

end Symmetry

end Shared.Quantum.Kim
