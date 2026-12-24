import PlainMinRank.Rules.Noise

/-!
# How much of the noise is uniform

The noise `L R j + Y j X` is made uniform in three stages: first `Y`, then `R`, and last `L` and `X`. Each of these three
properties passes to sums of independent samples, so garbling preserves it.
-/

noncomputable section
namespace PlainMinRank.Uniform
open Complexity Matrix Noise

/-- Which factors of a compression family are uniform, and independent of the others. -/
inductive Kind
  | yUniform
  | ryUniform
  | uniform

variable {J p m : Type} [Finite J] [Finite p] [Finite m] {a a' w w' : ℕ} {ν ν' : Law (J → Matrix p m F2)}

namespace Kind

/-- The laws of this kind, with inner dimensions `(a, w)`, in which the other factors are fixed. -/
def Fixed (a w : ℕ) (ν : Law (J → Matrix p m F2)) : Kind → Prop
  | yUniform => ∃ (L : Matrix p (Fin a) F2) (R : J → Matrix (Fin a) m F2) (X : Matrix (Fin w) m F2),
      ν = plus (.pure fun j => L * R j) (withRight X)
  | ryUniform => ∃ (L : Matrix p (Fin a) F2) (X : Matrix (Fin w) m F2), ν = plus (withLeft L) (withRight X)
  | uniform => ν = twoSided a w

/-- `ν` is the law of a compression family of this kind. The other factors may have any joint law. -/
def Holds (kind : Kind) (a w : ℕ) (ν : Law (J → Matrix p m F2)) : Prop :=
  ∃ (Ω : Type) (μ : Law Ω) (f : Ω → Law (J → Matrix p m F2)), (∀ ω, kind.Fixed a w (f ω)) ∧ ν = μ.bind f

variable {kind : Kind} {Ω : Type}

theorem holds_yUniform (μ : Law Ω) (L : Ω → Matrix p (Fin a) F2) (R : Ω → J → Matrix (Fin a) m F2) (X : Ω → Matrix (Fin w) m F2) :
    yUniform.Holds a w (μ.bind fun ω => plus (.pure fun j => L ω * R ω j) (withRight (X ω))) :=
  ⟨Ω, μ, _, fun ω => ⟨L ω, R ω, X ω, rfl⟩, rfl⟩

theorem holds_ryUniform (μ : Law Ω) (L : Ω → Matrix p (Fin a) F2) (X : Ω → Matrix (Fin w) m F2) :
    ryUniform.Holds (J := J) a w (μ.bind fun ω => plus (withLeft (L ω)) (withRight (X ω))) :=
  ⟨Ω, μ, _, fun ω => ⟨L ω, X ω, rfl⟩, rfl⟩

theorem Fixed.plus (h : kind.Fixed a w ν) (h' : kind.Fixed a' w' ν') : kind.Fixed (a + a') (w + w') (plus ν ν') := by
  have e (n n' : ℕ) : Fin (n + n') ≃ Fin n ⊕ Fin n' := finSumFinEquiv.symm
  have rows (X : Matrix (Fin w) m F2) (X' : Matrix (Fin w') m F2) :
      (withRight ((X.fromRows X').submatrix (e w w') id) : Law (J → Matrix p m F2)) =
        PlainMinRank.plus (withRight X) (withRight X') := by
    rw [← withRight_fromRows, withRight_eq, withRight_eq, transpose_submatrix, withLeft_submatrix]
  cases kind
  · obtain ⟨L, R, X, rfl⟩ := h
    obtain ⟨L', R', X', rfl⟩ := h'
    refine ⟨(L.fromCols L').submatrix id (e a a'), fun j => ((R j).fromRows (R' j)).submatrix (e a a') id,
      (X.fromRows X').submatrix (e w w') id, ?_⟩
    simp only [rows, submatrix_mul_equiv, fromCols_mul_fromRows, submatrix_id_id]
    exact plus_plus_comm _ _ _ _
  · obtain ⟨L, X, rfl⟩ := h
    obtain ⟨L', X', rfl⟩ := h'
    refine ⟨(L.fromCols L').submatrix id (e a a'), (X.fromRows X').submatrix (e w w') id, ?_⟩
    rw [rows, withLeft_submatrix, withLeft_fromCols, plus_plus_comm]
  · rw [show ν = _ from h, show ν' = _ from h']
    exact (twoSided_add a w a' w').symm

/-- Independent samples of one kind add up to that kind, and their inner dimensions add. -/
theorem Holds.plus (h : kind.Holds a w ν) (h' : kind.Holds a' w' ν') : kind.Holds (a + a') (w + w') (plus ν ν') := by
  obtain ⟨Ω, μ, f, h, rfl⟩ := h
  obtain ⟨Ω', μ', f', h', rfl⟩ := h'
  exact ⟨Ω × Ω', _, _, fun ω => (h ω.1).plus (h' ω.2), plus_bind μ μ' f f'⟩

/-- A uniform compression family is of every kind. -/
theorem holds_twoSided (kind : Kind) (a w : ℕ) : kind.Holds a w (twoSided a w : Law (J → Matrix p m F2)) := by
  cases kind
  · exact ⟨_, (unif (Matrix p (Fin a) F2)).prod ((unif (J → Matrix (Fin a) m F2)).prod (unif (Matrix (Fin w) m F2))), _,
      fun ω => ⟨ω.1, ω.2.1, ω.2.2, rfl⟩, rfl⟩
  · exact ⟨Matrix p (Fin a) F2 × Matrix (Fin w) m F2, _, _, fun ω => ⟨ω.1, ω.2, rfl⟩, plus_bind _ _ withLeft withRight⟩
  · exact ⟨Unit, .pure (), _, fun _ => rfl, rfl⟩

theorem Holds.sumOf (h : kind.Holds a w ν) (n : ℕ) : kind.Holds (n * a) (n * w) (sumOf n ν) := by
  induction n with
  | zero => rw [sumOf_zero, ← twoSided_zero, zero_mul, zero_mul]; exact kind.holds_twoSided 0 0
  | succ n ih => rw [sumOf_succ, Nat.succ_mul, Nat.succ_mul]; exact ih.plus h

end Kind
end PlainMinRank.Uniform
