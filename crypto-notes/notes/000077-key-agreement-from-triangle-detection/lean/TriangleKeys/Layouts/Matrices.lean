import TriangleKeys.Cost.Sums

/-! # Tables with two coordinates, as matrices -/

namespace TriangleKeys
open Function

section
variable {ι R : Type} [DecidableEq ι] {V : ι → Type} [∀ r, AddCommMonoid (V r)] {S : Finset ι}

/-- A table on the classes `p` and `p'`, as a matrix. -/
def asMatrix (T : (∀ r : S, V r) → R) (p p' : ι) (u : V p) (v : V p') : R := T fun r => update (Pi.single p u) p' v r.val

theorem asMatrix_apply (T : (∀ r : S, V r) → R) (p p' : ι) (two : S = {p, p'}) (x : ∀ r : S, V r) :
    asMatrix T p p' (x ⟨p, by simp [two]⟩) (x ⟨p', by simp [two]⟩) = T x := by
  refine congrArg T (funext fun ⟨r, mem⟩ => ?_)
  by_cases second : r = p'
  · subst second
    simp
  · obtain rfl : r = p := by simpa [two, second] using mem
    simp [second]

theorem eq_asMatrix (T : (∀ r : S, V r) → R) (p p' : ι) (two : S = {p, p'}) (x : ∀ r, V r) :
    T (fun r => x r) = asMatrix T p p' (x p) (x p') :=
  (asMatrix_apply T p p' two fun r => x r).symm

end

variable {X R : ℕ → Type} [∀ n, Written (X n)] [∀ n, Written (R n)] {ι : Type} [Finite ι] [Written ι] [DecidableEq ι]
  {V : ℕ → ι → Type} [∀ n r, Written (V n r)] {S : Finset ι} {p p' : ι} {a b c d : ℝ} {u : ∀ n, X n → V n p}

@[locality] theorem Local.update [∀ r, Sized (V · r) a] {y : ∀ n, X n → ∀ r, V n r} (hy : Local b y) (hu : Local b u) :
    Local b fun n x => update (y n x) p (u n x) := .tuple fun r => by
  by_cases same : r = p
  · subst same
    simpa using hu
  · simpa [same] using hy.entry r

@[locality] theorem Local.asMatrix [∀ n r, AddCommMonoid (V n r)] [∀ n r, Linear (V n r)] [∀ r, Sized (V · r) a] [Sized R d]
    [∀ n r, Finite (V n r)] [Index (fun n => ∀ r : S, V n r) c] {T : ∀ n, X n → (∀ r : S, V n r) → R n}
    {v : ∀ n, X n → V n p'} (hT : Local b T) (hu : Local b u) (hv : Local b v) :
    Local b fun n x => asMatrix (V := V n) (T n x) p p' (u n x) (v n x) :=
  hT.app (.tuple fun r => ((Local.zero.update hu).update hv).entry r.val)

end TriangleKeys
