import TriangleKeys.Cost.Samples

/-! # Running a fixed number of different algorithms on one input -/

namespace TriangleKeys

variable {m : Model} {X : ℕ → Type} [∀ n, Written (X n)] {k : ℕ} {T : ℕ → Fin k → Type} [∀ n i, Written (T n i)] {a s : ℝ}

theorem Samples.tuple [hX : Sized X s] {A : ∀ n, X n → ∀ i, Law (T n i)} (h : ∀ i, Samples m a fun n x => A n x i)
    (le : s ≤ a := by exponents) : Samples m a fun n x => Law.pi (A n x) := by
  have sized (i) := (h i).output
  have nonneg := hX.nonneg.trans le
  induction k with
  | zero =>
    exact (Computes.of_local (f := fun n (_ : X n) i => (i.elim0 : T n i)) (.tuple (·.elim0))).samples.congr
      fun _ _ => Law.pi_of_isEmpty ..
  | succ k ih =>
    have rest := ih (T := fun n i => T n i.succ) (fun i => h i.succ) fun i => sized i.succ
    refine (((h 0).prod rest).step (fun n _ p => (Fin.cons p.1 p.2 : ∀ i, T n i)) (.tuple (Fin.cases ?_ fun i => ?_))).congr
      fun _ _ => Law.pi_finCons _
    · exact Local.id.snd.fst
    · exact Local.entry (T := fun n (i : Fin k) => T n i.succ) i Local.id.snd.snd

theorem Computes.tuple [Sized X s] {f : ∀ n, X n → ∀ i, T n i} (h : ∀ i, Computes m a fun n x => f n x i)
    (le : s ≤ a := by exponents) : Computes m a f :=
  ⟨(Samples.tuple (fun i => (h i).samples) le).congr fun _ _ => (Law.pi_pure _).symm⟩

end TriangleKeys
