import TriangleKeys.Cost.Sums
import TriangleKeys.Definitions.Problems

/-! # Graphs as inputs -/

namespace TriangleKeys

variable {X : ℕ → Type} [∀ n, Written (X n)] {b : ℝ}

instance Sized.graph : Sized (fun n => SimpleGraph (Fin n)) 2 :=
  have matrix : Sized (fun n => Fin n → Fin n → Prop) 2 := Sized.table.mono (by exponents)
  ⟨matrix.param⟩

@[locality] theorem Local.adj {G : ∀ n, X n → SimpleGraph (Fin n)} {u v : ∀ n, X n → Fin n} (hG : Local b G) (hu : Local b u)
    (hv : Local b v) : Local b fun n x => (G n x).Adj (u n x) (v n x) :=
  have matrix : Local b fun n x => (G n x).Adj := hG.of_write fun _ _ => rfl
  (matrix.app hu).app hv

end TriangleKeys
