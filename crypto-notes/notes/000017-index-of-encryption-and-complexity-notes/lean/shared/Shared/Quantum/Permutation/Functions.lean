import Shared.Quantum.Permutation.Definitions
import Shared.Quantum.Permutation.Value

/-! # The embedding of a random function -/

noncomputable section
namespace Shared.Quantum.IdealOracle

/-- For a random function there is no error. -/
theorem exists_function_embedding (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y] :
    ∃ e : (function X Y).Embedding, ∀ t, e.Close t 0 :=
  let e := (valueEmbedding Y).family X
  ⟨{  W := e.W
      Wz x := e.Wz (x, ())
      isIsometry := e.isIsometry
      isIsometry_at x := e.isIsometry_at (x, ())
      isDatabase := e.isDatabase
      isDatabase_at x := e.isDatabase_at (x, ())
      uniform := e.uniform
      size := e.size
      degree := e.degree
      size_at x := e.size_at (x, ())
      valid x := e.valid (x, ())
      read x := e.read (x, ()) },
    fun t x => (valueEmbedding_close Y t).family (M := X) le_rfl (x, ())⟩

end Shared.Quantum.IdealOracle
