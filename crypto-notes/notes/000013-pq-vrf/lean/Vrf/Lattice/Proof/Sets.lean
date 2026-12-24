import Vrf.Lattice.Statement
/-! # From the list of the four sets to their conjunction -/
theorem Vrf.Lattice.onSets {claim : Params → Prop} (h : ∀ P ∈ [cat1, cat3, cat5, tight], claim P) : Sets claim :=
  ⟨h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp)⟩
