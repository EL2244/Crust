import KRW.Formulas.Logarithms
import Shared.Complexity.Math.F2

/-!
# One-sided error, and the two tools of Appendix B

The example needs a good code with local checks, and an expander on its coordinates. The code turns an inequality into a
condition that a random coordinate reveals. The expander lets two such conditions share one random choice.
-/

noncomputable section

namespace KRW.Elementary

open Complexity Finset

variable {K : Type} [Fintype K] {q r : ℕ} {p p' : Prop} {trial trial' : K → Prop}

/-- `P` holds for more than a fraction `1 / q` of the coordinates. -/
def Often (q : ℕ) (P : K → Prop) : Prop := ∃ J : Finset K, Fintype.card K < q * #J ∧ ∀ j ∈ J, P j

theorem Often.mono (h : Often q trial) (imp : ∀ j, trial j → trial' j) : Often q trial' :=
  Exists.imp (fun _ hJ => ⟨hJ.1, fun j hj => imp j (hJ.2 j hj)⟩) h

theorem Often.exists (h : Often q trial) : ∃ j, trial j := by
  obtain ⟨J, large, hJ⟩ := h
  rcases J.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · simp at large
  · exact ⟨j, hJ j hj⟩

/-- **Definition B.3.** The trials compute `p` with one-sided error: many succeed if `p` holds, and none if it does not. -/
structure OneSided (q : ℕ) (p : Prop) (trial : K → Prop) : Prop where
  often : p → Often q trial
  sound : ∀ j, trial j → p

theorem OneSided.exists_iff (h : OneSided q p trial) : (∃ j, trial j) ↔ p :=
  ⟨fun ⟨j, hj⟩ => h.sound j hj, fun hp => (h.often hp).exists⟩

/-- In an OR, all the terms can try the same coordinate. -/
theorem OneSided.any {ι : Type} {p : ι → Prop} {trial : ι → K → Prop} (h : ∀ i, OneSided q (p i) (trial i)) :
    OneSided q (∃ i, p i) fun j => ∃ i, trial i j :=
  ⟨fun ⟨i, hi⟩ => ((h i).often hi).mono fun _ hj => ⟨i, hj⟩, fun j ⟨i, hi⟩ => ⟨i, (h i).sound j hi⟩⟩

theorem OneSided.provided {P : Prop} (h : P → OneSided q p trial) : OneSided q (P ∧ p) fun j => P ∧ trial j :=
  ⟨fun ⟨hP, hp⟩ => ((h hP).often hp).mono fun _ hj => ⟨hP, hj⟩, fun j ⟨hP, hj⟩ => ⟨hP, (h hP).sound j hj⟩⟩

/-- A code on the coordinates `K` that is given by two checks for each coordinate, each of which reads `q` bits. -/
structure LocalCode (K : Type) (q : ℕ) where
  window : Bool → K → Fin q → K
  accepts : (Fin q → F2) → Prop

def LocalCode.IsCodeword (C : LocalCode K q) (w : K → F2) : Prop := ∀ side j, C.accepts fun l => w (C.window side j l)

/-- **The objects of Fact B.2**, with `δ = 1 / q`: a local code whose rate and relative distance are at least `δ`, and a graph
of degree `r` on its coordinates with an edge between any two sets of density above `δ`. -/
structure Design (K : Type) [Fintype K] (q r : ℕ) extends LocalCode K q where
  two_le : 2 ≤ q
  rate : (Fintype.card K : ℝ) ≤ q * lg (Nat.card {w // toLocalCode.IsCodeword w})
  distance : ∀ w w', toLocalCode.IsCodeword w → toLocalCode.IsCodeword w' → w ≠ w' → Often q fun j => w j ≠ w' j
  neighbour : K → Fin r → K
  expands : ∀ P Q : K → Prop, Often q P → Often q Q → ∃ j l, P j ∧ Q (neighbour j l)

/-- For an AND of two conditions, it is enough to try the pairs of coordinates that are edges of the expander. -/
theorem Design.exists_edge_iff (S : Design K q r) (h : OneSided q p trial) (h' : OneSided q p' trial') :
    (∃ j l, trial j ∧ trial' (S.neighbour j l)) ↔ p ∧ p' :=
  ⟨fun ⟨_, _, t, t'⟩ => ⟨h.sound _ t, h'.sound _ t'⟩, fun ⟨hp, hp'⟩ => S.expands _ _ (h.often hp) (h'.often hp')⟩

end KRW.Elementary
