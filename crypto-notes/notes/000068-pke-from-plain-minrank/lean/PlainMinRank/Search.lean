import PlainMinRank.Statements
import PlainMinRank.Attackers.Levels
import PlainMinRank.Attackers.Matrices
import Shared.Cryptography.Noise.LPN

/-!
# From search to decision

MinRank is a system of noisy equations, one for each entry of the matrix. The library's reduction from search to decision, which
rests on the theorem of Goldreich and Levin, works for any law of the noise. So it only remains to rearrange the bits of an
instance. The paper cites this step from Chatterjee, Mu and Vasudevan.
-/

noncomputable section
namespace PlainMinRank
open Complexity Cryptography Filter Shared Matrix

namespace Search
variable (m b K r : ℕ)

/-- The public matrices become the columns of one matrix. -/
def flatten : (Fin K → Mat m b) ≃ Matrix (Fin m × Fin b) (Fin K) F2 where
  toFun A := .of fun p k => A k p.1 p.2
  invFun A k := .of fun i j => A (i, j) k

/-- MinRank as a system of noisy equations. -/
abbrev equations : NoisyEquations F2 (Fin m × Fin b) (Fin K) :=
  ⟨unif _, unif _, (unif (Mat m r)).bind fun L => law fun (R : Mat r b) p => (L * R) p.1 p.2⟩

theorem planted_eq : (equations m b K r).planted =
    (searchMinRank m b K r).map fun x => ((flatten m b K x.1.1, fun p => x.1.2 p.1 p.2), x.2) := Law.ext' fun φ => by
  simp only [NoisyEquations.planted, searchMinRank, Law.bind_eq, Law.pure_eq, Law.ex_bind, Law.ex_map, Law.ex_pure, ex_law]
  rw [← ex_unif_equiv (flatten m b K)]
  refine Law.ex_congr _ fun A => Law.ex_congr _ fun s => Law.ex_congr _ fun L => Law.ex_congr _ fun R => ?_
  congr 3
  funext p
  simp [show ∀ k, flatten m b K A p k = A k p.1 p.2 from fun _ => rfl, codeword, mulVec, dotProduct, Matrix.sum_apply, mul_comm]

variable {m b K r} {S : ℕ} {ε : ℝ}

theorem searchHard (h : Unpredictable (searchMinRank m b K r) S ε) : (equations m b K r).SearchHard S ε := fun A hA => by
  have wires : HasCirc (fun x : (Fin K → Mat m b) × Mat m b => (flatten m b K x.1, fun p : Fin m × Fin b => x.2 p.1 p.2)) 0 :=
    ⟨0, le_rfl, _, .start, fun
      | .inl ⟨(i, j), k, _⟩ => .inl ⟨.inl ⟨k, i, j, ()⟩, rfl⟩
      | .inr ⟨(i, j), _⟩ => .inl ⟨.inr ⟨i, j, ()⟩, rfl⟩⟩
  rw [planted_eq]
  exact h _ (hA.comp wires)

theorem looksUniform (h : (equations m b K r).DecisionHard S ε) : minRank m b K r ≈[S, ε] unif _ := fun D hD => by
  let back : Matrix (Fin m × Fin b) (Fin K) F2 × (Fin m × Fin b → F2) ≃ (Fin K → Mat m b) × Mat m b :=
    (flatten m b K).symm.prodCongr (Equiv.curry _ _ _)
  have wires : HasCirc back 0 := ⟨0, le_rfl, _, .start, fun
    | .inl ⟨k, i, j, _⟩ => .inl ⟨.inl ⟨(i, j), k, ()⟩, rfl⟩
    | .inr ⟨i, j, _⟩ => .inl ⟨.inr ⟨(i, j), ()⟩, rfl⟩⟩
  rw [NoisyEquations.DecisionHard, NoisyEquations.sample, planted_eq, unif_prod_unif] at h
  rw [← law_bijective back.bijective]
  exact h _ (hD.comp wires)

end Search

/-- If the secret is hard to find, then MinRank is hard. -/
theorem search_suffices : SearchSuffices := fun level x y h => by
  have few : PolyBounded fun n => Fintype.card (Fin (power n x)) := by simpa using polyBounded_power x
  have search : level.holds fun n => (Search.equations n n (power n x) (power n y)).SearchHard :=
    Level.imp (L := level.holds) h (by monotonic) (.of_forall fun _ _ _ => Search.searchHard)
  have decision := Level.of_reduces search (reduces_search_decision _ _ (by simpa using PolyBounded.id.mul .id) few)
  exact Level.imp (L := level.holds) decision (by monotonic) (.of_forall fun _ _ _ => Search.looksUniform)

end PlainMinRank
