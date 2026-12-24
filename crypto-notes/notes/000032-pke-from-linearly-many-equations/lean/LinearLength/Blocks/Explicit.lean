import LinearLength.Blocks.Explicit.Elimination
import LinearLength.Blocks.Explicit.Listing
import Shared.Complexity.Machines.Time

/-!
# The hypergraph `H (q, s, m)` and its multipliers are explicit

The blocks are listed by a search through `2 ^ O(m)` candidates, and the multipliers are found by Gaussian elimination.
There are `2 ^ Ω(m)` blocks, so the time is polynomial in their number.
-/

noncomputable section

namespace LinearLength
open Complexity LinearCode Tanner.LargeGirth

universe u

variable {F : Type} [Field F] [Fintype F] [Coded F]

/-- A local code depends only on the part and on the evaluation points, so its parity checks are in a fixed table. -/
theorem pdec_mem_dual_reedSolomon {s : ℕ} (d : Fin s → ℕ) {α : Type u} {e : α → Tree} {i : α → Fin s} {x w : α → F → F}
    (part : PTime e i) (points : PTime e x) (word : PTime e w) :
    PDec e fun a => w a ∈ (reedSolomon (x a) (d (i a))).dual :=
  (PDec.of_finite (fun p => p.2.2 ∈ (reedSolomon p.2.1 (d p.1)).dual) (part.pair (points.pair word)) :)

/-- `H (q, s, m)` and its Tanner codes are computed in polynomial time if `m` is logarithmic. -/
theorem Blocks.computed {s : ℕ} (θ : Fin s → F) (h d : Fin s → ℕ) {α : Type u} {e : α → Tree} {m : α → ℕ}
    (hm : PTime e m) (small : PBound e fun a => 2 ^ m a) :
    Computed e (fun a => blocks θ (m a)) fun a => code (m a) θ h d := by
  have edges := listed_blocks θ hm small
  refine ⟨listed_unknowns θ hm small, ?_, exists_ptime_generators_tannerCode edges (by ptime) ?_⟩
  · exact .lam edges (.pi_const fun i => ptime_unknown hm.weaken .var (.const i))
  · exact pdec_mem_dual_reedSolomon (fun i => d i + 1) PTime.var.fst.fst (by ptime) PTime.var.snd

/-- A family that is computed in time `2 ^ O(m)` is explicit if it has `2 ^ Ω(m)` edges. -/
theorem Computed.areExplicit {k : ℕ} {H : ℕ → Hypergraph k} [∀ m, Coded (H m).Edge] [∀ m, Coded (H m).Unknown]
    {T : ∀ m, LinearCode F (H m).Edge} (computed : Computed (paddedBy fun m : ℕ => 2 ^ m) H T)
    (large : ∀ m ≥ 2, 2 ^ m ≤ (H m).M) : AreExplicit H T := by
  obtain ⟨number, -, edge⟩ := computed.edges.exists_equivFin
  obtain ⟨name, names, -⟩ := computed.unknowns.exists_equivFin
  obtain ⟨G, generators, spans⟩ := computed.generators
  obtain ⟨basis, vectors⟩ := exists_ptime_basis generators spans
  have table := computed.table
  have numbers := edge.listed
  have indices := vectors.listed
  have printed : PolyTimeIn (2 ^ ·) fun m n =>
      (fun i => (name m ((H m).unknown ((number m).symm n) i)).val, fun j => (basis m j).val ((number m).symm n)) :=
    (polyTimeIn_pow_iff (.const 2) .self).2 (by ptime)
  refine ⟨fun m => (number m).symm, fun m => (name m).toEmbedding.trans ⟨_, Fin.val_injective⟩, basis,
    printed.mono ⟨1, fun m => ?_⟩⟩
  -- The time `2 ^ m` is at most the number of edges, give or take the length of the input.
  have input := codeLength_pos m
  simp only [pow_one]
  obtain small | two := Nat.lt_or_ge m 2
  · interval_cases m <;> omega
  · exact (large m two).trans (by omega)

end LinearLength
