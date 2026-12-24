import RangeAvoidance.Schemes
import RangeAvoidance.Halving
import RangeAvoidance.Stretch

/-!
# The algorithm (Section 8.4)

Stretch `G` until a block has room for the checksums. Search for a block that the stretched function misses. Then shrink
that block back to a string that `G` misses.

The claims about running time, here and in the other files, are read as follows. The variable `a` stands for the inputs of
a procedure, and `e a` is their code. The variable `ω` stands for what it can learn only by asking, such as a black box.
`PTime e f` says that `f a` is computed from `e a` in polynomial time. `Computes e K f` says the same of `f a ω`, with
questions of the kind `K`. The code `ext e β` has one more input, of the type `β`. Then `.var` reads that input, and
`.weaken` ignores it. The tactic `ptime` proves polynomial time by following the shape of a function.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

/-- The missing string, for a given layout of the blocks. -/
def missingWith {N : ℕ} (L : Layout N) (G : Str N → Str (N + 1)) : List F2 := List.ofFn (stuckAt G (L.solve (stretch G L.B)))

/-- The string that the algorithm names. It depends only on the function `G`, since the checksums and their encoding are
fixed once and for all, over the first field of each size. -/
def missing {N : ℕ} (G : Str N → Str (N + 1)) : List F2 := missingWith (.of (schemeOver fun r => firstModulus r.val)) G

theorem misses_missing {N : ℕ} (G : Str N → Str (N + 1)) : Misses G (missing G) :=
  have misses (L : Layout N) : Misses G (missingWith L G) :=
    ⟨List.length_ofFn, fun x eq =>
      stuckAt_notMem (by have := L.room_lt; omega) (L.solve_notMem _) ⟨x, List.ofFn_injective eq⟩⟩
  misses _

/-- **Theorem 1.1, for any way of evaluating `G`.** If `G` can be evaluated with questions of the kind `K`, then the missing
string is computed in polynomial time with Merlin–Arthur questions in which Arthur asks such questions. -/
theorem computes_missing {α Ω : Type} {e : α → Tree} {K : Questions Ω} {N : α → ℕ}
    {G : ∀ a, Ω → Str (N a) → Str (N a + 1)} (hG : Evaluates e G K) :
    Computes e K.merlin fun a ω => missing (G a ω) := by
  have hN := hG.inputs
  -- The tallest tree has the height `N + 1`, and fields of up to `N + 9` bits are enough for it.
  refine .with_fields (N := fun a => N a + 9) (fun a ω fields => missingWith (.of (schemeOver fields)) (G a ω)) (by ptime) ?_
  have hG' := hG.weaken (ι := fun a => Moduli (N a + 9))
  have hL := Layout.efficient_of (fields := fun p : Σ a, Moduli (N a + 9) => p.2) hN.weaken .var hG'.stretch
  exact (hL.solve.comp (fun p ω y => stuckAt (G p.1 ω) y) (hG'.weaken.stuckAt hL.G.outputs.weaken .var)).apply
    (fun _ y => List.ofFn y) (by ptime)

end RangeAvoidance
