import PlantedXor.Definitions
import Shared.Cryptography.Indist
import Shared.Probability.Triangular

/-!
# Rules shared by the reductions of Section 9

Most of these reductions only rearrange the bits of an instance and add constants to them. Such a map costs no gates, since
the gates of an attacker are arbitrary and can absorb a negation.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Matrix

variable {L L' M t S : ℕ} {ε : ℝ}

namespace Variants

/-- The solution may be drawn before the table. -/
theorem planted_eq (L M t : ℕ) :
    planted L M t = (fixedWeight M t).bind fun z => law fun H : Matrix (Fin L) (Fin M) F2 => (H, H *ᵥ z) :=
  Law.bind_comm (unif (Matrix (Fin L) (Fin M) F2)) (fixedWeight M t) fun H z => .pure (H, H *ᵥ z)

/-- A randomized reduction that costs no gates once its coins are fixed. -/
theorem indist_of_shifts {X Y Ω : Type} [Bits X] [Bits Y] {μ ν : Law X} (h : μ ≈[S, ε] ν) (coins : Law Ω) {f : X → Ω → Y}
    (free : ∀ ω, IsShift fun x => f x ω) :
    (μ.bind fun x => coins.map (f x)) ≈[S, ε] ν.bind fun x => coins.map (f x) := by
  have swap (ρ : Law X) : (ρ.bind fun x => coins.map (f x)) = coins.bind fun ω => ρ.map fun x => f x ω :=
    Law.bind_comm ρ coins fun x ω => .pure (f x ω)
  rw [swap, swap]
  exact Indist.bind coins fun ω => h.map_shift (free ω)

/-- Keeps the first `L'` bits of every string. -/
def shorten (le : L' ≤ L) (x : Instance L M) : Instance L' M :=
  (x.1.submatrix (Fin.castLE le) id, fun i => x.2 (Fin.castLE le i))

theorem planted_map_shorten (le : L' ≤ L) : (planted L M t).map (shorten le) = planted L' M t := by
  rw [planted_eq, planted_eq, Law.bind_map]
  exact Law.bind_congr _ fun z => law_comp (law_submatrix (Fin.castLE_injective le) Function.injective_id)
    fun H : Matrix (Fin L') (Fin M) F2 => (H, H *ᵥ z)

theorem unif_map_shorten (le : L' ≤ L) : (unif (Instance L M)).map (shorten le) = unif (Instance L' M) := by
  refine (law_pair (fun H : Matrix (Fin L) (Fin M) F2 => H.submatrix (Fin.castLE le) id)
    fun (y : Str L) i => y (Fin.castLE le i)).trans ?_
  rw [law_submatrix (Fin.castLE_injective le) Function.injective_id, law_restrict (Fin.castLE_injective le), unif_prod_unif]

end Variants

open Variants in
/-- Shorter strings make the problem harder. -/
theorem DecisionHard.shorter (h : DecisionHard L M t S ε) (le : L' ≤ L) : DecisionHard L' M t S ε := by
  have mapped := Indist.map_proj h (f := shorten le) (by unfold shorten; fun_prop)
  rwa [planted_map_shorten, unif_map_shorten] at mapped

end PlantedXor
