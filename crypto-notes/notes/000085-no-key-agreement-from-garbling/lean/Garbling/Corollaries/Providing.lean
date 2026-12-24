import Garbling.Definitions.BlackBox
import Garbling.Separation.Repetition
import Shared.LinearAlgebra.Growth

/-! # A construction from a weaker primitive is also one from a stronger primitive -/

noncomputable section
namespace Garbling
open Cryptography Classical Filter Shared Separation

/-- Every implementation of `X` can be used as one of `Y`, at polynomial cost, and each game of `Y` is then a game of
`X`. -/
structure Primitive.Provides (X Y : Primitive) where
  serve : Y.Call → QueryAlg X.Call (List Bool) (List Bool)
  cost : ∃ d : ℕ, ∀ call, (serve call).CostsAtMost X.cost ((Y.cost call + 2) ^ d * Y.cost call)
  correct : ∀ P, X.Correct P → Y.Correct fun call => (serve call).run P
  game : X.Game → Y.Game
  size_le : ∀ g, Y.size (game g) ≤ X.size g
  same : ∀ g', ∃ g, game g = g' ∧ X.parameter g = Y.parameter g' ∧ X.size g = Y.size g' ∧
    ∀ P D, X.Correct P → X.advantage P D g = Y.advantage (fun call => (serve call).run P) D g'

namespace Primitive.Provides
variable {X Y : Primitive} (h : X.Provides Y)

/-- Serve a reduction's calls to `Y`, and pass on its calls to the eavesdropper. -/
def relay : Y.Call ⊕ ℕ × List (List Bool) → QueryAlg (X.Call ⊕ ℕ × List (List Bool)) (List Bool) (List Bool)
  | .inl call => (h.serve call).subst fun call => .query (.inl call)
  | .inr call => .query (.inr call)

theorem run_relay (P : X.Call → List Bool) (eve) :
    (fun call => (h.relay call).run (Sum.elim P eve)) = Sum.elim (fun call => (h.serve call).run P) eve :=
  funext fun call => by cases call <;> simp [relay]

include h in
theorem no_construction (none : IsEmpty (Construction X)) : IsEmpty (Construction Y) := by
  refine ⟨fun C => ?_⟩
  obtain ⟨d, cost⟩ := h.cost
  have served (n : ℕ) (call) (le : Y.cost call ≤ n) : (h.serve call).CostsAtMost X.cost ((n + 2) ^ d * Y.cost call) :=
    (cost call).mono (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) d))
  -- The new degree covers the old bounds, and the cost of serving the calls.
  obtain ⟨degree, covers⟩ := (polyBounded_iff_le_pow (f := fun m =>
    (m + 2) ^ C.degree + 2 * (((m + 2) ^ C.degree + 2) ^ d * (m + 2) ^ C.degree))).1 (by fun_prop)
  have old (m : ℕ) : (m + 2) ^ C.degree ≤ (m + 2) ^ degree := (Nat.le_add_right _ _).trans (covers m)
  refine none.false {
    degree
    protocol := fun κ => compile (C.protocol κ) h.serve
    protocol_cost := fun κ O a ha b hb =>
      (((cheap_of_protocolCost (C.protocol_cost κ)).compile (served _)).protocolCost O a ha b hb).trans
        (by have := covers κ; omega)
    messages_le := fun κ => (C.messages_le κ).trans (old κ)
    reduction := fun g advice challenge => (C.reduction (h.game g) advice challenge).map (QueryAlg.subst h.relay)
    reduction_cost := fun g advice challenge _ mem => ?_
    secure := fun P correct eve finds => ?_ }
  · obtain ⟨alg, possible, rfl⟩ := Law.mem_support_map.1 mem
    have cheap := (C.reduction_cost _ _ _ alg possible).mono (n := (X.size g + advice.length + 2) ^ C.degree)
      (Nat.pow_le_pow_left (by have := h.size_le g; omega) _)
    refine (costsAtMost_subst (c := ((X.size g + advice.length + 2) ^ C.degree + 2) ^ d) cheap ?_).mono
      (by have := covers (X.size g + advice.length); omega)
    rintro (call | call) le
    · exact (served _ call le).subst fun _ => QueryAlg.costsAtMost_query.2 le_rfl
    · exact QueryAlg.costsAtMost_query.2 (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _)))
  · obtain ⟨c, often⟩ := C.secure _ (h.correct P correct) eve <| finds.mono fun κ found => by
      rw [execution_compile] at found
      exact le_trans (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast old κ)) _) found
    refine ⟨c, often.mono fun κ ⟨g', advice, parameter, size, wins⟩ => ?_⟩
    obtain ⟨g, rfl, same_parameter, same_size, same_advantage⟩ := h.same g'
    refine ⟨g, advice, same_parameter.trans parameter, same_size ▸ size, ?_⟩
    simpa only [same_advantage _ _ correct, Law.map_map, QueryAlg.run_subst, run_relay] using wins

end Primitive.Provides
end Garbling
