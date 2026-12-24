import PrunedLedger.StepChainWitness
/-! Derivations are monotone in the outputs -/
namespace PrunedLedger.M
variable {T : Table} {H : Hash Nat} {S : Scheme Nat} {G : Tokens} {dc : Nat} {r : Row} {a W u v : Nat} {ch : Chain}
theorem Child.Ok.mono {o : Child} {x y} (k : o.Ok H dc x) (s : x ⊆ y) : o.Ok H dc y := ⟨s k.1, k.2⟩
theorem Step.Ok.mono {x y} (s : x ⊆ y) : ∀ {t : Step}, t.Ok T H S G dc r x → t.Ok T H S G dc r y
  | .pay _ _ _ none, k => k
  | .pay _ _ _ (some _), k => ⟨k.1, k.2.1.mono s, k.2.2⟩
  | .node .., k => ⟨fun z m => ⟨s (k.1 z m).1, (k.1 z m).2⟩, k.2⟩
  | .cache (.read ..), k => k
  | .cache (.bind ..), k => ⟨k.1.mono s, k.2⟩
  | .cache (.update ..), k => ⟨k.1.mono s, k.2.1.mono s, k.2.2⟩
theorem Der.append {b} (hb : Der T H S G dc r b) : ∀ {a}, Der T H S G dc r a → Der T H S G dc r (a ++ b)
  | [], _ => hb
  | _ :: _, h => ⟨h.1.mono (List.map_subset _ (List.subset_append_left ..)), hb.append h.2⟩
end PrunedLedger.M
