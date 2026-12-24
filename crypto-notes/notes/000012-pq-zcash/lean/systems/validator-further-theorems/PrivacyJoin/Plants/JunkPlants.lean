import PrivacyJoin.JoinTheorem
/-! Plants that fail Joins, given one owed block after a chain that V takes. -/
namespace ByteValidator.PlantedCases
variable {c fl r Φ bs ch b z o} (p : ch ∈ parse c bs) (v : theZ.run c fl r (some ∘ Φ) bs ≠ none) (ro : Roomy c (Raws.of fl).load) (w : o ∈ theB.owed b c fl r (some ∘ Φ) (bs ++ [z]))
include p v ro w
/-- Whatever B owes on this block is what theB owes: no junk, no spoiled or dropped statement. -/
theorem same {B} (h : Joins B) {b'} : ∀ o' ∈ B.owed b' c fl r (some ∘ Φ) (bs ++ [z]), o' = o := fun o' e => by
  obtain ⟨_, a, _, d, -, -, rfl⟩ := (h.1 _ _ _ _ _ _ p v ro).2.2 _ _ _ e
  obtain ⟨_, a', _, d', -, -, rfl⟩ := (joins.1 _ _ _ _ _ _ p v ro).2.2 _ _ _ w
  cases a.symm.trans a'; cases d.symm.trans d'; rfl
/-- The junk of the mute closer. -/
theorem junk_fails {B} (e : ∀ b c f r g bs, B.owed b c f r g bs = (theB.owed b c f r g bs).map fun z => (z.1, default :: z.2)) : ¬ Joins B := fun h =>
  List.cons_ne_self _ _ (congrArg Prod.snd (same p v ro w h _ (e b .. ▸ Option.mem_map_of_mem _ w)))
end ByteValidator.PlantedCases
#print axioms ByteValidator.PlantedCases.junk_fails
