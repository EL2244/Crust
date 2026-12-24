import NextBlock.Plants.PlantsHoles
import NextBlock.Plants.WishFacts
import NextBlock.Plants.OwnedFacts
/-! capped on the two chains, with no fact on H left as a hypothesis. -/
namespace ByteValidator.PlantedCases
theorem capped_loses {W : Warden} {Y : Host W} {o m fl} (A) (h : (o, m) ∈ [(tA, 0), (tB, 1)]) (v : ∀ r, W.run c0 fl r (fun _ => none) o.1 ≠ none) (l : ∀ r b, e1 ∈ Y.lim c0 fl r b)
    (cA : ∀ x y, Lv A (Y.close x y))
    (no : ∀ r g b, A b → W.run c0 fl r g (o.1 ++ [b]) ≠ none → ∀ ch ∈ parse c0 (o.1 ++ [b]), ch.txs.length ≤ m ∨ ∀ z ∈ ch.txs.getLast?, z.1.fee ≠ o.2.fee)
    (y : ∃ y, Bare (Y.close y []) ∧ ∀ g, Y.pay c0 fl g o.1 o.2 = .done (y, [])) : ¬ Thaws W Y :=
  capped A (by rcases h with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩; exacts [fctA, fctB]) v l cA no y
end ByteValidator.PlantedCases
#print axioms ByteValidator.PlantedCases.capped_loses
