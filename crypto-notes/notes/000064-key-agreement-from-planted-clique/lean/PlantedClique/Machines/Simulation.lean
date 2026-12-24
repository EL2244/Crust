import PlantedClique.Machines.Coins

/-!
# One machine can play both parts

In Construction 14.18 Alice tries out each network in private, to see whether the outputs of a run are correlated. To do
so she tosses the coins of both parties, and lets their scripts talk to each other.
-/

noncomputable section

namespace PlantedClique

open Complexity Cryptography Machines

variable {α : Type} {e : α → Tree} {r : α → ℕ} {V X Y : α → Type} [∀ a, Bits (V a)] [∀ a, Coded (X a)]
  [∀ a, Coded (Y a)]

/-- A single machine can sample the two outputs of a feasible experiment. -/
theorem Feasible.simulate {μ : ∀ a, Law (V a × X a × Y a)} (h : Feasible e r fun a (_ _ : Unit) => μ a)
    (hr : PTime e r) : PApprox e fun a => (μ a).map fun o => o.2 := by
  obtain ⟨c, hA, hB, works⟩ := h hr
  -- The precision becomes one more parameter.
  obtain ⟨coins, hers, his, hcoins, efficient, efficient', close⟩ := exists_scripts (e := ext e fun _ => ℕ)
    (hA.pull _ ptree_ext) (hB.pull _ ptree_ext) (R := fun p => c * (r p.1 + 1)) (by ptime) .var
  let outputs (p : Σ _ : α, ℕ) (ρ σ : Str (coins p)) := ((hers p ρ).play (his p σ) (c * (r p.1 + 1))).2
  refine ⟨fun p => (unif _).bind fun ρ => (unif _).map (outputs p ρ), ?_, fun ⟨a, k⟩ => ?_⟩
  · exact .bind (by ptime) <| .map (by ptime) <|
      (efficient.pull _ ptree_ext).ptime_outputs (efficient'.pull _ (ptree_ext.ext_map _)) (by ptime)
  · obtain ⟨wires, -, same⟩ := works a
    have close := (close ⟨a, k⟩).map Prod.snd
    rwa [same] at close

end PlantedClique
