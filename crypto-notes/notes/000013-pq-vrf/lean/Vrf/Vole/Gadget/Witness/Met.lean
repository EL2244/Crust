import Vrf.Vole.Gadget.Main
/-! # Lists of words that pass the check -/
noncomputable section
namespace Vrf.Vole.Crt.Witness
open Faest Vrf.Math

/-- The products in the order of `index`, and one word for each. -/
def products : List (Σ k, (places k).Form) := (List.finRange 25).flatMap fun k => (List.finRange _).map (⟨k, ·⟩)
def byProduct (f : (k : Fin 25) → (places k).Form → ℕ) : List ℕ := products.map fun x => f x.1 x.2
theorem byProduct_index (f k e) : (byProduct f).getD (index ⟨k, e⟩) 0 = f k e := by
  have : ∀ k e, products[index ⟨k, e⟩]? = some ⟨k, e⟩ := by decide +kernel
  rw [byProduct, List.getD_eq_getElem?_getD, List.getElem?_map, this]; rfl
/-- The lists, computed from the depths d and the moduli w. -/
def computed {τ : ℕ} (d w : Fin τ → ℕ) : Words :=
  let ws := List.ofFn w; let len := 127 + ∑ i, d i; let value := rem (modulus 128) 128 len
  let lift := (List.ofFn fun i => (List.range (d i)).map fun t =>
    lifted ((ws.filter (· != w i)).foldr (fun m a => clmul a m) 1) (w i) (2 ^ t)).flatten
  { lift, modulus := ws.foldr (fun m a => clmul a m) 1
    tree := List.ofFn fun i => (List.range (d i)).map fun j => value (lifted (others ws (w i)) (w i) (pmod (2 ^ j) (w i)))
    f := byProduct fun k e => pull (places k).deg (places k).forms[e] ((List.range 128).map fun j => (places k).word 128 (2 ^ j))
    g := byProduct fun k e => pull (places k).deg (places k).forms[e] (lift.map ((places k).word (∑ i, d i)))
    weight := byProduct fun k e => value (if k = 2 then liftedTop (others ws 0) len ((places k).givesWord e)
      else lifted (others ws (places k).modulus) (places k).modulus ((places k).givesWord e)) }
theorem met_forms {τ : ℕ} (d w : Fin τ → ℕ) : Words.checkF (computed d w).f ∧ (computed d w).checkG d := by
  simp only [Words.checkF, Words.checkG, computed, byProduct_index, implies_true, and_self]
abbrev deep : Fin 9 → ℕ := ![13, 13, 13, 13, 12, 12, 12, 12, 12]
abbrev listed : Fin 9 → ℕ := ![8219, 8231, 8245, 8275, 4105, 4119, 4129, 4147, 4149]
theorem met_lift : (computed deep listed).checkLift deep listed := by decide +kernel
theorem met_tree : (computed deep listed).checkTree deep listed := by decide +kernel
theorem met_weight : (computed deep listed).checkWeight deep listed := by
  simp only [Words.checkWeight, computed, byProduct_index]; decide +kernel
/-- At nine groups and 112 bits, the moduli fit and the computed lists pass the check. Depths and moduli are those of the set. -/
theorem words_met : fits deep listed ∧ (computed deep listed).check deep listed ∧
    deep = depth 9 112 ∧ List.ofFn listed = moduli (List.ofFn (depth 9 112)) :=
  ⟨by decide +kernel, ⟨met_lift, met_tree, (met_forms ..).1, (met_forms ..).2, met_weight⟩, by decide +kernel, by decide +kernel⟩
end Vrf.Vole.Crt.Witness
