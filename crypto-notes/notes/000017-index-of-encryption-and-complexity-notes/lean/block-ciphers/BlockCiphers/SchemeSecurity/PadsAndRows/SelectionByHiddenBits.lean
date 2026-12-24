import ThreeXors.IndependentFactors.ShallowCircuit.FamiliesOfAffineForms

/-! The entry that two hidden bits select among four is a polynomial of degree two in those bits. Since the input
wires hold the products of pairs of hidden bits, this entry is an affine form in the input wires
(`select_mem_formed`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke

namespace Keys.Wiring

variable {X V Car α S : Type} {w : Wiring Car}

variable [Fintype X] [Fintype V] [Bits α]

variable {win : Car → Finset X} {π : S → α} {val : S → w.Wire V → Table X} {i : Option Car} {r r' : ℕ∞}
  {c : S → V → F2} {g : α → Table X}

/-- The table entry selected by two hidden bits is a polynomial of degree two in those bits. -/
theorem select_mem_formed (input : ∀ s p, val s (.inl p) = fun _ => c s p.1 * c s p.2) {f : α → F2 × F2 → F2}
    (hf : IsAffine f) (p : V × V) : (fun s _ => f (π s) (c s p.1, c s p.2)) ∈ formed win π val none r := by
  have expand (k : F2 × F2 → F2) (a b : F2) : k (a, b) = k (0, 0) + (k (0, 0) + k (1, 0)) * (a * a) +
      (k (0, 0) + k (0, 1)) * (b * b) + (k (0, 0) + k (1, 0) + k (0, 1) + k (1, 1)) * (a * b) := by
    decide +revert
  convert add_mem (add_mem (add_mem
    (const_mem_formed (g := fun a _ => f a (0, 0)) (by fun_prop) fun _ => const_mem_Bl _)
    (input_mem_formed input (b := fun a => f a (0, 0) + f a (1, 0)) (by fun_prop) (p.1, p.1)))
    (input_mem_formed input (b := fun a => f a (0, 0) + f a (0, 1)) (by fun_prop) (p.2, p.2)))
    (input_mem_formed input (b := fun a => f a (0, 0) + f a (1, 0) + f a (0, 1) + f a (1, 1)) (by fun_prop) p) using 1
  funext s x
  exact expand ..

end Keys.Wiring

end Pke
