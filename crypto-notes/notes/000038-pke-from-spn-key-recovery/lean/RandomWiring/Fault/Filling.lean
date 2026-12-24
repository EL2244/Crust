import RandomWiring.Fault.Geometry
import RandomWiring.Trees

/-!
# Codewords on the trees of a gadget (Step 2 of Proposition 11.5)

The words at the ports of the double path are functions of the value of a formula. We extend them to all trees of the
gadget. The nodes up to the distance `t + 1` take the formula apart. Beyond that, each node passes its word straight on,
up or down, and has zeros at the other ports of the kind by which the word came.
-/

noncomputable section
namespace RandomWiring
open Complexity Finset Function

variable {F Ω : Type} [Words F] {a h H t : ℕ} {S : Equiv.Perm F} {M : Matrix (Fin a) (Fin a) F} {W : Wiring a h}
  {route : Route a} {key : Position a h → F}

/-- The key word of the wire at a port. -/
def keyAt (W : Wiring a h) (key : Position a h → F) (y : Fin h) : Port a → F :=
  Sum.elim (fun j => key (W (y, j))) fun i => key (y, i)

/-- The neighbourhood of a node, unfolded into a tree. -/
def treeAround (W : Wiring a h) (key : Position a h → F) : (n : ℕ) → Fin h → Tree F a (n + 1)
  | 0, _ => .node
  | n + 1, y =>
    .attach (keyAt W key y) (fun q => (W.mate (y, q)).2.elim id id) fun q => treeAround W key n (W.mate (y, q)).1

/-- A word at one port extends to a codeword that vanishes at the other ports of the same kind. -/
theorem IsMDS.nodeExtends_straight (mds : IsMDS M) (p : Port a) (σ : Ω → F) :
    NodeExtends M p σ fun q τ => τ.FactorsThrough σ ∧ (q.isLeft = p.isLeft → ∀ x, τ x = 0) := by
  obtain ⟨z, one, zero⟩ : ∃ z, codeword M z p = 1 ∧ ∀ q, q ≠ p → q.isLeft = p.isLeft → codeword M z q = 0 := by
    rcases p with j | i
    · exact ⟨Pi.single j 1, by simp, by rintro (k | k) <;> simp +contextual⟩
    · exact ⟨(M⁻¹ · i), by simp [mds.mulVec_inv_column], by rintro (k | k) <;> simp +contextual [mds.mulVec_inv_column]⟩
  exact ⟨fun x => σ x • z, fun x => by rw [codeword_smul, one, mul_one], fun q ne =>
    ⟨fun x y same => by simp only [same], fun kind x => by simp only [codeword_smul, zero q ne kind, mul_zero]⟩⟩

namespace Gadget
variable (G : Gadget W route H)

/-- The families `X y` of inputs of the nodes agree with `X₀` on the double path and are consistent along the trees. -/
structure Fills (S : Equiv.Perm F) (M : Matrix (Fin a) (Fin a) F) (key : Position a h → F)
    (X₀ X : Fin h → Ω → Fin a → F) : Prop where
  on_path : ∀ y, G.dist y = 0 → X y = X₀ y
  wire : ∀ {y q y' q'}, G.Child y q y' q' → ∀ x,
    codeword M (X y' x) q' = across S (keyAt W key y q) q (codeword M (X y x) q)

/-- A property of the words at the outward ports that each node can hand on to the next holds throughout the gadget. -/
theorem exists_fills (Good : Fin h → Port a → (Ω → F) → Prop) (X₀ : Fin h → Ω → Fin a → F)
    (start : ∀ y q, G.dist y = 0 → Good y q fun x => codeword M (X₀ y x) q)
    (step : ∀ y q y' q' τ, G.Child y q y' q' → Good y q τ →
      NodeExtends M q' (fun x => across S (keyAt W key y q) q (τ x)) (Good y')) :
    ∃ X, G.Fills S M key X₀ X ∧ ∀ y ∈ G.nodes, ∀ q, G.Outward y q → Good y q fun x => codeword M (X y x) q := by
  unfold NodeExtends at step
  choose! next wire good using step
  -- The codewords of a node are chosen from those of its parent, by recursion on the distance.
  let atDistance (d : ℕ) : Fin h → Ω → Fin a → F := d.rec X₀ fun _ X y' =>
    let e := W.mate (y', G.parent y')
    next e.1 e.2 y' (G.parent y') fun x => codeword M (X e.1 x) e.2
  obtain ⟨X, on_path, of_child⟩ : ∃ X : Fin h → Ω → Fin a → F, (∀ y, G.dist y = 0 → X y = X₀ y) ∧
      ∀ y q y' q', G.Child y q y' q' → X y' = next y q y' q' fun x => codeword M (X y x) q := by
    refine ⟨fun y => atDistance (G.dist y) y, fun y zero => congrArg (atDistance · y) zero, fun y q y' q' child => ?_⟩
    refine (congrArg (atDistance · y') child.dist).trans ?_
    rw [← child.parent]
    exact congrArg (fun e : Fin h × Port a =>
      next e.1 e.2 y' (G.parent y') fun x => codeword M (atDistance (G.dist y) e.1 x) e.2) child.mate_parent
  have all_good (y) (mem : y ∈ G.nodes) (q) (outward : G.Outward y q) : Good y q fun x => codeword M (X y x) q := by
    induction dist : G.dist y generalizing y q with
    | zero => exact on_path y dist ▸ start y q dist
    | succ d ih =>
      obtain ⟨y₀, q₀, child⟩ := exists_parent mem (by omega)
      rw [of_child _ _ _ _ child]
      exact good _ _ _ _ _ child (ih y₀ child.mem q₀ child.outward (by have := child.dist; omega)) q
        (outward.2 (by omega))
  refine ⟨X, ⟨on_path, fun child x => ?_⟩, all_good⟩
  rw [of_child _ _ _ _ child]
  exact wire _ _ _ _ _ child (all_good _ child.mem _ child.outward) x

/-- Let the words on the double path depend only on a bit `Φ` that trees of radius `t + 1` can produce. They extend to
the gadget so that beyond the distance `t` each outward word depends only on a sum of two input bits. An output that is
too far away to be reached by going straight up is even constant. -/
theorem exists_fills_of_produces [Bits Ω] (mds : IsMDS M) {Φ : Ω → F2} (produces : Produces S M OnTwoBits t Φ)
    (room : 4 * t + 4 ≤ H) (key : Position a h → F) (X₀ : Fin h → F2 → Fin a → F) :
    ∃ X, G.Fills S M key (fun y x => X₀ y (Φ x)) X ∧ ∀ y ∈ G.nodes, t < G.dist y → ∀ q, G.Outward y q →
      OnTwoBits (fun x => codeword M (X y x) q) ∧
      (q.isLeft = false → G.round y < G.dist y → ∀ x x', codeword M (X y x) q = codeword M (X y x') q) := by
  let Near (y q) (τ : Ω → F) := ∀ n, G.dist y + n = t →
    (treeAround W key n (W.mate (y, q)).1).Extends S M OnTwoBits (W.mate (y, q)).2
      fun x => across S (keyAt W key y q) q (τ x)
  let Far (y) (q : Port a) (τ : Ω → F) := t < G.dist y →
    OnTwoBits τ ∧ (q.isLeft = false → G.round y < G.dist y → ∀ x x', τ x = τ x')
  refine (G.exists_fills (S := S) (M := M) (key := key) (fun y q τ => Near y q τ ∧ Far y q τ) _ ?_ ?_).imp
    fun X ⟨fills, good⟩ => ⟨fills, fun y mem far q outward => (good y mem q outward).2 far⟩
  · exact fun y q zero => ⟨fun n rest => produces.extendableAt _
      (fun B => across S (keyAt W key y q) q (codeword M (X₀ y B) q)) _ (by omega) _, fun far => by omega⟩
  rintro y q y' q' τ child ⟨near, far⟩
  have dist := child.dist
  obtain within | border | beyond := lt_trichotomy (G.dist y) t
  · -- Within the distance `t`, follow the configurations of the tree.
    obtain ⟨n, rest⟩ : ∃ n, G.dist y + (n + 1) = t := ⟨t - G.dist y - 1, by omega⟩
    have tree := near _ rest
    rw [child.mate] at tree
    refine NodeExtends.mono tree fun r υ _ subtree => ⟨fun n' rest' => ?_, fun far => by omega⟩
    obtain rfl : n' = n := by omega
    cases r <;> exact subtree
  · have tree := near 0 border
    rw [child.mate] at tree
    have := (round_near_middle child.mem').1
    exact NodeExtends.mono tree fun r υ _ leaf => ⟨fun n rest => by omega, fun _ => ⟨leaf, fun _ low => by omega⟩⟩
  · -- Beyond it, go straight on.
    obtain ⟨⟨f, hf, g, hg, twoBits⟩, constant⟩ := far beyond
    refine (mds.nodeExtends_straight _ _).mono fun r υ _ ⟨determined, zero⟩ => ⟨fun n rest => by omega, fun _ => ?_⟩
    refine ⟨⟨f, hf, g, hg, fun x x' same => determined (congrArg _ (twoBits same))⟩, fun output low x x' => ?_⟩
    have round := child.round
    rcases q with j | i <;> cases child.mate
    · rw [zero output, zero output]
    · have round : G.round (W.symm (y, i)).1 = G.round y + 1 := round
      exact determined (congrArg _ (constant rfl (by omega) x x'))

end Gadget
end RandomWiring
