import Vrf.Hash.Graph.Statement
/-! # An order laid over the chains of several keys -/
noncomputable section
namespace Vrf.Hash.Graph
open Classical Common Vrf.Core Finset
variable {X Msg ι : Type}

/-- The game of the order may on n chain trees, read as one key whose slot a lies at f a. A proof opens entries of all trees, as the
order allows, and a proof at a position without a slot opens everything. No corruption is carried out. -/
@[reducible] def spread (e : Point Node Node Msg ↪ X) (s : ChainTree.Shape) (n : ℕ) (may : ι → ι → Prop) (f : ι → Fin n × s.Pos) :
    System X fun _ => Node := { (ChainTree.scheme e s).system (ChainTree.users e s n) with
  opens := fun l y => (∃ u, (.corrupt u, true) ∈ l) ∨
    ∃ u x, (.prove u x (), true) ∈ l ∧ ∀ a b, f a = (y.1, y.2.1) → f b = (u, x.1) → may a b }
/-- **An order on a key of n roots.** If W + N/L chains fit under the n roots, the slots lie on n keys of Theorem 1. This is a graph
of sizes n, h + 1 and L + h, the keys play it in the game of the order, and that game is safe by Theorem 1. -/
def Spread : Prop := ∀ (X Msg ι : Type) [Fintype ι] (may : ι → ι → Prop) [IsPartialOrder ι may] (W n : ℕ)
  (e : Point Node Node Msg ↪ X) (s : ChainTree.Shape), WidthLe may W → W + Fintype.card ι / s.L ≤ n * 2 ^ s.h →
  ∃ f : ι → Fin n × Fin (1 * 2 ^ s.h) × Fin s.L, Function.Injective f ∧
    let G := ((chains e 1 s.h s.L).copies n).comap f
    let S := spread e s n may fun a => ((f a).1, pos (f a).2)
    G.Valid ∧ G.Sized n (s.h + 1) (s.L + s.h) ∧
    (∀ m, ∃ O : Opens G S may, O.cost = 1 ∧ ∀ a, O.act a = .prove (f a).1 (pos (f a).2, m) () ∧ O.entry a = ((f a).1, pos (f a).2, m)) ∧
    Unpredictable S (n * 2 ^ s.h * s.L / 2 ^ 256) ((n * (2 ^ s.h * (s.L + 2) + 1)) ^ 2 / 2 ^ 257)
end Vrf.Hash.Graph
