import SpnFromLpn.Explicit.Gates
import SpnFromLpn.Feistel.RoundFunction

/-! # The gates of the round function are listed in polynomial time -/

namespace SpnFromLpn
open Complexity

universe u
variable {α : Type u} {e : α → Tree} {k : α → ℕ}

@[ptime] theorem ptime_wires (hk : PTime e k) : PTime e fun a => wires (k a) := by
  simp only [wires, SProd.sprod, List.product]
  ptime

@[ptime] theorem ptime_hash (hk : PTime e k) : PTime e fun a => hash (k a) := by
  unfold hash
  ptime

@[ptime] theorem ptime_hashAndShuffle {tree : ∀ a, KeyedCircuit (Register (k a) ⊕ Fin 4)} {i : ∀ a, Fin (3 * k a)}
    (hk : PTime e k) (htree : PTime e tree) (hi : PTime e i) : PTime e fun a => hashAndShuffle (tree a) (i a) := by
  change PTime e fun a => relabel (fun w => Sum.inl w) (hash (k a)) ++
    relabel (fun w => Sum.elim (fun p => Sum.inl p) (fun j => Sum.inr (i a, j)) w) (tree a)
  ptime

variable {trees : ∀ a, List (KeyedCircuit (Register (k a) ⊕ Fin 4))}

@[ptime] theorem ptime_shuffleAll (hk : PTime e k) (htrees : PTime e trees) : PTime e fun a => shuffleAll (trees a) := by
  unfold shuffleAll
  ptime

@[ptime] theorem ptime_roundFunction (hk : PTime e k) (htrees : PTime e trees) :
    PTime e fun a => roundFunction (trees a) := by
  unfold roundFunction
  ptime

end SpnFromLpn
