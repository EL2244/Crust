import NodeStrings.Plants.CapPlants
import Validator.FirmFiles
/-! Plants on loads: a node that loads inside the notice, or loads files that V refuses, fails Replay. -/
namespace ByteValidator.CapPlants
theorem inside {W ι δ g m b f s r} {n : Node} (h : n.after δ g m ≠ none) (F : ∀ i, let y := ghost (m.take i); Firm W y.c (ι y.fl)) (t : Node.after n δ g (m ++ [(.load b f s, r)]) ≠ none)
    (x : let y := ghost m; (∃ z ∈ b, z.t0 < y.len + y.c.notice) ∨ s ≠ y.c.stop ∧ min s y.c.stop < y.len + y.c.notice) : ¬ Replay W n ι δ := fun R =>
  have u := ((R g m _ h F _ (.inl rfl)).1 t).1
  x.elim (fun ⟨z, a, d⟩ => (u.1 z a).not_gt d) fun ⟨a, d⟩ => by have := u.2.resolve_left a; omega
theorem refused {W ι δ g m b f s r} {n : Node} (h : n.after δ g m ≠ none) (F : ∀ i, let y := ghost (m.take i); Firm W y.c (ι y.fl)) (t : Node.after n δ g (m ++ [(.load b f s, r)]) ≠ none)
    (x : let y := ghost (m ++ [(.load b f s, r)]); W.run y.c (ι y.fl) r g [] = none) : ¬ Replay W n ι δ := fun R =>
  ((R g m _ h F _ (.inr ⟨rfl, _, _, _, rfl⟩)).1 t).2 x
/-- An announced branch stays through a load, and falls to an undo below its word. -/
theorem stays : let y : Ghost := ⟨late 3 10 2, [], [[], []], 2⟩; (y.next (.load [] [] 9)).c.brs.length = 1 ∧ ((y.next (.go 1 [])).next (.load [] [] 9)).c.brs.length = 0 := ⟨rfl, rfl⟩
end ByteValidator.CapPlants
#print axioms ByteValidator.CapPlants.inside
#print axioms ByteValidator.CapPlants.refused
