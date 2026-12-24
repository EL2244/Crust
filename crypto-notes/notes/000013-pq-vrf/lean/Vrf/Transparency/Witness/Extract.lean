import Vrf.Transparency.Main.Changes
import Vrf.Transparency.Witness.Toy
/-! # Extraction from the root: a small tree is read, and the game is won exactly by what was not hashed in time -/
noncomputable section
namespace Vrf.Transparency.Extract.Small
open Classical Common Vrf.Nizk Merkle Toy

/-- A tree of two leaves is read from six queries, and the one name that was hashed is found. -/
theorem reads : directory (X := ℕ) (fun y : Bool => !y) (fun _ => []) [id] ⟨[(7, true)],
    [(.root () 5, 6), (.node 3 4, 5), (.leaf true 2, 4), (.leaf false 1, 3), (.wrap 20, 2), (.wrap 10, 1)]⟩ 6 = [(7, 10)] := by
  simp [directory, leaves, pre, below, leafAt, List.find?_cons]
abbrev Nd := Free Unit Unit Unit
def s : Setup (fun _ : Empty => Unit) Unit Unit Unit Unit Unit Unit Nd where
  L := ⟨fun _ => pure ((), ()), fun _ _ => True, fun _ _ => id, fun _ _ => True, fun _ => ⟨trivial, trivial⟩, fun _ => pure (), fun _ _ => .pure ()⟩
  inv _ _ := id
  pub := id
  known _ := []
  zero := .zero
  bits := []
abbrev Wd := World (Hashes (fun _ : Empty => Unit) Unit Unit Unit Unit Unit Nd) fun _ : Empty => Unit
/-- Fixed hashes, one to one on the tree. -/
def E : Env _ (Two (Hashes (fun _ : Empty => Unit) Unit Unit Unit Unit Unit Nd) fun _ : Empty => Unit) :=
  .fixed fun | .inl (.inl _) => () | .inl (.inr (.inl _)) => () | .inl (.inr (.inr a)) => (free []).hash a | .inr _ => ()
/-- The server publishes the root of one entry. It may skip the query for the name, or those for the tree. -/
def server (name tree : Bool) : Wd (Published Unit Nd (Unit × Unit) × Unit) := do
  if name then call (Sum.inl (Sum.inr (Sum.inl ())))
  if tree then discard (call (Sum.inl (Sum.inr (Sum.inr (.wrap ())))) >>= fun w : Nd => call (Sum.inl (Sum.inr (Sum.inr (.leaf () w)))) >>=
    fun h : Nd => call (Sum.inl (Sum.inr (Sum.inr (.root () h)))))
  pure (⟨(), .root () (.leaf () (.wrap ())), (), ()⟩, ())
def chance (name tree : Bool) : ℝ := E.Pr ((·.1.1) <$> (sent s.L.rel).ideal true
  (game s (server name tree) fun _ _ => pure ⟨(), ⟨(), some (), [], none⟩, [((), ())], (), ()⟩))
/-- The honest server's lookup agrees with the directory. The same lookup is accepted and differs from it if the name or the tree
was not hashed before the root. -/
theorem outcomes : chance true true = 0 ∧ chance false true = 1 ∧ chance true false = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [chance, Env.Pr, E, Env.law_fixed] <;> show ((PMF.pure _ : PMF Prop) True).toReal = _ <;>
    simp [sent, s, directory, leaves, pre, below, leafAt, find, free, Labelling.rel]
end Vrf.Transparency.Extract.Small
