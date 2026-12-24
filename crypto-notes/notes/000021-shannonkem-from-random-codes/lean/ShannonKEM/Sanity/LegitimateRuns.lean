import ShannonKEM.Statements.ManyKeys
/-!
# Legitimate runs of the game with corruptions

A program of four steps writes its indices with two constant wires.
-/
noncomputable section
namespace ShannonKEM.KEM.Sanity
open Classical Params Function Sum

theorem legitimate_runs : LegitimateRuns := by
  intro P U S h d net s s' u
  refine ⟨fun w => ⟨net.index.injective.extend_apply _ _ s, net.index.injective.extend_apply _ _ s',
    net.userIndex.injective.extend_apply _ _ u⟩, ?_⟩
  -- Two wires hold the constants, and the answers go to the others.
  let In := Fin U × (P.KeyPosition ⊕ Fin 320) ⊕ Fin S × P.CiphertextPosition
  let constant (b : Bit) : In ⊕ Bit ⊕ ℕ := inr (inl b)
  let away (n : ℕ) : Fin n ↪ In ⊕ Bit ⊕ ℕ := ⟨fun i => inr (inr i), fun _ _ => by simp [Fin.ext_iff]⟩
  let Ready (z : State (In ⊕ Bit ⊕ ℕ)) : Prop := ∀ b, z.wires (constant b) = b
  have keep {n} {z} (ready : Ready z) (x) : Ready (z.write (away n) x) := fun b =>
    (extend_apply' _ _ _ (by rintro ⟨i, same⟩; cases same)).trans (ready b)
  have read {z} (ready : Ready z) (x : Bits (Fin 128)) : z.wires ∘ (constant ∘ x) = x :=
    funext fun i => ready (x i)
  let first : Step (P.networkQueries h d) (In ⊕ Bit ⊕ ℕ) :=
    .gate (fun _ _ => 1) (constant 0) (constant 0) (constant 1)
  have start (O x) : Ready (first.run O (.start x)) := fun b => by
    change extend (fun _ : Unit => constant 1) (fun _ => (1 : Bit)) _ (constant b) = b
    rcases (by decide : ∀ b : Bit, b = 0 ∨ b = 1) b with rfl | rfl
    · exact extend_apply' _ _ _ (by rintro ⟨_, same⟩; simp [constant] at same)
    · exact (injective_of_subsingleton fun _ : Unit => constant 1).extend_apply _ _ ()
  let E : P.NetworkAttacker U S h d := ⟨Bit ⊕ ℕ,
    [first, .ask .test (constant ∘ net.index s) (away _), .ask .reveal (constant ∘ net.index s') (away _),
      .ask .corrupt (constant ∘ net.userIndex u) (away _)], fun _ => constant 1⟩
  refine ⟨E, fun w => ?_⟩
  have one := start (net.oracles w) (uncurry w.user ⧺ uncurry w.ciphertext)
  have asked : queriesOf (net.oracles w) E.steps (.start (uncurry w.user ⧺ uncurry w.ciphertext)) =
      [⟨.test, net.index s⟩, ⟨.reveal, net.index s'⟩, ⟨.corrupt, net.userIndex u⟩] :=
    congrArg₂ _ (congrArg _ (read one _)) <| congrArg₂ _ (congrArg _ (read (keep one _) _)) <|
      congrArg₂ _ (congrArg _ (read (keep (keep one _) _) _)) rfl
  refine ⟨asked, ?_⟩
  rw [Network.Accepts, asked, and_iff_right (show E.run _ _ () = 1 from keep (keep (keep one _) _) _ 1)]
  simp [eq_comm]

end ShannonKEM.KEM.Sanity
