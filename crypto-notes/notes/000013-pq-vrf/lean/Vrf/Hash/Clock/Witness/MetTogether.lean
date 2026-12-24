import Vrf.Hash.Clock.Main
/-! # The premises on long chains hold together -/
noncomputable section
namespace Vrf.Hash.Clock.Witness
open Classical Common Quantum Vrf.Core
abbrev Labelled := (Str 32 × Str 16) × Short 64
/-- With 13 chains of 1,024 values, on byte strings and messages of up to 64 bytes: 2^36 owners have distinct salts beside a program
that hashes, and thieves that need one classical or one quantum hash. Under each tree the points lie apart,
beside a thief that needs one hash. -/
theorem longMet : Finite (Short 64) ∧ (∃ e : Fin (2 ^ 36) → Point (longs 13) Labelled ↪ Bytes, Salted e ∧ (∀ u, Off (e u) (call [])) ∧
      ∀ pk, let S u := clocked (Msg := Short 64) (oracle (e u)) (.listed (call []) pk)
        (∃ A : Crowd.Thief S, (∀ i, Law.Calls Sum.isLeft (A i) 1) ∧ ∀ i, ¬ Law.Calls Sum.isLeft (A i) 0) ∧
        ∃ A : Attacker ((u : Fin (2 ^ 36)) → (S u).Pub) (Bytes ⊕ Fin (2 ^ 36) × Ask (Short 64))
          (Two (fun _ => Node) (Crowd.Reply S)) (Crowd.Forgery S), A.Caps Sum.isLeft 1 1 1 0 ∧
          ∀ i, ¬ (A.tree i).Caps Sum.isLeft (Law.Plain Sum.isLeft · 1) 0 1 0) ∧
    ∀ g, ∃ (e : Point (longs g) (Str 32 × Short 64) ↪ Bytes) (t : Top ↪ Bytes), Disjoint (Set.range e) (Set.range t) ∧
      let other : Calls Bytes (Node × (ℕ → Node)) := (fun x => (x, fun _ => x)) <$> call []
      Off e other ∧ Off t other ∧ ∀ pk, ∃ A : (clocked (Msg := Short 64) (oracle e) (.hung t other pk)).Thief,
        (∀ i, Law.Calls Sum.isLeft (A i) 1) ∧ ∀ i, ¬ Law.Calls Sum.isLeft (A i) 0 := by
  obtain ⟨ρ⟩ : Nonempty (Fin (2 ^ 36) ↪ Half) := Function.Embedding.nonempty_of_card_le (by simp)
  obtain ⟨e, -, k, o⟩ := many_witnesses.2.1 (longs 13) _ 32 16 64 ρ (by norm_num)
  refine ⟨(List.finite_length_le _ 64).to_subtype, ⟨e, k.2 ρ.injective, o, fun pk => ?_⟩, fun g => ?_⟩
  · intro S
    have : Nonempty (Crowd.Forgery S) := ⟨⟨0, 0, ⟨[], Nat.zero_le _⟩, ⟨0, ⟨0, by decide⟩, ⟨0, by decide⟩, 0, []⟩, ()⟩⟩
    exact many_witnesses.2.2 _ _ _ S
  · obtain ⟨-, e, t, -, -, d⟩ := witnesses.2.2.2.1 (longs g) 32 64 0 (by norm_num)
    have : Nonempty (Short 64) := ⟨⟨[], Nat.zero_le _⟩⟩
    refine ⟨e, t, d.1, d.2.1, d.2.2, fun pk => ?_⟩
    exact (@witnesses.2.2.2.2.2 _ _ _ _ _ _ (oracle e) (.hung t _ pk) ⟨by first | exact [] | exact default | exact (0, []) | exact ([], 0)⟩).2.2.2.1
end Vrf.Hash.Clock.Witness
