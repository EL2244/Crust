import Vrf.Vole.Sound.Witness.Pins
/-! # Pins: the extractor reads its list, and does not search -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z St W K : Type} {V : Z → Type} (O : Ops R Z V) (F : Faker O)
  (U : Outer R St W K) (once : Prop) (t : ℕ)

/-- What the extractor returns is read from the string of a group, which sums the seeds that the list holds for all its leaves. -/
theorem pin_reader (L s π w) (h : (O.system F U once t).extract L s π = some w) :
    ∃ σ, ∃ (f : S.First) (i : {i // S.lead i}) (e : Idx (S.n i) → S.Seed × S.Tape i),
      (∀ j, F.seed L σ i j (f.1 i j) = some (e j)) ∧ ∃ c, U.read s π.later.m0 c π.later.m1 π.later.msgs
        (∑ j, Sum.elim (S.head (e j).1) (e j).2.2.1 + Sum.elim (0 : Bits S.Head) (f.2.1.1 i)) = some w := by
  obtain ⟨⟨c, x⟩, m, r⟩ := List.mem_filterMap.1 (List.mem_of_find?_eq_some h)
  unfold Ops.candidates at m
  dsimp only at m
  generalize val _ (O.salt _ _) = σ at m
  rcases e : val _ (O.recover σ π) with _ | y <;> rw [e] at m
  · cases m
  obtain ⟨x', m, k⟩ := List.mem_map.1 m
  obtain ⟨i, -, m⟩ := List.mem_filterMap.1 m
  unfold Ops.candidate at m
  split_ifs at m with a
  cases m; cases k
  exact ⟨σ, y.1, i, _, fun j => (Option.some_get (a j)).symm, _, r⟩
/-- In the hashed forms a seed is found only in a query for that leaf, whose answer has the commitment. -/
theorem pin_seed {X : Space (S := S)} {T e C sa co} (d n short op path L σ i j c s u)
    (h : (hashedFaker (R := R) (X := X) (T := T) (e := e) (C := C) (sa := sa) (co := co) d n short op path).seed L σ i j c = some (s, u)) :
    ⟨.leaf σ i j s, u⟩ ∈ L ∧ u.1 = c := by
  obtain ⟨⟨z, v⟩, m, k⟩ := List.exists_of_findSome?_eq_some h
  cases z <;> try cases k
  dsimp only at k
  split_ifs at k with a b
  subst a
  obtain ⟨rfl, b, rfl⟩ := b
  cases b; cases k
  exact ⟨m, rfl⟩
end Vrf.Vole
