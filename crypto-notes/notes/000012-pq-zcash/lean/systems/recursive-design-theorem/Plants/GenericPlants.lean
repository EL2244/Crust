import Plants.ValidatorPlants
/-! Deliberate faults in any validator that satisfies MainClaim, and so in the validator theR. -/
open Classical
namespace ReadStatement.Planted
attribute [local irreducible] real keyOf lits kec
/-- MainClaim survives replacing run, and nothing else, by a function that accepts every chain that parses and lists a Keccak collision on two inputs of 21 lanes, which exists by counting. -/
theorem run_hole {V} (d : MainClaim V) : ∃ a b, a.length = 21 ∧ b.length = 21 ∧ a ≠ b ∧ w4 (kec 12 a) 0 = w4 (kec 12 b) 0 ∧ MainClaim {V with run := fun _ fl _ bs => if Cut fl ∧ (parse bs).isSome then some ([], [], [a, b]) else none} := by
  have := Fintype.ofFinite W
  obtain ⟨x, y, n, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun x : W × W => w4 (kec 12 (x.1.l ++ x.2.l ++ List.replicate 13 (0 : U))) 0) (by
    rw [Fintype.card_prod]; have := Fintype.one_lt_card (α := W); nlinarith)
  refine ⟨x.1.l ++ x.2.l ++ List.replicate 13 (0 : U), y.1.l ++ y.2.l ++ List.replicate 13 (0 : U), rfl, rfl, fun h => n (by
    obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ := x; obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ := y
    simpa [W.l, and_assoc] using h), e, d.1, ⟨fun c fl ad bs r m => ?_, d.2.1.2⟩, d.2.2.1, d.2.2.2.1, fun P Q => by simp only [reads_run]; exact d.2.2.2.2.1 P Q, fun c fl ad bs r m => ?_⟩
  · simp only [Option.mem_def] at m; split at m <;> cases m; exact ⟨nofun, by simp; omega⟩
  · simp only [Option.mem_def] at m; split at m <;> cases m
    obtain ⟨t, p⟩ := ‹_ ∧ _›; obtain ⟨ch, p⟩ := Option.isSome_iff_exists.1 p
    refine ⟨t, ch, p, fun L N _ _ _ _ => .inl ⟨.inr (x.1.l ++ x.2.l ++ List.replicate 13 (0 : U)), ⟨by simp, rfl⟩, .inr ⟨.inr (y.1.l ++ y.2.l ++ List.replicate 13 (0 : U)), ⟨by simp, rfl⟩, fun h => n ?_, by exact e⟩⟩⟩
    obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ := x; obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ := y
    simpa [W.l, and_assoc] using h
/-- Kind 0 of the validator mkR has no row and no kid: ANY table is a node of Ext. -/
theorem junk_node (pk fl ad y v L) (h : Ext (mkR pk) fl ad L) : Ext (mkR pk) fl ad (⟨y, 0, v⟩ :: L) := by
  refine ⟨fun r m => ?_, fun u m => ?_, h⟩
  · simp only [mkR, rowsN] at m; split at m; split at m; split at m; split at m
    all_goals first | (rename_i a; exact absurd a (by decide)) | cases m
  · have k : ∀ F A w, kidsN F A 0 w = [] := fun F A w => by have e : (NodeTexts.txt lits F 0).1.2 = [] := rfl; simp only [kidsN, e, true_or, if_true]
    simp [mkR, adv, kidsI, k] at m
#print axioms run_hole
#print axioms junk_node
end ReadStatement.Planted
