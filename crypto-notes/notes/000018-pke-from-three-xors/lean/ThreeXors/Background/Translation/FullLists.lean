import ThreeXors.Definitions

/-! # Lists of all elements

The files of this folder translate between two sets of notions. The working definitions, in `ThreeXors.Definitions`, are
elementary: an input is one string of bits, and a probability is a fraction of a list of outcomes. The proofs use those
of the library `Foundations`, which has finite types and distributions.

A list of outcomes stands for the uniform distribution if it has each element of its type exactly once (`Full`). This
holds for the lists that the working definitions use: strings, pairs and tuples. -/

namespace ThreeXors

/-- The list contains each element of the type, without repetition. -/
def Full {α : Type} (l : List α) : Prop := l.Nodup ∧ ∀ a, a ∈ l

/-- An injective function of two arguments takes no value twice on two lists without repetition. -/
theorem nodup_flatMap_map {α β γ : Type} {l : List α} {k : List β} (f : α → β → γ)
    (hf : ∀ a b a' b', f a b = f a' b' → a = a' ∧ b = b') (hl : l.Nodup) (hk : k.Nodup) :
    (l.flatMap fun a => k.map (f a)).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_flatMap]
  refine ⟨fun a _ => List.pairwise_map.2 (hk.imp fun h e => h (hf _ _ _ _ e).2), hl.imp fun h x hx y hy e => ?_⟩
  obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx
  obtain ⟨b', _, rfl⟩ := List.mem_map.1 hy
  exact h (hf _ _ _ _ e).1

/-- The pairs from two full lists form a full list. -/
theorem Full.pairs {α β : Type} {l : List α} {k : List β} (hl : Full l) (hk : Full k) : Full (pairs l k) :=
  ⟨nodup_flatMap_map (fun a b => (a, b)) (fun _ _ _ _ e => Prod.mk.inj e) hl.1 hk.1,
   fun (a, b) => List.mem_flatMap.2 ⟨a, hl.2 a, List.mem_map.2 ⟨b, hk.2 b, rfl⟩⟩⟩

/-- The tuples from a full list form a full list. -/
theorem Full.tuples {α : Type} {l : List α} (hl : Full l) : ∀ n, Full (tuples l n)
  | 0 => ⟨List.pairwise_singleton _ _, fun _ => List.mem_singleton.2 (funext nofun)⟩
  | n + 1 => by
    have ih := Full.tuples hl n
    refine ⟨nodup_flatMap_map snoc (fun g v g' v' e => ⟨funext fun i => ?_, ?_⟩) ih.1 hl.1, fun f => ?_⟩
    · simpa [snoc] using congrFun e i.castSucc
    · simpa [snoc] using congrFun e (Fin.last n)
    · refine List.mem_flatMap.2
        ⟨fun i => f i.castSucc, ih.2 _, List.mem_map.2 ⟨f (Fin.last n), hl.2 _, funext fun i => ?_⟩⟩
      unfold snoc
      split
      · rfl
      · exact congrArg f (Fin.ext (by have := i.2; simp; omega))

/-- The list `bits n` has each string of n bits exactly once. -/
theorem full_bits (n : Nat) : Full (bits n) := Full.tuples ⟨by decide, by decide⟩ n

end ThreeXors
