import RandomWiring.Wiring.Injection

/-!
# The search upward from the first round

This is the first half of Lemma 12.9. The nodes above a wire at level 1 are likely to form a tree up to round `L - 1`.
The search downward from the gadgets covers only a small fraction of the columns, so it leaves many outputs at the top
of this tree free.
-/

namespace RandomWiring.Exploration
open Finset Address

variable {a h d g t : ℕ} {P : Windows} {B : Seed a h} {W W₀ : Wiring a h}

/-- The seed with one more initial column. -/
def Seed.add (B : Seed a h) (y : Fin h) : Seed a h :=
  ⟨insert y B.columns, B.ports, fun x mem => mem_insert_of_mem (B.column_mem x mem)⟩

theorem Seed.IsSearch.add {S : Finset (Address a h)} (search : B.IsSearch S) (y : Fin h) : (B.add y).IsSearch S :=
  ⟨fun α mem => (search.starts α mem).imp_left mem_insert_of_mem, search.parent⟩

/-- The nodes that lie at most `t + 1` rounds above the wire `u`. -/
def above (u : Position a h) (t : ℕ) : Finset (Address a h) := onward {root (output u)} t

theorem straight_mem_above {u : Position a h} {t : ℕ} {ρ : List (Fin a)} :
    (root (output u)).straight ρ ∈ above u t ↔ ρ.length ≤ t := by
  simp [above, mem_onward, (straight_injective _).eq_iff]

theorem isSearch_above {u : Position a h} (new : u.1 ∉ B.columns) (t : ℕ) : (B.add u.1).IsSearch (above u t) := by
  have start : (B.add u.1).IsSearch {root (output u)} :=
    ⟨fun α mem => mem_singleton.1 mem ▸ ⟨mem_insert_self _ _, fun mem => new (B.column_mem _ mem)⟩, by simp⟩
  have search := start.union_onward subset_rfl t
  have mem : root (output u) ∈ onward {root (output u)} t := (straight_mem_above (u := u) (ρ := [])).2 t.zero_le
  rwa [union_eq_right.2 (singleton_subset_iff.2 mem)] at search

/-- One output of each node that lies exactly `t + 1` rounds above the wire `u`. -/
noncomputable abbrev topOutputs (W : Wiring a h) (u : Position a h) (t : ℕ) : Finset (Socket a h) :=
  exits W (root (output u)) (.inl u.2) (sequences a t)

/-- If the nodes above `u` and those near the seed form a forest, then the outputs at the top are distinct and free. -/
theorem topOutputs_free {u : Position a h} {R : ℕ} (new : u.1 ∉ B.columns)
    (forest : (B.add u.1).IsForest (B.ball R ∪ above u t) W) : #(topOutputs W u t) = a ^ t ∧
      topOutputs W u t ⊆ ofKind a h false \ (B.ports ∪ known W (B.ball R ∪ above u t)) := by
  have top (ρ) (mem : ρ ∈ sequences a t) : (root (output u)).straight ρ ∈ B.ball R ∪ above u t :=
    mem_union_right _ (straight_mem_above.2 (mem_sequences.1 mem).le)
  have isolated (ρ) (mem : ρ ∈ sequences a t) := forest _ (top ρ mem)
  have search : (B.add u.1).IsSearch (B.ball R ∪ above u t) := ((B.isSearch_ball R).add _).union (isSearch_above new t)
  refine ⟨(card_exits top isolated).trans (card_sequences _ _), exits_free search isolated (fun ρ length mem => ?_) rfl⟩
  rw [← straight_concat] at mem
  obtain mem | mem := mem_union.1 mem
  · have initial := (Seed.mem_ball.1 mem).1.1
    rw [start_straight] at initial
    exact new initial
  · simpa [mem_sequences.1 length] using straight_mem_above.1 mem

/-- Away from the seed, the search below the gadgets only goes down. -/
theorem Bottoms.mem_ball_of_ascends (E : Bottoms B P) (heights : P.H₂ ≤ P.H₁) {α : Address a h} (mem : α ∈ E.below t)
    (ascends : α.descends = false) : α ∈ B.ball (2 * P.H₁) := by
  have near {H t} (E : BottomAddresses B H) (le : H ≤ P.H₁) (mem : α ∈ E.below t) : α ∈ B.ball (2 * P.H₁) := by
    obtain mem | mem := mem_union.1 mem
    · exact Seed.mem_ball.2 ((Seed.mem_ball.1 mem).imp_right fun _ => by omega)
    · obtain ⟨β, base, ω, -, rfl⟩ := mem_onward.1 mem
      simp [E.descends β base] at ascends
  exact (mem_union.1 mem).elim (near E.lower le_rfl) (near E.upper heights)

namespace Setting
variable (X : Setting B W₀ P d g) (E : Bottoms B P)
include X

theorem card_above_le (u : Position a h) (t : ℕ) : #(above u t) ≤ a ^ (1 + 0 + t) :=
  card_onward_le X.two_le (by simp) t

/-- The search downward is very likely to leave free many outputs at level `L - 1` above a given wire at level 1. -/
theorem many_free_outputs {u : Position a h} (new : u.1 ∉ B.columns) :
    Rare a (given B.ports W₀) (d - 7 * P.H₁ + 1) fun W =>
      ¬∃ outputs ⊆ topOutputs W u (P.L - 3), a ^ (P.L - 4) ≤ #outputs ∧
        outputs ⊆ ofKind a h false \ (B.ports ∪ known W (E.below (P.ℓ₂ - P.L) ∪ above u (P.L - 3))) := by
  have := X.levels
  -- First reveal the tree above the wire, and the neighbourhood of the seed. They are likely to form a forest.
  let T := B.ball (2 * P.H₁) ∪ above u (P.L - 3)
  have search : (B.add u.1).IsSearch T := ((B.isSearch_ball _).add _).union (isSearch_above new _)
  have small : #T ≤ a ^ (3 * P.H₁ + 1) :=
    (card_union_le _ _).trans (add_le_pow X.two_le (X.card_ball_le (by omega)) (X.card_above_le u _) (by omega))
  refine (search.pr_le ((B.add u.1).IsForest T) (c := 1 / (a : ℝ) ^ d) (by positivity) fun W₁ agree forest => ?_).trans
    (add_le_inv_pow X.two_le (inv_pow_anti X.two_le (by omega))
      (X.forest (B' := B.add u.1) rfl (card_insert_le _ _) search small (by omega)))
  let O := topOutputs W₁ u (P.L - 3)
  obtain ⟨size, free⟩ : #O = a ^ (P.L - 3) ∧ O ⊆ ofKind a h false \ (B.ports ∪ known W₁ T) := topOutputs_free new forest
  -- The rest of the search goes downward, so it can use these outputs only by arriving at them.
  have avoids (W) (agree' : Agree (B.ports ∪ known W₁ T) W₁ W) (α) (mem : α ∈ E.below (P.ℓ₂ - P.L)) :
      α.departure W ∉ O := fun inO => by
    obtain ⟨kind, unknown⟩ := mem_sdiff.1 (free inO)
    rw [mem_ofKind, isLeft_departure] at kind
    rw [← search.known_eq (agree'.mono (by simp))] at unknown
    exact unknown (mem_union_right _
      (mem_known.2 ⟨α, mem_union_left _ (E.mem_ball_of_ascends (by omega) mem kind), .inl rfl⟩))
  -- It is very unlikely to arrive at a fraction `1 / a` of them.
  have few_used := X.few_used (n := P.L - 4) (X.closed.reveal agree (mateClosed_known W₁ T))
    (E.isSearch_below (P.ℓ₂ - P.L)) (fun x mem => (mem_sdiff.1 (free mem)).2) avoids
    ((card_union_le _ _).trans (add_le_pow X.two_le X.card_ports_le (X.card_known_le small) (by omega)))
    ((X.card_both_le E le_rfl).trans (Nat.pow_le_pow_of_le X.two_le (by omega)))
    (size.trans_le (Nat.pow_le_pow_of_le X.two_le (by omega))) (by omega)
  refine le_trans (Law.pr_mono_support _ fun W mem fails => le_of_not_ge fun few => fails ?_) few_used
  -- The others are the outputs that we want.
  have agree' : Agree (known W₁ T) W₁ W := agree_of_mem_given mem
  refine ⟨O \ known W (E.below (P.ℓ₂ - P.L)), sdiff_subset.trans fun x mem => ?_, ?_, fun x mem => ?_⟩
  · obtain ⟨ρ, length, rfl⟩ := mem_image.1 mem
    exact mem_image.2 ⟨ρ, length,
      (search.sameOn agree').departure_eq (mem_union_right _ (straight_mem_above.2 (mem_sequences.1 length).le)) _⟩
  · have parts := card_sdiff_add_card_inter O (known W (E.below (P.ℓ₂ - P.L)))
    have halves := add_le_pow X.two_le (le_refl (a ^ (P.L - 4))) few (k := P.L - 3) (by omega)
    omega
  · have before := free (mem_sdiff.1 mem).1
    rw [← search.known_eq agree', known_union] at before
    rw [known_union]
    simp only [mem_sdiff, mem_union, not_or] at before mem ⊢
    exact ⟨before.1, before.2.1, mem.2, before.2.2.2⟩

end Setting
end RandomWiring.Exploration
