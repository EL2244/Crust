import RandomWiring.Wiring.Upward

/-!
# Covering the first round

Lemmas 12.8 and 12.9. An input of a node of round `L` is *marked* if the node is below an accessible wire and the search
down from the gadgets has left the input free. Many inputs are marked, so the search up from a node of round 1 runs into
one of them. Here the probability of failure has to be almost as small as `1 / m`, since only a small power of `m` nodes
may be left over. We get `a ^ (7 H₁) / m` for it, up to a constant, and `a ^ (8 H₁)` such nodes. The paper has the
exponents 4 and 5, but Definition 12.2 leaves room for ours.
-/

namespace RandomWiring.Exploration
open Finset Address

variable {a h d g k : ℕ} {P : Windows} {B : Seed a h} {W W₀ : Wiring a h}

namespace Bottoms
variable (E : Bottoms B P)

/-- The event of Lemma 12.8: many nodes of round `L` are below an accessible wire and have their inputs free. -/
def ManyMarked (W : Wiring a h) : Prop :=
  ∃ I ⊆ sequences a (P.ℓ₂ - P.L), #I = a ^ (P.ℓ₂ - P.L - 1) ∧
    ∀ ω ∈ I, E.Accesses W (ω.take (P.ℓ₂ - P.J)) ∧ B.Isolated (E.below (P.ℓ₂ - P.L)) W (E.upper.target.straight ω)

/-- The node of column `y` in round 1 is below an accessible wire. -/
def Reaches (W : Wiring a h) (y : Fin h) : Prop :=
  ∃ ω ω' : List (Fin a), ω.length = P.ℓ₂ - P.J ∧ ω'.length = P.J - 1 ∧ E.Accesses W ω ∧
    (E.upper.target.straight (ω ++ ω')).column W = y

/-- It is, if a path `ρ` up from it and a path `ω` down through an accessible wire are joined by a wire at level `L`. -/
theorem reaches_of_wire (levels : 3 ≤ P.L ∧ P.L ≤ P.J ∧ P.J ≤ P.ℓ₂) {y : Fin h} {j : Fin a} {ω ρ : List (Fin a)}
    (down : ω.length = P.ℓ₂ - P.L) (up : ρ.length = P.L - 3) (accesses : E.Accesses W (ω.take (P.ℓ₂ - P.J)))
    (wire : ((root (output (y, j))).straight (ρ ++ [j])).departure W = (E.upper.target.straight (ω ++ [j])).arrival W) :
    E.Reaches W y := by
  obtain ⟨v, leaves, ω', length, path⟩ := departure_straight (W := W) (α := root (output (y, j))) rfl (ρ ++ [j])
  refine ⟨ω.take (P.ℓ₂ - P.J), ω.drop (P.ℓ₂ - P.J) ++ ([j] ++ ω'), ?_, ?_, accesses, ?_⟩
  · rw [List.length_take]
    omega
  · simp only [List.length_append, List.length_singleton, List.length_drop] at length ⊢
    omega
  · rw [← List.append_assoc, List.take_append_drop, ← List.append_assoc, straight_append,
      column_straight (wire.symm.trans leaves), path]

end Bottoms

namespace Setting
variable (X : Setting B W₀ P d g) (E : Bottoms B P)
include X

/-- **Lemma 12.8.** It is likely that many inputs are marked. -/
theorem many_marked : Rare a (given B.ports W₀) (2 * g + 2) fun W => ¬E.ManyMarked W := by
  have := X.levels
  refine Rare.many_occur X.two_le (card_sequences _ _) (by omega) fun ω length => ?_
  rw [mem_sequences] at length
  exact .and X.two_le ((X.accesses E (by rw [List.length_take]; omega)).mono X.two_le (by omega))
    (X.isolated_both E (E.upper.straight_mem_ball E.upper.target_mem (by omega)) (by omega))

/-- The search upward is small, so it uses few of the marked inputs. -/
theorem many_free_inputs {I : Finset (List (Fin a))} (subset : I ⊆ sequences a (P.ℓ₂ - P.L))
    (size : #I = a ^ (P.ℓ₂ - P.L - 1))
    (isolated : ∀ ω ∈ I, B.Isolated (E.below (P.ℓ₂ - P.L)) W (E.upper.target.straight ω)) (u : Position a h)
    (j : Fin a) : ∃ inputs ⊆ exits W E.upper.target (.inl j) I, a ^ (P.ℓ₂ - P.L - 2) ≤ #inputs ∧
      inputs ⊆ ofKind a h true \ (B.ports ∪ known W (E.below (P.ℓ₂ - P.L) ∪ above u (P.L - 3))) := by
  have := X.levels
  refine ⟨exits W E.upper.target (.inl j) I \ known W (above u (P.L - 3)), sdiff_subset, ?_, fun x mem => ?_⟩
  · have halves := add_le_pow X.two_le (le_refl (a ^ (P.ℓ₂ - P.L - 2)))
      (X.card_known_le (W := W) (X.card_above_le u (P.L - 3))) (k := P.ℓ₂ - P.L - 1) (by omega)
    have left := le_card_sdiff (known W (above u (P.L - 3))) (exits W E.upper.target (.inl j) I)
    rw [card_exits (fun ω mem => E.upper_mem_below (mem_sequences.1 (subset mem)).le) isolated, size] at left
    exact (Nat.le_sub_of_add_le halves).trans left
  · have before := exits_free (s := .inl j) (kind := true) (E.isSearch_below _) isolated
      (fun ω mem => X.step_notMem E (mem_sequences.1 (subset mem)) (Nat.sub_le _ _) j)
      (E.upper.descends E.upper.target E.upper.target_mem) (mem_sdiff.1 mem).1
    rw [known_union]
    simp only [mem_sdiff, mem_union, not_or] at before mem ⊢
    exact ⟨before.1, before.2.1, before.2.2, mem.2⟩

/-- **Lemma 12.9.** If many inputs are marked, then a given node of round 1 is very likely to be below an accessible
wire. -/
theorem reaches {y : Fin h} (new : y ∉ B.columns) :
    Rare a (given B.ports W₀) (d - 7 * P.H₁) fun W => ¬(E.ManyMarked W → E.Reaches W y) := by
  have := X.levels
  have two_le := X.two_le
  have j : Fin a := ⟨0, by omega⟩
  -- Reveal both searches. This leaves many free outputs above the node, ...
  refine X.meet (((E.isSearch_below (P.ℓ₂ - P.L)).add y).union (isSearch_above (u := (y, j)) new (P.L - 3))) (by omega)
    (X.many_free_outputs E (u := (y, j)) new) ?_
  rintro W₁ ⟨outputs, on_top, many_outputs, outputs_free⟩ ⟨W₂, same₂, fails⟩
  -- ... and, unless there is nothing to prove, many free marked inputs.
  obtain ⟨I, subset, size, marked⟩ := (Classical.not_imp.1 fails).1
  have bottom (ω) (mem : ω ∈ I) := E.upper_mem_below (mem_sequences.1 (subset mem)).le
  have back : SameOn (E.below (P.ℓ₂ - P.L)) W₂ W₁ := same₂.symm.mono (by simp)
  obtain ⟨inputs, at_bottom, many_inputs, inputs_free⟩ := X.many_free_inputs E subset size
    (fun ω mem => (marked ω mem).2.of_sameOn back subset_rfl (bottom ω mem)) (y, j) j
  have many : a ^ (g + (d + 1)) ≤ #inputs * #outputs := by
    grw [← many_inputs, ← many_outputs, ← pow_add]
    exact Nat.pow_le_pow_of_le two_le (by omega)
  -- So it is very likely that a wire joins one of the outputs to one of the inputs.
  refine ⟨inputs, outputs, inputs_free, outputs_free, many, fun W same x mem mem' => not_not.2 fun _ => ?_⟩
  obtain ⟨ω, inI, rfl⟩ := mem_image.1 (at_bottom mem)
  obtain ⟨ρ, length, wire⟩ := mem_image.1 (on_top mem')
  rw [mem_sequences] at length
  rw [← same.departure_eq (mem_union_left _ (bottom ω inI)),
    ← same.departure_eq (mem_union_right _ (straight_mem_above.2 length.le)), ← straight_concat,
    ← straight_concat] at wire
  exact E.reaches_of_wire (by omega) (mem_sequences.1 (subset inI)) length
    (((marked ω inI).1.of_sameOn back).of_sameOn (same.mono (by simp))) wire

/-- Few nodes of round 1 have two paths to one wire at level `J` below the upper target. -/
theorem few_with_two_paths : Rare a (given B.ports W₀) (2 * g + 1) fun W =>
    ¬∃ failures : Finset (List (Fin a) × List (Fin a)), #failures ≤ a ^ (P.J + 2 * P.H₂) ∧
      ∀ p ∈ sequences a (P.ℓ₂ - P.J) ×ˢ sequences a (P.J - 1), p ∉ failures →
        B.Isolated (onward {E.upper.target.straight p.1} (P.J - 1)) W (E.upper.target.straight (p.1 ++ p.2)) := by
  have := X.levels
  refine .few_fail X.two_le (c := P.ℓ₂ - P.J + (P.J - 1)) (j := d - P.J - 1 - g)
    (by rw [card_product, card_sequences, card_sequences, pow_add]) (fun p lengths => ?_) (by omega)
  simp only [mem_product, mem_sequences] at lengths
  have short {ω' : List (Fin a)} (le : ω'.length ≤ P.J - 1) : E.upper.target.straight (p.1 ++ ω') ∈ B.ball (2 * d) :=
    E.upper.straight_mem_ball E.upper.target_mem (by rw [List.length_append]; omega)
  refine X.isolated (short lengths.2.le) (fun β mem => ?_) (card_onward_le X.two_le (c := 0) (by simp) _) (by omega)
  obtain ⟨α, base, ω', le, rfl⟩ := mem_onward.1 mem
  rw [mem_singleton.1 base, ← straight_append]
  exact short le

/-- Part (c) of Definition 12.2. -/
theorem covered : Rare a (given B.ports W₀) (2 * g) fun W =>
    ¬∀ U₁ U₂, E.lower.Names W U₁ → E.upper.Names W U₂ →
      ∃ exceptions : Finset (Fin h), #exceptions ≤ a ^ (P.J + 5 * P.H₁) ∧
        ∀ y, y ∉ exceptions → W.Covered P U₁ U₂ y := by
  have := X.levels
  have two_le := X.two_le
  have columns : #(univ \ B.columns) ≤ a ^ (d + 1) :=
    (card_le_univ _).trans ((Fintype.card_fin h).trans_le ((Nat.le_mul_of_pos_right h (by omega)).trans X.le_pow))
  have few_missed := Rare.few_fail two_le (k := 2 * g + 2) (n := 8 * P.H₁) columns
    (fun y mem => X.reaches E (mem_sdiff.1 mem).2) (by omega)
  refine (((X.many_marked E).and two_le few_missed).and two_le (X.few_with_two_paths E)).imp fun W => mt ?_
  rintro ⟨⟨marked, missed, few, reached⟩, doubled, few', single⟩ U₁ U₂ names₁ names₂
  refine ⟨B.columns ∪ missed ∪ doubled.image fun p => (E.upper.target.straight (p.1 ++ p.2)).column W, ?_,
    fun y mem => ?_⟩
  · have initial : #B.columns ≤ a ^ g := X.few_initial.trans (Nat.lt_pow_self two_le).le
    exact (card_union_le _ _).trans (add_le_pow two_le
      ((card_union_le _ _).trans (add_le_pow two_le initial few (k := 8 * P.H₁ + 1) (by omega)))
      (card_image_le.trans few') (by omega))
  rw [mem_union, mem_union, not_or, not_or] at mem
  obtain ⟨ω, ω', length, length', accesses, ends⟩ := reached y (mem_sdiff.2 ⟨mem_univ _, mem.1.1⟩) mem.1.2 marked
  have isolated := single (ω, ω') (by simp [length, length']) fun twice => mem.2 (mem_image.2 ⟨_, twice, ends⟩)
  have column_eq (ω'') : (E.upper.target.straight (ω ++ ω'')).column W = (W.down (W.down U₂.target ω) ω'').1 := by
    rw [column_straight names₂.target, W.down_append]
  refine ⟨_, accesses.accessible (by omega) names₁ names₂, ω', ⟨length', column_eq ω' ▸ ends⟩, fun ω'' path => ?_⟩
  exact List.append_cancel_left (E.upper.target.straight_injective (isolated.2 _
    (mem_onward.2 ⟨_, mem_singleton_self _, ω'', path.1.le, (straight_append _ _ _).symm⟩)
    (((column_eq ω'').trans path.2).trans ends.symm)))

/-- Given the seed, the wires that enter the two gadgets are likely to have all the controls that the attacker needs. -/
theorem hasControls : Rare a (given B.ports W₀) (g + 1) fun W =>
    ¬∀ U₁ U₂, E.lower.Names W U₁ → E.upper.Names W U₂ → W.HasControls P U₁ U₂ := by
  have := X.levels
  have two_le := X.two_le
  have lower := (X.lower_controls E.lower).mono two_le (k := g + 3) (by omega)
  have upper := (X.upper_controls E.lower E.upper).mono two_le (k := g + 3) (by omega)
  have covered := (X.covered E).mono two_le (k := g + 2) (by omega)
  refine ((lower.and two_le upper).and two_le covered).imp fun W => mt fun all U₁ U₂ names₁ names₂ => ?_
  exact ⟨all.1.1 U₁ names₁, all.1.2 U₁ U₂ names₁ names₂, all.2 U₁ U₂ names₁ names₂⟩

end Setting
end RandomWiring.Exploration
