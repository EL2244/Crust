import AnyHardCode.Advice.Derivation.Giant.Free

/-! # Sets near a base

This is the heart of Lemma 11.6. Fix a large *base* `U` with the exceptions `Z`, and suppose that each set of `n + 1` points has
at most `ξ` exceptions. We show that a set `V` of `n` points near the base has at most `ξ c / (c + 1)` exceptions in `U \ Z`.

Say that `V` sticks out of the base by `e` points. These cause at most `c e` exceptions in `U \ Z`. Add to `V` a free point `j`
of the base. If all `e` points are now exceptional, then there are at most `ξ - e` other exceptions, and the two bounds give the
claim. Otherwise a symmetry exchanges one of them for `j`, and we conclude by induction on `e`. -/

noncomputable section
namespace AnyHardCode.Advice.Giant
open Complexity Equiv Finset

variable (G : Giant) {U Z V V' X Y Y' : Finset G.Ω} {φ : Perm G.Ω} {p j : G.Ω} {n ξ : ℕ}

/-! ## The sizes -/

/-- The paper's `i*`: by how many points our sets exceed the premises. -/
@[efficient] def depth : ℕ := G.loss * (G.scale.ω * 6) + 3

/-- The paper's `s`: by how many points the base exceeds them. -/
@[efficient] def spare : ℕ := G.loss * G.depth + 2 * G.depth

theorem sizes : 0 < G.loss ∧ 3 ≤ G.depth ∧ G.spare = G.loss * G.depth + 2 * G.depth ∧ G.spare ≤ G.loss * G.spare ∧
    5 * (G.loss * G.spare) ≤ G.degree ∧ 2 * G.degree ≤ G.room := by
  have pos : 0 < G.loss := Nat.mul_pos (by norm_num) G.scale.ω_pos
  refine ⟨pos, Nat.le_add_left .., rfl, Nat.le_mul_of_pos_left _ pos, ?_, G.two_mul_degree_le⟩
  have grows (k : ℕ) := Nat.mul_le_mul_left (G.scale.ω ^ k) G.scale.large
  simp only [spare, depth, loss, degree]
  linarith [grows 1, grows 2, grows 3, grows 4, grows 5, grows 6, grows 7, G.scale.ω_pos]

/-- The sizes of a base and of its exceptions. -/
def IsBase (U Z : Finset G.Ω) : Prop := #U = G.degree + G.spare ∧ #Z ≤ G.loss * G.spare

/-- The set `V`, of at most `n` points, sticks out of the base by little, and avoids many of its free points. -/
@[efficient] abbrev Near (U Z : Finset G.Ω) (n : ℕ) (V : Finset G.Ω) : Prop :=
  G.degree ≤ #V ∧ #V ≤ n ∧ #(V \ U) ≤ G.depth ∧ G.loss * #(V \ U) < #((U \ Z) \ V)

section
variable {G}

theorem Near.few (near : G.Near U Z n V) (base : G.IsBase U Z) (subset : V' ⊆ V ∪ U := by grind) : #V' ≤ G.room := by
  have := G.sizes
  grw [subset, ← card_sdiff_add_card, base.1]
  omega

/-- Exchanging an outside point for a free point of the base brings the set nearer. -/
theorem Near.exchange (near : G.Near U Z n V) (outside : p ∈ V \ U) (unused : j ∈ (U \ Z) \ V) :
    G.Near U Z n (insert j (V.erase p)) ∧ #(insert j (V.erase p) \ U) < #(V \ U) := by
  have same : #(insert j (V.erase p)) = #V := by rw [card_insert_of_notMem (by grind), card_erase_add_one (by grind)]
  have out : #(insert j (V.erase p) \ U) + 1 = #(V \ U) := by rw [← card_erase_add_one outside]; congr 2; grind
  have left : #((U \ Z) \ insert j (V.erase p)) + 1 = #((U \ Z) \ V) := by rw [← card_erase_add_one unused]; congr 2; grind
  have := G.sizes.1
  rw [Near, ← out, mul_add] at near
  omega

end

/-! ## The induction -/

/-- Each set of at most `n` points has at most `ξ` exceptions. -/
@[efficient] abbrev allMostlyFree (n ξ : ℕ) : Line F2 := ⋀ V : G.upTo n, G.mostlyFree V.1 ξ

/-- The set `V` has at most `ξ` exceptions, and at most `ξ c / (c + 1)` of them lie in `Y`. -/
@[efficient] abbrev fewerIn (Y V : Finset G.Ω) (ξ : ℕ) : Line F2 :=
  ⋁ X : {X : G.upTo ξ // (G.loss + 1) * #(X.1 ∩ Y) ≤ G.loss * ξ}, G.freeBut V X.1.1

/-- This too can be pulled back along a symmetry. -/
@[efficient] def pullFewer (few : #V' ≤ G.room) (maps : ∀ p ∈ V, φ p ∈ V' ∧ (p ∈ Y → φ p ∈ Y')) :
    G.moves φ V ⋏ G.fewerIn Y' V' ξ ⊢ G.fewerIn Y V ξ :=
  derive there & fewer => fewer.cases fun X' free =>
    let X := {p ∈ V | φ p ∈ X'.1.1}
    have all : #X ≤ #X'.1.1 := card_le_card_of_injOn φ (by grind [Set.MapsTo]) φ.injective.injOn
    have some : #(X ∩ Y) ≤ #(X'.1.1 ∩ Y') := card_le_card_of_injOn φ (by grind [Set.MapsTo]) φ.injective.injOn
    .intro ⟨⟨X, G.mem_upTo.2 ((G.mem_upTo.1 X'.1.2).imp all.trans all.trans)⟩, (Nat.mul_le_mul_left _ some).trans X'.2⟩ <|
      G.pullBack (X := X) few (by grind) ⟮there, free⟯

/-- Adding a free point `j` of the base. The points outside the base cause few exceptions inside it. -/
@[efficient] def addPoint (base : G.IsBase U Z) (near : G.Near U Z n V) (modest : ξ ≤ G.loss * G.depth) :
    G.freeBut U Z ⋏ G.allMostlyFree (n + 1) ξ ⊢ ⋁ j : ↥((U \ Z) \ V),
      ⋁ X : {X : G.upTo ξ // j.1 ∉ X.1 ∧ #(X.1 ∩ (U \ Z)) ≤ G.loss * #(V \ U)}, G.freeBut (insert j.1 V) X.1.1 :=
  derive inBase & all =>
    (G.newPoints (V ∪ U) #(V \ U) (near.few base) subset_union_right (by rw [union_sdiff_right]) ⟮inBase⟯).cases fun Δ wide =>
      have lost := (G.mem_upTo.1 Δ.2).1
      let j := search (fun j => j ∈ (U \ Z) \ V ∧ j ∉ Δ.1) (exists_mem_notMem_of_card_lt_card (by omega))
      have few : #(insert j.1 V) ≤ G.room := near.few base
      (all.at ⟨insert j.1 V, G.mem_upTo.2 ⟨by grw [card_insert_le]; omega, few⟩⟩).cases fun X free =>
        have overlap : #X.1 + #(Z ∪ Δ.1) + 3 ≤ #(insert j.1 V) := by
          have := G.sizes
          grw [(G.mem_upTo.1 X.2).1, card_union_le, base.2, lost, near.2.2.1, ← subset_insert]
          omega
        have fewer : #(X.1 ∩ (Z ∪ Δ.1)) ≤ #X.1 := card_le_card inter_subset_left
        .intro ⟨j.1, j.2.1⟩ <| .intro ⟨⟨X.1 ∩ (Z ∪ Δ.1), G.mem_upTo.2 ((G.mem_upTo.1 X.2).imp fewer.trans fewer.trans)⟩,
            by grind, (card_le_card (by grind)).trans lost⟩ <|
          G.union few overlap ⟮free, G.subset (near.few base) (by grind) ⟮wide⟯⟯

/-- If an outside point `p` is free along with `j`, then a 3-cycle takes `V` to a set that has `j` in the place of `p`. -/
@[efficient] def exchange (base : G.IsBase U Z) (near : G.Near U Z n V) (modest : #X ≤ G.loss * G.depth)
    (outside : p ∈ V \ U ∧ p ∉ X) (unused : j ∈ (U \ Z) \ V ∧ j ∉ X) :
    G.freeBut (insert j V) X ⋏ G.fewerIn (U \ Z) (insert j (V.erase p)) ξ ⊢ G.fewerIn (U \ Z) V ξ :=
  let b := search (fun b => b ∈ V ∧ b ∉ V \ U ∪ Z ∪ X) <| exists_mem_notMem_of_card_lt_card <| by
    have := G.sizes
    grw [card_union_le, card_union_le, base.2]
    omega
  have distinct : p ≠ b.1 ∧ p ≠ j ∧ b.1 ≠ j := by grind
  have even : Perm.threeCycle p b.1 j ∈ altOn (insert j V \ X) := by apply altOn_le_iff.1 le_rfl <;> grind
  derive free & nearer =>
    have cycle : G.moves (Perm.threeCycle p b.1 j) V := G.widen (by grind) ⟮G.shuffle _ (near.few base) even ⟮free⟯⟯
    G.pullFewer (near.few base) (by grind [Perm.threeCycle_apply]) ⟮cycle, nearer⟯

variable {G} in
/-- Otherwise the exceptions in the base are few in two ways. -/
theorem fewer_of_outside_exceptional (all : V \ U ⊆ X) (total : #X ≤ ξ) (caused : #(X ∩ (U \ Z)) ≤ G.loss * #(V \ U)) :
    (G.loss + 1) * #(X ∩ (U \ Z)) ≤ G.loss * ξ := by
  have : #(X ∩ (U \ Z)) + #(V \ U) ≤ ξ := by
    rw [← card_union_of_disjoint (by grind [disjoint_left])]
    exact (card_le_card (by grind)).trans total
  nlinarith

/-- **A set near the base has fewer exceptions among the free points of the base.** -/
@[efficient] def nearBase (V : Finset G.Ω) (base : G.IsBase U Z) (near : G.Near U Z n V) (modest : ξ ≤ G.loss * G.depth) :
    G.freeBut U Z ⋏ G.allMostlyFree (n + 1) ξ ⊢ G.fewerIn (U \ Z) V ξ :=
  let sets := {V ∈ G.upTo n | G.Near U Z n V}
  have mem {V} : V ∈ sets ↔ G.Near U Z n V :=
    mem_filter.trans (and_iff_right_of_imp fun near => G.mem_upTo.2 ⟨near.2.1, near.few base⟩)
  let nearer (V : sets) := ⋀ V' : {V' : sets // #(V'.1 \ U) < #(V.1 \ U)}, G.fewerIn (U \ Z) V'.1.1 ξ
  let conclude (V : sets) (j : ↥((U \ Z) \ V.1)) (X : {X : G.upTo ξ // j.1 ∉ X.1 ∧ #(X.1 ∩ (U \ Z)) ≤ G.loss * #(V.1 \ U)}) :
      G.freeBut (insert j.1 V.1) X.1.1 ⋏ nearer V ⊢ G.fewerIn (U \ Z) V.1 ξ :=
    have near := mem.1 V.2
    have total := (G.mem_upTo.1 X.1.2).1
    if all : V.1 \ U ⊆ X.1.1 then derive free & _ =>
      .intro ⟨X.1, fewer_of_outside_exceptional all total X.2.2⟩ (G.subset (near.few base) (by grind) ⟮free⟯)
    else derive free & earlier =>
      let p := search (fun p => p ∈ V.1 \ U ∧ p ∉ X.1.1) (not_subset.1 all)
      have next := near.exchange p.2.1 j.2
      G.exchange base near (total.trans modest) p.2 ⟨j.2, X.2.1⟩ ⟮free, earlier.at ⟨⟨_, mem.2 next.1⟩, next.2⟩⟯
  ascend _ (fun V : sets => G.fewerIn (U \ Z) V.1 ξ) (fun V => #(V.1 \ U)) (i := ⟨V, mem.2 near⟩) fun V =>
    derive given & earlier => (G.addPoint base (mem.1 V.2) modest ⟮given⟯).cases fun j some =>
      some.cases fun X free => conclude V j X ⟮free, earlier⟯

end AnyHardCode.Advice.Giant
