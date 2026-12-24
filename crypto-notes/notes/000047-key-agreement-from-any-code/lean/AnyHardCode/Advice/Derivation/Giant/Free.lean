import AnyHardCode.Advice.Derivation.Giant.Moves
import AnyHardCode.Advice.Derivation.Stabilizer
import AnyHardCode.Advice.Groups.SmallIndex

/-! # Free points and exceptional points

The line `G.freeBut V X` says that the symmetries can make every even permutation of `V \ X`, while they keep the rest of `V` in
place. It is the paper's `Tw(V, V \ X)`. We call the points of `X` *exceptional*, and the others *free*. Here are the paper's
four rules for such lines. The last shows that each new point costs only logarithmically many exceptions. -/

noncomputable section
namespace AnyHardCode.Advice.Giant
open Complexity Equiv Finset

variable (G : Giant) {V V' X X' Y : Finset G.Ω} {σ φ : Perm G.Ω}

open Classical in
/-- The even permutations of a small set, as a list. -/
@[efficient] def evens (Y : Finset G.Ω) : Finset (Perm G.Ω) := {σ ∈ G.perms | σ ∈ alternatingGroup G.Ω ∧ ∀ p ∉ Y, σ p = p}

section
variable {G}

theorem mem_altOn_of_evens (σ : G.evens Y) : σ.1 ∈ altOn Y := by
  classical exact mem_altOn_iff_fixes.2 (mem_filter.1 σ.2).2

theorem mem_evens (few : #V ≤ G.room) : σ ∈ G.evens (V \ X) ↔ σ ∈ altOn (V \ X) := by
  simp only [evens, mem_filter, ← mem_altOn_iff_fixes, and_iff_right_iff_imp]
  intro even
  obtain ⟨φ, listed, agrees⟩ := G.exists_mem_perms σ few
  rwa [← Perm.ext fun p => agrees p (or_iff_not_imp_left.2 (preserves_of_mem_altOn even p).2)]

theorem closure_evens (few : #V ≤ G.room) : Subgroup.closure (G.evens (V \ X)) = altOn (V \ X) :=
  (congrArg _ (Set.ext fun _ => mem_evens few)).trans (Subgroup.closure_eq _)

end

/-- All points of `V` are free, except those of `X`. -/
@[efficient] abbrev freeBut (V X : Finset G.Ω) : Line F2 := ⋀ σ : G.evens (V \ X), G.moves σ.1 V

/-- At most `ξ` points of `V` are exceptional. This is the paper's `P_ξ(V)`. -/
@[efficient] abbrev mostlyFree (V : Finset G.Ω) (ξ : ℕ) : Line F2 := ⋁ X : G.upTo ξ, G.freeBut V X.1

/-- One even permutation of the free points. -/
@[efficient] def shuffle (σ : Perm G.Ω) (few : #V ≤ G.room) (even : σ ∈ altOn (V \ X)) : G.freeBut V X ⊢ G.moves σ V :=
  derive free => free.at ⟨σ, (mem_evens few).2 even⟩

/-- **Pull-back.** A point is free if a symmetry takes it to a free point. -/
@[efficient] def pullBack (few : #V' ≤ G.room) (maps : ∀ p ∈ V, φ p ∈ V' ∧ (φ p ∈ X' → p ∈ X)) :
    G.moves φ V ⋏ G.freeBut V' X' ⊢ G.freeBut V X :=
  derive there & free => .all fun σ =>
    have even : φ * σ.1 * φ⁻¹ ∈ altOn (V' \ X') := by
      obtain ⟨even, fixes⟩ := mem_altOn_iff_fixes.1 (mem_altOn_of_evens σ)
      exact mem_altOn_iff_fixes.2 ⟨Subgroup.Normal.conj_mem inferInstance _ even φ, φ.surjective.forall.2 fun p _ => by
        simpa using fixes p (by grind)⟩
    have shuffled : G.moves (φ * σ.1) V := G.multiply (by simp +contextual [maps]) ⟮G.shuffle _ few even ⟮free⟯, there⟯
    G.divide (by simp +contextual [preserves_of_mem_altOn (mem_altOn_of_evens σ)]) ⟮there, shuffled⟯

/-- **Subset.** -/
@[efficient] def subset (few : #V' ≤ G.room) (subset : ∀ p ∈ V, p ∈ V' ∧ (p ∈ X' → p ∈ X)) : G.freeBut V' X' ⊢ G.freeBut V X :=
  derive free => G.pullBack (φ := 1) few subset ⟮G.identity _ V ⟮.nothing⟯, free⟯

/-- The product of two even permutations of the free points. -/
@[efficient] def times (σ τ : G.evens (V \ X)) (V' : Finset G.Ω) (subset : V ⊆ V') :
    G.moves σ.1 V' ⋏ G.moves τ.1 V' ⊢ G.moves (σ.1 * τ.1) V' :=
  G.multiply fun p mem => ⟨mem, by grind [preserves_of_mem_altOn (mem_altOn_of_evens τ) p], rfl⟩

/-- **Union.** Alternating groups that overlap generate the alternating group of the union. -/
@[efficient] def union (few : #V ≤ G.room) (overlap : #X + #X' + 3 ≤ #V) :
    G.freeBut V X ⋏ G.freeBut V X' ⊢ G.freeBut V (X ∩ X') :=
  have generated : Subgroup.closure ↑(G.evens (V \ X) ∪ G.evens (V \ X')) = altOn (V \ (X ∩ X')) := by
    rw [coe_union, Subgroup.closure_union, closure_evens few, closure_evens few, sdiff_inter_distrib_right, altOn_union]
    grw [← sdiff_union_distrib, ← le_card_sdiff, card_union_le]
    omega
  concat (G.moves · V) _ _ ≫ each fun σ =>
    generate (G.moves · V) (G.evens (V \ (X ∩ X'))) _ (generated ▸ fun _ => (mem_evens few).2) (G.identity _ V)
      (fun σ τ => G.times σ τ V subset_rfl) σ.1 (generated ▸ mem_altOn_of_evens σ)

/-! ## New points -/

/-- The paper's `c`: the number of exceptions that one new point can cause. -/
@[efficient] def loss : ℕ := 12 * G.scale.ω

/-- The ways to place the points of `E`. -/
@[efficient] def places (E : Finset G.Ω) : Finset (E → G.Ω) := G.perms.image fun φ p => φ p.1

/-- If a subgroup's index is at most the number of places for the new points, it leaves few exceptions, by Lemma 11.5. -/
theorem exists_exceptions (few : #V' ≤ G.room) (subset : V ⊆ V') {j : ℕ} (new : #(V' \ V) ≤ j) (K : Subgroup (Perm G.Ω))
    (le : ∀ σ ∈ K, σ ∈ G.evens (V \ X)) (index : #(G.evens (V \ X)) ≤ Fintype.card (G.places (V' \ V)) * Nat.card K) :
    ∃ Δ : G.upTo (G.loss * j), ∀ σ ∈ G.evens (V' \ (X ∪ Δ.1)), σ ∈ K := by
  have order : Nat.card (altOn (V \ X)) = #(G.evens (V \ X)) :=
    Nat.subtype_card _ fun _ => mem_evens ((card_le_card subset).trans few)
  have places : Fintype.card (G.places (V' \ V)) ≤ 2 ^ (G.scale.ω * j) := by
    grw [Fintype.card_coe, card_le_univ, Fintype.card_fun, Fintype.card_coe, G.card_le, pow_mul, new]
  obtain ⟨Y, -, lost, contains⟩ := exists_altOn_le (k := G.scale.ω * j) (fun σ mem => mem_altOn_of_evens ⟨σ, le σ mem⟩)
    (by grw [order, index, places])
  refine ⟨⟨(V \ X) \ Y ∪ V' \ V, G.mem_upTo.2 ⟨?_, (card_le_card (by grind)).trans few⟩⟩, fun σ mem => contains ?_⟩
  · grw [card_union_le, lost, new, loss]
    nlinarith [G.scale.ω_pos]
  · exact mem_altOn.2 ((mem_altOn.1 (mem_altOn_of_evens ⟨σ, mem⟩)).imp_right (·.trans (by grind)))

/-- **New points.** Extend each even permutation to the new points. There are few places for these, so a subgroup of small index
fixes them all. -/
@[efficient] def newPoints (V' : Finset G.Ω) (j : ℕ) (few : #V' ≤ G.room) (subset : V ⊆ V') (new : #(V' \ V) ≤ j) :
    G.freeBut V X ⊢ ⋁ Δ : G.upTo (G.loss * j), G.freeBut V' (X ∪ Δ.1) :=
  have few' := (card_le_card subset).trans few
  let lands (σ : Perm G.Ω) (place : G.places (V' \ V)) : Line F2 :=
    ⋁ φ : {φ : G.extensions σ V // ∀ p, φ.1 p.1 = place.1 p}, G.moves φ.1.1 V'
  let extend (σ : Perm G.Ω) : G.moves σ V ⊢ ⋁ place, lands σ place := derive known =>
    (G.extend V' subset few ⟮known⟯).cases fun φ extended =>
      .intro ⟨fun p => φ.1 p.1, mem_image_of_mem _ (mem_filter.1 φ.2).1⟩ (.intro ⟨φ, fun _ => rfl⟩ extended)
  let divide (σ τ : G.evens (V \ X)) (place) : lands σ.1 place ⋏ lands τ.1 place ⊢ G.moves (σ.1⁻¹ * τ.1) V' :=
    derive first & second => first.cases fun φ first => second.cases fun ψ second => G.divide (fun p mem => by
      obtain ⟨inside, outside⟩ := preserves_of_mem_altOn (mul_mem (inv_mem (mem_altOn_of_evens σ)) (mem_altOn_of_evens τ)) p
      by_cases old : p ∈ V
      · exact ⟨mem, subset (inside.2 old), by rw [agrees φ.1 _ (inside.2 old), agrees ψ.1 _ old]; simp⟩
      · rw [outside old]
        exact ⟨mem, mem, (φ.2 ⟨p, mem_sdiff.2 ⟨mem, old⟩⟩).trans (ψ.2 _).symm⟩) ⟮first, second⟯
  inGate _ (fun σ => extend σ.1) ≫
  stabilize G.scale (G.evens (V \ X)) (by simp [IsGroup, closure_evens few', mem_evens few'])
    (by grw [evens, card_filter_le, perms, G.card_swaps_pow_le le_rfl, G.scale.bound_mono]; norm_num) lands (G.moves · V')
    (G.identity _ V') (fun σ τ => G.times σ τ V' subset) divide (fun Δ : G.upTo (G.loss * j) => G.evens (V' \ (X ∪ Δ.1)))
    (G.exists_exceptions few subset new)

/-- A set that is too large by `i` points for the premises has at most `c i` exceptions. -/
@[efficient] def linearlyMany (V : Finset G.Ω) (i : ℕ) (few : #V ≤ G.room) (excess : #V ≤ G.degree + i) :
    G.transitive ⊢ G.mostlyFree V (G.loss * i) :=
  let B := search (fun B : G.upTo G.degree => B.1 ⊆ V ∧ #(V \ B.1) ≤ i) <| by
    obtain ⟨B, subset, card⟩ := exists_subset_card_eq (Nat.sub_le #V i)
    exact ⟨⟨B, G.mem_upTo.2 (by omega)⟩, subset, by rw [card_sdiff_of_subset subset]; omega⟩
  derive premises =>
    have free : G.freeBut B.1.1 ∅ := .all fun σ => G.premise σ.1 B.1.1 (G.mem_upTo.1 B.1.2).1 ⟮premises⟯
    (G.newPoints V i few B.2.1 B.2.2 ⟮free⟯).map fun Δ free => free.cast (by simp)

end AnyHardCode.Advice.Giant
