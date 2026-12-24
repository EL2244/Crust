import Choiceless.Game
import Choiceless.Transfer.Image
/-!
# Mapping objects from one input to the other

Section 7. Objects with few obstacles do not help to tell two members of a grid family apart. The image of an object is
found by moving the twist away from it, recursively for its elements (`Transfer/Image.lean`). Taking images preserves
membership and equality in both directions and yields bijections, and this wins the pebble game.

Throughout, `δ = c' - c` is the twist. A chain is *admissible* for some objects if the translation by it moves the twist
onto their common planes (`Transfer/Admissible.lean`).
-/
namespace Choiceless
open Finset HF
noncomputable section

variable {p m k : ℕ} {A : Type} [GridAtoms p m A] {D : Set (HF A)} {δ : C₀ p m} {ψ : C₁ p m} {w x y : HF A}

/-- The hypotheses of Proposition 7.3. Any `k` objects of `D` have at most `m / 2` obstacles between them. -/
structure FewObstacles (k : ℕ) (D : Set (HF A)) : Prop extends IsDomain D where
  three_le : 3 ≤ k
  invariant : ∀ ζ : C₁ p m, ∂₁ ζ = 0 → ∀ x ∈ D, T ζ • x ∈ D
  few : ∀ x ∈ D, 2 * k * (M x).card ≤ m

namespace FewObstacles
variable (hD : FewObstacles k D)
include hD

theorem tuple {ι : Type} (s : Finset ι) (x : ι → HF A) (short : s.card ≤ k) (mem : ∀ i ∈ s, x i ∈ D) :
    2 * (s.biUnion fun i => M (x i)).card ≤ m := by
  refine Nat.le_of_mul_le_mul_left (c := k) ?_ (by have := hD.three_le; omega)
  rw [← mul_assoc, mul_comm k 2]
  calc _ ≤ 2 * k * ∑ i ∈ s, (M (x i)).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ ≤ ∑ _i ∈ s, m := by rw [mul_sum]; exact sum_le_sum fun i hi => hD.few _ (mem i hi)
    _ ≤ k * m := by rw [sum_const]; exact Nat.mul_le_mul_right m short

theorem triple (hw : w ∈ D) (hx : x ∈ D) (hy : y ∈ D) : 2 * (M w ∪ (M x ∪ M y)).card ≤ m := by
  have third {x} (hx : x ∈ D) : 6 * (M x).card ≤ m :=
    (Nat.mul_le_mul_right _ (by have := hD.three_le; omega)).trans (hD.few x hx)
  have := card_union_le (M w) (M x ∪ M y)
  have := card_union_le (M x) (M y)
  have := third hw; have := third hx; have := third hy
  omega

theorem pair (hx : x ∈ D) (hy : y ∈ D) : 2 * (M x ∪ M y).card ≤ m := by simpa using hD.triple hx hy hy
theorem single (hx : x ∈ D) : 2 * (M x).card ≤ m := by simpa using hD.pair hx hx

end FewObstacles

variable [Fact (1 < p)]

/-! ## Membership and equality -/

/-- The two objects have the same image along some chain that is admissible for both. They will turn out to be equal. -/
def SameImage (δ : C₀ p m) (x y : HF A) : Prop := ∃ ψ, Admissible δ (M x ∪ M y) ψ ∧ imageOf δ x ψ = imageOf δ y ψ

theorem SameImage.symm (h : SameImage δ x y) : SameImage δ y x :=
  h.imp fun _ h => ⟨by rw [union_comm]; exact h.1, h.2.symm⟩

/-- The set `D'` of all images. -/
def images (δ : C₀ p m) (D : Set (HF A)) : Set (HF A) := {y | ∃ x ∈ D, ∃ ψ, Admissible δ (M x) ψ ∧ imageOf δ x ψ = y}

section
variable (hD : FewObstacles k D)
include hD

/-- **A change of route only shuffles the images of the elements.** Two routes differ by a cycle in the planes of `x`,
which may move an element of `x` but fixes `x`. -/
theorem route_does_not_matter (hx : x ∈ D) (hy : y ∈ D) (h : Admissible δ (M y ∪ M x) ψ)
    (mem : imageOf δ y ψ ∈ (imageOf δ x ψ).elems) : ∃ w ∈ x.elems, SameImage δ y w := by
  obtain ⟨w, element, π, hπ, routeπ, same⟩ := mem_imageOf.1 mem
  have hw := hD.transitive x hx w element
  -- Compare the route `π` with a route `ρ` that also keeps away from `y`.
  obtain ⟨ρ, hρ, routeρ⟩ := h.dodge (hD.triple hw hy hx)
  obtain ⟨ρ', hρ', cycle, change⟩ :=
    imageOf_change (x := w) routeπ (routeρ.mono (by grind)) (hD.pair hw hx) subset_union_left
  have fixed : T (ψ + π + ρ' - (ψ + ρ)) • x = x := by
    refine cycle_fixes (hD.single hx) ?_ cycle
    rw [add_assoc, add_sub_add_left_eq_sub]
    exact sub_mem (add_mem hπ (chainsIn_mono (K_anti subset_union_right) hρ'))
      (chainsIn_mono (K_anti subset_union_right) hρ)
  refine ⟨T (ψ + π + ρ' - (ψ + ρ)) • w, ?_, ψ + ρ, routeρ.mono (by rw [M_translate]; grind), ?_⟩
  · rw [← fixed]; exact mem_elems_smul.2 ⟨w, element, rfl⟩
  · rw [← change, same, imageOf_move subset_union_left hρ]

/-- If two sets have the same image, so do their elements, in some order. -/
theorem SameImage.elems (h : SameImage δ x y) (hx : x ∈ D) (hy : y ∈ D) (element : w ∈ x.elems) :
    ∃ w' ∈ y.elems, SameImage δ w w' := by
  obtain ⟨ψ, h, same⟩ := h
  have hw := hD.transitive x hx w element
  obtain ⟨ρ, hρ, route⟩ := h.dodge (hD.triple hw hx hy)
  refine route_does_not_matter hD hy hw (ψ := ψ + ρ) (route.mono (by grind)) ?_
  rw [imageOf_move (x := y) subset_union_right hρ, ← same, ← imageOf_move (x := x) subset_union_left hρ]
  exact imageOf_mem (route.mono (by grind)) element

/-- **Lemma 7.8(b).** Objects with the same image are equal. -/
theorem SameImage.eq (h : SameImage δ x y) (hx : x ∈ D) (hy : y ∈ D) : x = y := by
  have kind {x y : HF A} (h : SameImage δ x y) : x.IsAtom ↔ y.IsAtom := by
    obtain ⟨ψ, -, same⟩ := h
    simpa using congrArg IsAtom same
  induction x generalizing y with
  | atom a =>
    obtain ⟨b, rfl⟩ := (kind h).1 (isAtom_atom a)
    obtain ⟨ψ, -, same⟩ := h
    simpa using same
  | set s ih =>
    have equal {w w'} (mem : w ∈ (set s).elems) (mem' : w' ∈ y.elems) (h : SameImage δ w w') : w = w' :=
      ih w (by simpa using mem) h (hD.transitive _ hx w mem) (hD.transitive _ hy w' mem')
    refine set_ext (not_isAtom_set s) (mt (kind h).2 (not_isAtom_set s)) fun w => ⟨fun mem => ?_, fun mem => ?_⟩
    · obtain ⟨w', mem', same⟩ := h.elems hD hx hy mem
      rwa [equal mem mem' same]
    · obtain ⟨w', mem', same⟩ := h.symm.elems hD hy hx mem
      rwa [← equal mem' mem same.symm]

/-- **Lemma 7.8(a).** Taking images preserves membership in both directions. -/
theorem mem_iff_imageOf_mem (hx : x ∈ D) (hy : y ∈ D) (h : Admissible δ (M y ∪ M x) ψ) :
    y ∈ x.elems ↔ imageOf δ y ψ ∈ (imageOf δ x ψ).elems := by
  refine ⟨imageOf_mem h, fun mem => ?_⟩
  obtain ⟨w, element, same⟩ := route_does_not_matter hD hx hy h mem
  rwa [same.eq hD hy (hD.transitive x hx w element)]

/-! ## Bijections -/

/-- **Lemma 7.9.** If the chain for each object is chosen from its obstacles alone, the images form a bijection. -/
theorem imageOf_bijOn (χ : Finset (Face m) → C₁ p m) (h : ∀ x ∈ D, Admissible δ (M x) (χ (M x))) :
    Set.BijOn (fun x => imageOf δ x (χ (M x))) D (images δ D) := by
  refine ⟨fun x hx => ⟨x, hx, _, h x hx, rfl⟩, fun x hx y hy (same : imageOf .. = imageOf ..) => ?_, ?_⟩
  · -- One object is a translate of the other. So they have the same obstacles, and were given the same chain.
    obtain ⟨ρ, hρ, route⟩ := (h x hx).dodge (hD.pair hy hx)
    obtain ⟨π, -, cycle, change⟩ := imageOf_change (x := y) (h y hy) route.left (hD.single hy) Subset.rfl
    have translate := SameImage.eq hD ⟨_, by rwa [M_translate],
      by rw [← change, ← same, imageOf_move Subset.rfl hρ]⟩ (hD.invariant _ cycle y hy) hx
    have obstacles : M y = M x := by simpa only [M_translate] using congrArg M translate
    rw [obstacles] at same
    exact SameImage.eq hD ⟨_, by simpa [obstacles] using h x hx, same⟩ hx hy
  · rintro _ ⟨x, hx, φ, hφ, rfl⟩
    obtain ⟨π, -, cycle, change⟩ := imageOf_change (x := x) hφ (h x hx) (hD.single hx) Subset.rfl
    exact ⟨_, hD.invariant _ cycle x hx, by simp only [M_translate, change]⟩

/-- The images again form a finite transitive set that contains the atoms, 0 and 1. -/
theorem isDomain_images (δ : C₀ p m) : IsDomain (images δ D) where
  finite := ((hD.finite.prod Set.finite_univ).image fun q => imageOf δ q.1 q.2).subset
    fun _ ⟨x, hx, ψ, _, e⟩ => ⟨(x, ψ), ⟨hx, trivial⟩, e⟩
  transitive := by
    rintro _ ⟨x, hx, ψ, -, rfl⟩ y mem
    obtain ⟨w, element, π, -, route, rfl⟩ := mem_imageOf.1 mem
    exact ⟨w, hD.transitive x hx w element, _, route.left, rfl⟩
  atom a := by
    obtain ⟨ψ, h⟩ := exists_admissible δ (hD.single (hD.atom a))
    refine ⟨_, hD.atom (T (-ψ) • a), ψ, by rwa [← smul_atom, M_translate], ?_⟩
    rw [imageOf_atom, AddChar.map_neg_eq_inv, smul_inv_smul]
  one := by
    obtain ⟨ψ, h⟩ := exists_admissible δ (hD.pair hD.zero hD.one)
    have zero (φ : C₁ p m) : imageOf δ (0 : HF A) φ = 0 := set_ext (by simp) (by simp) (by simp [mem_imageOf])
    refine ⟨1, hD.one, ψ, h.right, set_ext (by simp) (by simp) fun y => ⟨fun mem => ?_, fun mem => ?_⟩⟩
    · obtain ⟨w, element, π, -, -, rfl⟩ := mem_imageOf.1 mem
      simp_all
    · obtain rfl : y = 0 := by simpa using mem
      simpa only [zero] using imageOf_mem h mem

end

/-! ## The strategy -/

/-- The second player keeps the twist away from the obstacles of the pebbled objects, and answers each by its image. -/
def Strategy (δ : C₀ p m) (D : Set (HF A)) (h : Finset (HF A × HF A)) : Prop :=
  ∃ ψ, Admissible δ (h.biUnion fun q => M q.1) ψ ∧ ∀ q ∈ h, q.1 ∈ D ∧ imageOf δ q.1 ψ = q.2

variable (hD : FewObstacles k D) {h : Finset (HF A × HF A)}
include hD

/-- **One round of the game.** The twist dodges the newcomer along the planes of the pebbled objects. -/
theorem Strategy.extend (position : Strategy δ D h) (spare : h.card < k) :
    ∃ β, Set.BijOn β D (images δ D) ∧ ∀ x ∈ D, Strategy δ D (insert (x, β x) h) := by
  obtain ⟨ψ, admissible, answers⟩ := position
  have few (x : HF A) (hx : x ∈ D) : 2 * (M x ∪ h.biUnion fun q => M q.1).card ≤ m := by
    have := hD.tuple (insert (x, x) h) Prod.fst ((card_insert_le _ _).trans spare)
      (by rw [forall_mem_insert]; exact ⟨hx, fun q hq => (answers q hq).1⟩)
    rwa [biUnion_insert] at this
  choose! π inside route using fun B' => admissible.dodge (B' := B')
  refine ⟨_, imageOf_bijOn hD (fun B' => ψ + π B') fun x hx => (route _ (few x hx)).left, fun x hx => ?_⟩
  refine ⟨ψ + π (M x), ?_⟩
  rw [biUnion_insert, forall_mem_insert]
  refine ⟨route _ (few x hx), ⟨hx, rfl⟩, fun q hq => ?_⟩
  -- The earlier answers do not change.
  rw [imageOf_move (subset_biUnion_of_mem (fun q : HF A × HF A => M q.1) hq) (inside _ (few x hx))]
  exact answers q hq

variable {τ : Vocabulary} [τ.IsRelational] [Fintype A] (F : GridFamily p m τ A)

/-- **Every position is a partial isomorphism.** -/
theorem Strategy.isPartialIso {c c' : C₀ p m} (position : Strategy (c' - c) D h) :
    IsPartialIso (F.member c) (F.member c') D (images (c' - c) D) h := by
  obtain ⟨ψ, admissible, answers⟩ := position
  have pebbled {x x' : HF A} (hx : (x, x') ∈ h) :
      x ∈ D ∧ M x ⊆ h.biUnion (fun q => M q.1) ∧ imageOf (c' - c) x ψ = x' :=
    ⟨(answers _ hx).1, subset_biUnion_of_mem (fun q : HF A × HF A => M q.1) hx, (answers _ hx).2⟩
  refine ⟨fun hx => ?domain, fun hx hy => ?eq, fun hx hy => ?mem, fun hx => ?atom, fun R a a' ha => ?rel⟩
  case domain =>
    obtain ⟨hx, sub, e⟩ := pebbled hx
    exact ⟨hx, _, hx, ψ, admissible.mono sub, e⟩
  case eq =>
    obtain ⟨xD, sub, rfl⟩ := pebbled hx
    obtain ⟨yD, sub', rfl⟩ := pebbled hy
    exact ⟨fun e => by rw [e], fun e => SameImage.eq hD ⟨ψ, admissible.mono (union_subset sub sub'), e⟩ xD yD⟩
  case mem =>
    obtain ⟨xD, sub, rfl⟩ := pebbled hx
    obtain ⟨yD, sub', rfl⟩ := pebbled hy
    exact mem_iff_imageOf_mem hD yD xD (admissible.mono (union_subset sub sub'))
  case atom => rw [← (pebbled hx).2.2, isAtom_imageOf]
  case rel =>
    -- The translation is an isomorphism except at the vertex `v` with the twist, and no pebbled atom is there.
    obtain rfl : (fun i => T ψ • a i) = a' := funext fun i => by simpa using (pebbled (ha i)).2.2
    obtain ⟨v, inside, moved⟩ := admissible
    refine (F.equivariance (T ψ) c R a).symm.trans (F.locality _ _ v (fun u hu => ?_) R _ fun i => K_avoids_cell ?_)
    · simp [T, show ∂₁ ψ = _ from moved, hu]
    · rw [← smul_atom, M_translate]
      exact inside.mono (K_anti (pebbled (ha i)).2.1)

/-- **Proposition 7.3.** On objects with few obstacles, the second player wins the bijective `k`-pebble game between
any two members of a grid family. -/
def secondPlayerWins (c c' : C₀ p m) : BackAndForth (F.member c) (F.member c') D (images (c' - c) D) k where
  Position := Strategy (c' - c) D
  empty := (exists_admissible (c' - c) (B := ∅) (by simp)).imp fun ψ h => by simpa using h
  partialIso position := position.isPartialIso hD F
  restrict := fun ⟨ψ, admissible, answers⟩ sub =>
    ⟨ψ, admissible.mono (biUnion_subset_biUnion_of_subset_left _ sub), fun q hq => answers q (sub hq)⟩
  extend position := position.extend hD

end
end Choiceless
