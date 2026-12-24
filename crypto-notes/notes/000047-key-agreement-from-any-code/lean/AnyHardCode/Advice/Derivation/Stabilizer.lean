import AnyHardCode.Advice.Algorithms.SmallGroups
import AnyHardCode.Advice.Derivation.Loops
import AnyHardCode.Advice.Derivation.Pigeonhole

/-! # A short orbit means a large stabilizer

This is the argument for the paper's rule (New point). A small group `Γ` is given as a list. The line `B g` says that `g` fixes
some point, and `A g p` that `g` takes it to the place `p`. We keep a subgroup that is known to fix the point. As long as it has
more cosets than there are places, two cosets share a place, and their quotient enlarges the subgroup. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Finset

variable {V G P κ : Type} [Fintype V] [Group G] [Finite G] [Coded G] [DecidableEq G] [Fintype P] [Coded P] [Fintype κ] [Coded κ]

/-- Products of known elements are known, if they all lie in the list `Γ`. -/
@[efficient] def generate (B : G → Line F2) (Γ T : Finset G) (inside : ∀ g ∈ Subgroup.closure T, g ∈ Γ) (one : .blank F2 ⊢ B 1)
    (mul : ∀ g h : Γ, B g.1 ⋏ B h.1 ⊢ B (g.1 * h.1)) (g : G) (mem : g ∈ Subgroup.closure T) : (⋀ t : T, B t.1) ⊢ B g :=
  let after (k : ℕ) := ⋀ a : reached Γ T k, B a.1.1
  let start : (⋀ t : T, B t.1) ⊢ after 0 := each fun a =>
    if generator : a.1.1 ∈ T then derive known => known.at ⟨_, generator⟩
    else derive _ => (one ⟮.nothing⟯).cast (congrArg B ((mem_reached_zero.1 a.2).resolve_right generator).symm)
  let next (k : ℕ) : after k ⊢ after (k + 1) := each fun a =>
    if old : a.1 ∈ reached Γ T k then derive known => known.at ⟨_, old⟩ else
    let factors := search (fun p : reached Γ T k × reached Γ T k => (p.1 * p.2 : G) = a) <|
      let ⟨b, hb, c, hc, product⟩ := (mem_reached_succ.1 a.2).resolve_left old
      ⟨(⟨b, hb⟩, ⟨c, hc⟩), product⟩
    derive known => (mul _ _ ⟮known.at factors.1.1, known.at factors.1.2⟯).cast (congrArg B factors.2)
  start ≫ .iterate after (Fintype.card Γ) (fun k => next k) ≫ conjunct (fun a : reached Γ T _ => B a.1.1)
    ⟨⟨g, inside g mem⟩, Subtype.val_injective.mem_finset_image.1 ((mem_closureIn inside).2 mem)⟩

/-- If a subgroup `K` has more cosets than there are places, then some element outside it fixes the point. -/
@[efficient] def collide (Γ K : Finset G) (group : IsGroup Γ) (subgroup : IsGroup K) (many : Fintype.card P * #K < #Γ)
    (A : G → P → Line F2) (B : G → Line F2) (divide : ∀ (g h : Γ) (p : P), A g.1 p ⋏ A h.1 p ⊢ B (g.1⁻¹ * h.1)) :
    (⋀ g : Γ, ⋁ p, A g.1 p) ⊢ ⋁ g : ↥(Γ \ K), B g.1 :=
  let pigeon (C : Γ.image fun g => K.image (g * ·)) :=
    search (fun g : Γ => K.image (g.1 * ·) = C.1) (let ⟨g, mem, coset⟩ := mem_image.1 C.2; ⟨⟨g, mem⟩, coset⟩)
  have outside {C C'} (distinct : C ≠ C') : (pigeon C : G)⁻¹ * pigeon C' ∈ Γ \ K :=
    mem_sdiff.2 ⟨group.inv_mul_mem (coe_mem _) (coe_mem _), fun mem =>
      distinct (Subtype.ext ((pigeon C).2.symm.trans ((subgroup.coset_eq mem).trans (pigeon C').2)))⟩
  each (fun C => conjunct (fun g : Γ => ⋁ p, A g.1 p) (pigeon C)) ≫
  pigeonhole (fun C p => A (pigeon C) p) _ (Fintype.card_coe _ ▸ Nat.lt_of_mul_lt_mul_right (many.trans_le (subgroup.card_le Γ)))
    fun _ _ distinct p => divide _ _ p ≫ disjunct (fun g : ↥(Γ \ K) => B g.1) ⟨_, outside distinct⟩

/-- If each element of the group `Γ` takes a point to one of the places `P`, then a subgroup of index at most `|P|` fixes it. We
keep only some `part` of that subgroup. The bound on `Γ` matters only for the running time. -/
def stabilize (s : Scale V) (Γ : Finset G) (group : IsGroup Γ) (_small : #Γ ≤ s.bound 15) (A : G → P → Line F2)
    (B : G → Line F2) (one : .blank F2 ⊢ B 1) (mul : ∀ g h : Γ, B g.1 ⋏ B h.1 ⊢ B (g.1 * h.1))
    (divide : ∀ (g h : Γ) (p : P), A g.1 p ⋏ A h.1 p ⊢ B (g.1⁻¹ * h.1)) (part : κ → Finset G)
    (contains : ∀ K : Subgroup G, (∀ g ∈ K, g ∈ Γ) → #Γ ≤ Fintype.card P * Nat.card K → ∃ k, ∀ g ∈ part k, g ∈ K) :
    (⋀ g : Γ, ⋁ p, A g.1 p) ⊢ ⋁ k, ⋀ g : part k, B g.1 :=
  let places := ⋀ g : Γ, ⋁ p, A g.1 p
  let fixes (K : Finset G) := ⋀ g : K, B g.1
  let single (g : G) : B g ⊢ fixes {g} := each fun h => .ofEq (congrArg B (mem_singleton.1 h.2).symm)
  let close (T : Finset G) (subset : T ⊆ Γ) : fixes T ⊢ fixes (closureIn Γ T) := each fun g =>
    generate B Γ T (group.closure_subset subset) one mul g.1 ((mem_closureIn (group.closure_subset subset)).1 g.2)
  let start : places ⊢ places ⋏ ⋁ K : subgroupsOf Γ, fixes K.1 := derive places =>
    places & .intro ⟨_, group.trivial_mem⟩ (single 1 ⟮one ⟮.nothing⟯⟯)
  start ≫ descend places _ (fun K : subgroupsOf Γ => fixes K.1) (fun K => #(Γ \ K.1)) fun K =>
    have inside := (mem_subgroupsOf.1 K.2).1
    have subgroup := (mem_subgroupsOf.1 K.2).2
    if large : #Γ ≤ Fintype.card P * #K.1 then
      let k := search (fun k => part k ⊆ K.1) <| by
        simpa only [subgroup.mem_closure] using! contains _ (group.closure_subset inside) (subgroup.card_closure ▸ large)
      derive _ & known => .inr (.intro k.1 (.all fun g => known.at ⟨g.1, k.2 g.2⟩))
    else derive places & known => (collide Γ K.1 group subgroup (not_le.1 large) A B divide ⟮places⟯).cases fun g new =>
      have subset : K.1 ∪ {g.1} ⊆ Γ := union_subset inside (singleton_subset_iff.2 (sdiff_subset g.2))
      .inl <| .intro ⟨⟨_, group.closureIn_mem subset⟩, group.card_sdiff_closureIn_lt subset g.2⟩ <|
        close _ subset ⟮concat B K.1 {g.1} ⟮known, single g.1 ⟮new⟯⟯⟯

efficient stabilize by
  have := ptime_subgroupsOf groupG hs hΓ group _small
  by_parts

end AnyHardCode.Advice
