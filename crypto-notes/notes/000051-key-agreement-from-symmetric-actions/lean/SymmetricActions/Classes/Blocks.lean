import SymmetricActions.Classes.Loss

/-! # A class that cannot be halved consists of interchangeable blocks (Sections 14.1 and 14.2)

Suppose that a class resists halving by more than about the square root of the number of points. Then a set of points
singles out a point `u` of the class only if one of them does so alone. The points that do form the domain of `u`. Any
domain can be moved onto any other while points outside both are held still. The blocks of the paper are the intersections
of the domains with the class. -/

noncomputable section
namespace SymmetricActions.LocalSymmetries
open Equiv Finset

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] {k b d : ℕ} {L : LocalSymmetries Ω k} {B C F G R : Finset Ω} {σ : Perm Ω}
  {e p p' u v : Ω}

open Classical in
/-- The points that, together with `F`, single out `u`. -/
def tied (L : LocalSymmetries Ω k) (F : Finset Ω) (u : Ω) : Finset Ω := {p | ¬L.Generic (insert p F) u}

/-- The points that have to move when `u` is moved to a generic place (Definition 14.4). -/
abbrev domain (L : LocalSymmetries Ω k) (u : Ω) : Finset Ω := L.tied ∅ u

theorem mem_tied : p ∈ L.tied F u ↔ ¬L.Generic (insert p F) u := by simp [tied]

theorem notMem_tied : p ∉ L.tied F u ↔ L.Generic (insert p F) u := by simp [tied]

theorem Holds.mem_tied_iff (h : L.Holds G σ) (fix : ∀ a ∈ F, σ a = a) (sub : insert u (insert p F) ⊆ G) :
    σ p ∈ L.tied F (σ u) ↔ p ∈ L.tied F u := by
  rw [mem_tied, mem_tied, ← h.generic_iff sub, image_insert, image_of_fixes fix]

/-- Points of one type have equally many points tied to them. -/
theorem card_tied_le (h : v ∈ L.typeOver F u) (small : #F + 1 < k) : #(L.tied F u) ≤ #(L.tied F v) := by
  obtain ⟨σ, hσ, fix, rfl⟩ := mem_typeOver.1 h
  refine hσ.card_le_card ((card_insert_le _ _).trans_lt small) fun ψ eq p hp hψ => ?_
  rwa [← eq u (mem_insert_self _ _),
    hψ.mem_tied_iff (fun a ha => (eq a (mem_insert_of_mem ha)).trans (fix a ha)) (insert_comm _ _ _).subset]

/-- Disjoint sets of at least `m` points each. -/
theorem card_mul_le_of_disjoint {D : Ω → Finset Ω} {m : ℕ} (apart : ∀ u ∈ R, ∀ v ∈ R, u ≠ v → Disjoint (D u) (D v))
    (large : ∀ u ∈ R, m ≤ #(D u)) (sub : ∀ u ∈ R, D u ⊆ G) : #R * m ≤ #G :=
  calc #R * m ≤ ∑ u ∈ R, #(D u) := card_nsmul_le_sum _ _ _ large
    _ = #(R.biUnion D) := (card_biUnion apart).symm
    _ ≤ #G := card_le_card (biUnion_subset.2 sub)

/-- `C` resists halving by `b + d` points and a few more, where `b²` is at least twice the number of all points. The `b`
points are used up in counting, and `d` are left to be held still. -/
structure HasBlocks (L : LocalSymmetries Ω k) (C : Finset Ω) (b d : ℕ) : Prop extends L.Resists C (b + d + 4) where
  few : 2 * Fintype.card Ω ≤ b * b

namespace HasBlocks
variable (hC : L.HasBlocks C b d)
include hC

/-- **One more point** (Lemma 14.1). No point is tied to both members of a generic pair, since there are more pairs than
points. In fact one member stays generic even over the other. -/
theorem one_point (hu : u ∈ C) (hv : v ∈ C) (gu : L.Generic F u) (gv : L.Generic (insert u F) v) (small : #F ≤ d + 1)
    (p : Ω) : L.Generic (insert v (insert p F)) u ∨ L.Generic (insert u (insert p F)) v := by
  by_contra! both
  have ne : u ≠ v := fun eq => hC.notMem hv gv (by simp [eq])
  have free : L.Free F {v, u} := Free.insert (by simpa [Free] using gu) (gv.mono fun c => by simp)
    (by simpa using hC.mem_classOf hu hv)
  have lost : L.loss (insert p F) {v, u} = {v, u} := Subset.antisymm loss_subset <| insert_subset
    (mem_loss.2 ⟨by simp, fun h => both.2 (h.mono fun c => by simp; grind)⟩)
    (singleton_subset_iff.2 (mem_loss.2 ⟨by simp, fun h => both.1 (h.mono fun c => by simp; grind)⟩))
  have pairs := hC.choose_loss_le (insert_subset hv (singleton_subset_iff.2 hu)) free p b
    (by rw [card_pair ne.symm]; omega)
  rw [lost, card_pair ne.symm, add_comm] at pairs
  have := Nat.add_one_mul_choose_eq (b + 1) 1
  rw [Nat.choose_one_right] at this
  nlinarith [hC.few]

theorem disjoint_tied (hu : u ∈ C) (hv : v ∈ C) (gu : L.Generic F u) (gv : L.Generic (insert u F) v) (small : #F ≤ d + 1) :
    Disjoint (L.tied F u) (L.tied F v) :=
  disjoint_left.2 fun p h h' => (hC.one_point hu hv gu gv small p).elim
    (fun g => mem_tied.1 h (g.mono (subset_insert _ _))) fun g => mem_tied.1 h' (g.mono (subset_insert _ _))

/-- The count in Lemma 14.2. If `e` were tied to `u` through `p` and to `v` through `p'`, then moving `v` would give `b`
points tied to `u`. The same would hold for `b` choices of `u`, and there would be `b²` points. -/
theorem not_tied_twice (hu : u ∈ C) (hv : v ∈ C) (small : #B ≤ d) (gu : L.Generic (insert p B) u)
    (gv : L.Generic (insert u (insert p' (insert p B))) v) (tiedU : e ∈ L.tied (insert p B) u) :
    e ∉ L.tied (insert p' B) v := fun tiedV => by
  set G := insert u (insert p' (insert p B)) with hG
  have le := hC.le
  have points := Fintype.card_pos_iff.2 ⟨u⟩
  have few := hC.few
  have pos : 0 < b := Nat.pos_of_mul_pos_left (show 0 < b * b by omega)
  have sizeP := card_insert_le p B
  have sizeG : #G ≤ d + 3 := (card_insert_le _ _).trans (by have := card_insert_le p' (insert p B); omega)
  have subP : insert p B ⊆ G := fun c => by simp [hG]; grind
  have subP' : insert p' B ⊆ G := fun c => by simp [hG]; grind
  obtain ⟨Y, hY, card, free⟩ := hC.exists_free G b (by omega)
  have apart {q : Ω} (sub : insert q B ⊆ G) (y) (hy : y ∈ Y) (z) (hz : z ∈ Y) (ne : y ≠ z) :=
    have free := free.mono sub (Subset.refl _)
    hC.disjoint_tied (hY hy) (hY hz) (free.generic hy) (free.generic_insert hy hz ne)
      ((card_insert_le q B).trans (by omega))
  have many : #Y * 1 ≤ #(L.tied (insert p B) u) := by
    refine card_mul_le_of_disjoint (D := fun y => L.tied (insert p B) u ∩ L.tied (insert p' B) y)
      (fun y hy z hz ne => (apart subP' y hy z hz ne).mono inter_subset_right inter_subset_right) (fun y hy => ?_)
      fun _ _ => inter_subset_left
    obtain ⟨σ, hσ, fix, rfl⟩ := mem_typeOver.1 (gv.mem_typeOver (free.generic hy) (hC.mem_classOf hv (hY hy)))
    obtain ⟨τ, eq, hτ⟩ := L.extend hσ ((card_insert_le _ _).trans_lt (by omega))
    have fix (a : Ω) (ha : a ∈ G) : τ a = a := (eq a (mem_insert_of_mem ha)).trans (fix a ha)
    refine card_pos.2 ⟨τ e, mem_inter.2 ⟨?_, ?_⟩⟩
    · rwa [← fix u (mem_insert_self _ _), (hτ e).mem_tied_iff (fun a ha => fix a (subP ha)) fun c => by simp [hG]; grind]
    · rwa [← eq v (mem_insert_self _ _), (hτ e).mem_tied_iff (fun a ha => fix a (subP' ha)) fun c => by simp [hG]; grind]
  have all := card_mul_le_of_disjoint (apart subP) (fun y hy => many.trans (card_tied_le
    (gu.mem_typeOver ((free.generic hy).mono subP) (hC.mem_classOf hu (hY hy))) (by omega))) fun _ _ => subset_univ _
  rw [card, mul_one, card_univ] at all
  omega

/-- **Two more points** (Lemma 14.2). Two points cannot jointly single out a point unless one of them does. -/
theorem two_points (hu : u ∈ C) (small : #B ≤ d) (hp : L.Generic (insert p B) u) (he : L.Generic (insert e B) u) :
    L.Generic (insert e (insert p B)) u := by
  refine notMem_tied.1 fun tiedU => ?_
  have le := hC.le
  have size (x y z : Ω) : #(insert x (insert y (insert z B))) ≤ d + 3 := by grind [card_insert_le]
  obtain ⟨v, hv, gv⟩ := hC.exists_generic (insert u (insert e (insert p B))) ((size ..).trans_lt (by omega))
  have gvp : L.Generic (insert u (insert p B)) v := gv.mono fun c => by simp; grind
  have gve : L.Generic (insert u (insert e B)) v := gv.mono fun c => by simp; grind
  -- Exchange `u` and `v` while holding `e` still. This takes `p` to a point through which `e` is tied to `v`.
  obtain ⟨σ, hσ, fix, forth, -⟩ := exists_holds_pair he gve (gve.mono (subset_insert _ _))
    (he.swap gve (hC.mem_classOf hu hv)) (hC.mem_classOf hu hv) (hC.mem_classOf hv hu)
  obtain ⟨τ, eq, hτ⟩ := L.extend hσ ((size ..).trans_lt (by omega))
  have fix (a : Ω) (ha : a ∈ insert e B) : τ a = a := (eq a (mem_insert_of_mem (mem_insert_of_mem ha))).trans (fix a ha)
  have forth : τ u = v := (eq u (by simp)).trans forth
  have fixB : B.image τ = B := image_of_fixes fun a ha => fix a (mem_insert_of_mem ha)
  have hp' := ((hτ p).generic_iff fun c => by simp; grind).2 hp
  have tiedV := mt ((hτ p).generic_iff fun c => by simp; grind).1 (mem_tied.1 tiedU)
  simp only [image_insert, fixB, forth, fix e (mem_insert_self _ _)] at hp' tiedV
  rcases hC.one_point hu hv hp gvp ((card_insert_le _ _).trans (by omega)) (τ p) with g | g
  · exact hC.not_tied_twice hv hu small hp' (insert_comm p (τ p) B ▸ g) (mem_tied.2 tiedV) tiedU
  · exact hC.not_tied_twice hu hv small hp g tiedU (mem_tied.2 tiedV)

theorem pos : 0 < k := by have := hC.le; omega

/-- **A point is generic over any few points outside its domain** (Lemma 14.5(a)). -/
theorem generic_of_disjoint (hu : u ∈ C) (small : #F ≤ d) (outside : ∀ p ∈ F, p ∉ L.domain u) : L.Generic F u := by
  suffices ∀ p ∉ L.domain u, L.Generic (insert p F) u by
    rcases F.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    exacts [generic_empty hC.pos, (this p (outside p hp)).mono (subset_insert _ _)]
  induction F using Finset.induction_on with
  | empty => exact fun p => notMem_tied.1
  | insert q F _ ih =>
    have small := (card_le_card (subset_insert q F)).trans small
    have ih := ih small fun p hp => outside p (mem_insert_of_mem hp)
    exact fun p hp => hC.two_points hu small (ih q (outside q (mem_insert_self _ _))) (ih p hp)

theorem self_mem_domain (hu : u ∈ C) : u ∈ L.domain u := mem_tied.2 fun g => hC.notMem hu g (mem_insert_self _ _)

/-- All domains have the same size (Lemma 14.5(c)). -/
theorem card_domain_le (hu : u ∈ C) (hv : v ∈ C) : #(L.domain u) ≤ #(L.domain v) :=
  card_tied_le (typeOver_empty (L := L) ▸ hC.mem_classOf hu hv) (by have := hC.le; simp; omega)

theorem disjoint_domain (hu : u ∈ C) (hv : v ∈ C) (generic : u ∉ L.domain v) : Disjoint (L.domain u) (L.domain v) :=
  hC.disjoint_tied hu hv (generic_empty hC.pos) (notMem_tied.1 generic) (by simp)

/-- **Moving a domain** (Lemma 14.6). Any domain can be moved into any other, while points outside both stay fixed. -/
theorem exists_move (hu : u ∈ C) (hv : v ∈ C) (small : #F + #(L.domain u) ≤ d)
    (outside : ∀ p ∈ F, p ∉ L.domain u ∧ p ∉ L.domain v) :
    ∃ σ : Perm Ω, L.Holds (F ∪ L.domain u) σ ∧ (∀ p ∈ F, σ p = p) ∧ σ u = v ∧ ∀ p ∈ L.domain u, σ p ∈ L.domain v := by
  obtain ⟨σ, hσ, fix, rfl⟩ := mem_typeOver.1 <|
    (hC.generic_of_disjoint hu (by omega) fun p hp => (outside p hp).1).mem_typeOver
      (hC.generic_of_disjoint hv (by omega) fun p hp => (outside p hp).2) (hC.mem_classOf hu hv)
  have self := hC.self_mem_domain hu
  obtain ⟨τ, hτ, eq⟩ := hσ.extendTo (G := F ∪ L.domain u) (insert_subset (mem_union_right _ self) subset_union_left)
    ((card_union_le _ _).trans (by have := hC.le; omega))
  rw [← eq u (mem_insert_self _ _)]
  exact ⟨τ, hτ, fun p hp => (eq p (mem_insert_of_mem hp)).trans (fix p hp), rfl,
    fun p hp => (hτ.mem_tied_iff (by simp) fun c => by simp; grind).2 hp⟩

end HasBlocks
end SymmetricActions.LocalSymmetries
