import SymmetricActions.Classes.Marks
import SymmetricActions.Clusters

/-! # Small domains can be exchanged point by point

Lemma 14.6 moves a domain onto another in some order, which may depend on the points that are held still. For domains of
constant size, one order serves whatever is held still. This spares the derivation from tracking what happens inside a
cluster. -/

noncomputable section
namespace SymmetricActions.LocalSymmetries
open Equiv Finset

variable {n ζ k b d m : ℕ} {L : LocalSymmetries (Fin n) k} {C F : Finset (Fin n)} {g h : Perm (Fin n)}
  {a c s s' : Cluster n ζ} {u v : Fin n}

/-- `g` looks like a symmetry on any `m` points. -/
def Everywhere (L : LocalSymmetries (Fin n) k) (m : ℕ) (g : Perm (Fin n)) : Prop :=
  ∀ F : Finset (Fin n), #F ≤ m → L.Holds F g

theorem Everywhere.mul (hh : L.Everywhere m h) (hg : L.Everywhere m g) : L.Everywhere m (h * g) :=
  fun F small => L.mul (hg F small) (hh _ (card_image_le.trans small))

theorem Everywhere.inv (hg : L.Everywhere m g) : L.Everywhere m g⁻¹ := fun F small => by
  exact (L.inv (hg (F.image ⇑g⁻¹) (card_image_le.trans small))).mono (image_inv_image g⁻¹ F).ge

/-! ## Sliding clusters into empty places -/

theorem exchange_exchange (apart : Apart a c) (p : Fin n) : exchange a c (exchange a c p) = p := by
  by_cases! inside : ∃ i, a i = p ∨ c i = p
  · obtain ⟨i, rfl | rfl⟩ := inside <;> simp only [exchange_apply_left apart, exchange_apply_right apart]
  · simp only [exchange_apply_of_ne (fun i => (inside i).1) fun i => (inside i).2]

theorem mem_image_exchange (apart : Apart a c) {p : Fin n} : p ∈ F.image (exchange a c) ↔ exchange a c p ∈ F := by
  conv_lhs => rw [← exchange_exchange apart p, (exchange a c).injective.mem_finset_image]

/-- The cluster `a` can be moved onto `c`, in this order, while points elsewhere are held still. -/
structure Slides (L : LocalSymmetries (Fin n) k) (m : ℕ) (a c : Cluster n ζ) : Prop where
  apart : Apart a c
  forth : ∀ F : Finset (Fin n), #F ≤ m → (∀ i, c i ∉ F) → L.Holds F (exchange a c)

theorem Slides.back (h : L.Slides m a c) (small : #F ≤ m) (empty : ∀ i, a i ∉ F) : L.Holds F (exchange a c) :=
  L.restrict (L.inv (h.forth (F.image (exchange a c)) (card_image_le.trans small) fun i => by
      simpa only [mem_image_exchange h.apart, exchange_apply_right h.apart] using empty i))
    (fun p hp => by simpa only [mem_image_exchange h.apart, exchange_exchange h.apart] using hp)
    fun p _ => Perm.eq_inv_iff_eq.2 (exchange_exchange h.apart p)

/-- Slide `a` to the empty place `s`, and then `c` through `a` to the empty place `s'`. -/
theorem Slides.park (hc : L.Slides m a c) (hs : L.Slides m a s) (hs' : L.Slides m a s') (cs' : Apart c s')
    (ss' : Apart s s') (small : #F ≤ m) (empty : ∀ i, s i ∉ F) (empty' : ∀ i, s' i ∉ F) :
    L.Holds F (exchange a s' * exchange a c * exchange a s) := by
  have small' := (card_image_le (f := exchange a s)).trans small
  refine L.mul (hs.forth F small empty)
    (L.mul (hc.back small' fun i => ?_) (hs'.forth _ (card_image_le.trans small') fun i => ?_))
  · simpa only [mem_image_exchange hs.apart, exchange_apply_left hs.apart] using empty i
  · simpa only [mem_image_exchange hs.apart, mem_image_exchange hc.apart, exchange_apply_apart hs'.apart cs',
      exchange_apply_apart hs'.apart ss'] using empty' i

/-- With two empty places, `a` and `c` can be exchanged: park them, and bring them back in the other order. -/
theorem Slides.holds (hc : L.Slides m a c) (hs : L.Slides m a s) (hs' : L.Slides m a s') (cs : Apart c s) (cs' : Apart c s')
    (ss' : Apart s s') (small : #F ≤ m) (empty : ∀ i, s i ∉ F) (empty' : ∀ i, s' i ∉ F) : L.Holds F (exchange a c) := by
  have out := hc.park hs hs' cs' ss' small empty empty'
  have out' := hc.park hs' hs cs ss'.symm (F := F.image (exchange a c)) (card_image_le.trans small)
    (fun i => by simpa only [mem_image_exchange hc.apart, exchange_apply_apart hs'.apart cs'] using empty' i)
    fun i => by simpa only [mem_image_exchange hc.apart, exchange_apply_apart hs.apart cs] using empty i
  have same (p : Fin n) (hp : p ∈ F) : (exchange a s' * exchange a c * exchange a s) p =
      (exchange a s * exchange a c * exchange a s') (exchange a c p) := by
    by_cases! inside : ∃ i, a i = p ∨ c i = p
    · obtain ⟨i, rfl | rfl⟩ := inside <;>
        simp only [Perm.mul_apply, exchange_apply_left, exchange_apply_right, exchange_apply_apart, hc.apart,
          hc.apart.symm, hs.apart, hs'.apart, cs, cs.symm, cs', cs'.symm, ss', ss'.symm]
    · have fixed (x : Cluster n ζ) := exchange_apply_of_ne (b := x) fun i => (inside i).1
      simp only [Perm.mul_apply, fixed c fun i => (inside i).2, fixed s fun i e => empty i (e ▸ hp),
        fixed s' fun i e => empty' i (e ▸ hp)]
  refine (out.trans (L.inv out') fun p hp => same p hp ▸ mem_image_of_mem _ (mem_image_of_mem _ hp)).congr fun p hp => ?_
  rw [Perm.mul_apply, Perm.eq_inv_iff_eq, same p hp]

/-! ## Labeling the domains -/

theorem _root_.SymmetricActions.Apart.of_disjoint {D D' : Finset (Fin n)} (inj : Function.Injective a)
    (inj' : Function.Injective c) (lists : univ.image a = D) (lists' : univ.image c = D')
    (apart : Disjoint D D') : Apart a c :=
  ⟨inj, inj', fun i j e =>
    disjoint_left.1 apart (lists ▸ mem_image_of_mem a (mem_univ i)) (e ▸ lists' ▸ mem_image_of_mem c (mem_univ j))⟩

namespace HasBlocks
variable (hC : L.HasBlocks C b d) (hu : u ∈ C) (hv : v ∈ C) (room : ζ ^ ζ * m + ζ ≤ d)
include hC hu hv room

section
variable (inj : Function.Injective a) (lists : univ.image a = L.domain u) (apart : Disjoint (L.domain u) (L.domain v))
include inj lists apart

/-- There are at most `ζ ^ ζ` orders. If each were obstructed by some `m` points, then all these points together would
obstruct every order, contrary to Lemma 14.6. -/
theorem exists_slides : ∃ c : Cluster n ζ, univ.image c = L.domain v ∧ (∀ i, a i = u → c i = v) ∧ L.Slides m a c := by
  have size : #(L.domain u) = ζ := by rw [← lists, card_image_of_injective _ inj, card_fin]
  have size' : #(L.domain v) ≤ ζ := size ▸ hC.card_domain_le hv hu
  have worst (c : Cluster n ζ) : ∃ F : Finset (Fin n), #F ≤ m ∧ Disjoint F (L.domain v) ∧
      (L.Holds F (exchange a c) → ∀ G : Finset (Fin n), #G ≤ m → Disjoint G (L.domain v) → L.Holds G (exchange a c)) := by
    by_cases! all : ∀ G : Finset (Fin n), #G ≤ m → Disjoint G (L.domain v) → L.Holds G (exchange a c)
    · exact ⟨∅, by simp, by simp, fun _ => all⟩
    · exact all.imp fun F h => ⟨h.1, h.2.1, fun holds => absurd holds h.2.2⟩
  choose F small outside suffice using worst
  let orders := Fintype.piFinset fun _ : Fin ζ => L.domain v
  have few : #(orders.biUnion F \ L.domain u) ≤ ζ ^ ζ * m :=
    calc _ ≤ #orders * m := (card_le_card sdiff_subset).trans (card_biUnion_le_card_mul _ _ _ fun c _ => small c)
      _ ≤ _ := by simpa [orders] using Nat.mul_le_mul_right m (Nat.pow_le_pow_left size' ζ)
  obtain ⟨σ, hσ, fix, rfl, maps⟩ := hC.exists_move hu hv (F := orders.biUnion F \ L.domain u) (by omega) fun p hp =>
    let ⟨c, _, h⟩ := mem_biUnion.1 (mem_sdiff.1 hp).1
    ⟨(mem_sdiff.1 hp).2, disjoint_left.1 (outside c) h⟩
  have mem (i : Fin ζ) : a i ∈ L.domain u := lists ▸ mem_image_of_mem a (mem_univ i)
  have onto : univ.image (σ ∘ a) = L.domain (σ u) := eq_of_subset_of_card_le (image_subset_iff.2 fun i _ => maps _ (mem i))
    (by rwa [card_image_of_injective _ (σ.injective.comp inj), card_fin])
  have far : Apart a (σ ∘ a) := ⟨inj, σ.injective.comp inj, fun i j e => disjoint_left.1 apart (mem i) (e ▸ maps _ (mem j))⟩
  refine ⟨σ ∘ a, onto, fun i e => congrArg σ e, far, fun G le empty => suffice _ ?_ G le ?_⟩
  · have sub : F (σ ∘ a) ⊆ orders.biUnion F := subset_biUnion_of_mem F (Fintype.mem_piFinset.2 fun i => maps _ (mem i))
    refine L.restrict hσ (fun p hp => by simp only [mem_union, mem_sdiff]; grind) fun p hp => ?_
    by_cases inside : p ∈ L.domain u
    · obtain ⟨i, -, rfl⟩ := mem_image.1 (lists ▸ inside)
      exact exchange_apply_left far i
    · rw [fix p (mem_sdiff.2 ⟨sub hp, inside⟩)]
      exact exchange_apply_of_ne (fun i e => inside (e ▸ mem i))
        fun i e => disjoint_left.1 (outside _) hp (e ▸ maps _ (mem i))
  · exact onto ▸ disjoint_right.2 (forall_mem_image.2 fun i _ => empty i)

/-- Generic points supply the empty places. -/
theorem exists_everywhere : ∃ c : Cluster n ζ, Function.Injective c ∧ univ.image c = L.domain v ∧
    (∀ i, a i = u → c i = v) ∧ L.Everywhere m (exchange a c) := by
  obtain ⟨c, onto, base, slides⟩ := hC.exists_slides hu hv room inj lists apart
  refine ⟨c, slides.apart.right, onto, base, fun F small => ?_⟩
  have le : m ≤ ζ ^ ζ * m := Nat.le_mul_of_pos_left m Nat.pow_self_pos
  obtain ⟨w, hw, generic⟩ := hC.exists_generic (insert v (insert u F)) (by grind [card_insert_le])
  obtain ⟨w', hw', generic'⟩ := hC.exists_generic (insert w (insert v (insert u F))) (by grind [card_insert_le])
  have outside {G : Finset (Fin n)} {x p : Fin n} (h : L.Generic G x) (hp : p ∈ G) : p ∉ L.domain x :=
    notMem_tied.2 (h.mono (by simpa using hp))
  have mem {x : Cluster n ζ} {D : Finset (Fin n)} (h : univ.image x = D) (i : Fin ζ) : x i ∈ D :=
    h ▸ mem_image_of_mem x (mem_univ i)
  obtain ⟨s, ontoS, -, hs⟩ := hC.exists_slides hu hw room inj lists (hC.disjoint_domain hu hw (outside generic (by simp)))
  obtain ⟨s', ontoS', -, hs'⟩ := hC.exists_slides hu hw' room inj lists
    (hC.disjoint_domain hu hw' (outside generic' (by simp)))
  exact slides.holds hs hs'
    (.of_disjoint slides.apart.right hs.apart.right onto ontoS (hC.disjoint_domain hv hw (outside generic (by simp))))
    (.of_disjoint slides.apart.right hs'.apart.right onto ontoS' (hC.disjoint_domain hv hw' (outside generic' (by simp))))
    (.of_disjoint hs.apart.right hs'.apart.right ontoS ontoS' (hC.disjoint_domain hw hw' (outside generic' (by simp))))
    small (fun i h => outside generic (by simp [h]) (mem ontoS i)) fun i h => outside generic' (by simp [h]) (mem ontoS' i)

end

/-- **A class with small domains consists of many clusters that look interchangeable.** A given generic pair can be made
to lie at the same place in two of the clusters. -/
theorem exists_clusters (size : #(L.domain u) = ζ) (generic : L.Generic {u} v) :
    ∃ (T : Finset (Fin n)) (cluster : Fin n → Cluster n ζ), u ∈ T ∧ v ∈ T ∧ #C ≤ #T * ζ ∧
      (∃ i, cluster u i = u ∧ cluster v i = v) ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Apart (cluster x) (cluster y) ∧ L.Everywhere m (exchange (cluster x) (cluster y)) := by
  have far := hC.disjoint_domain hu hv (notMem_tied.2 generic)
  obtain ⟨T, sub, both, apart, all⟩ := hC.exists_transversal (R := {u, v}) (by simp [insert_subset_iff, hu, hv])
    (by simp [Set.pairwiseDisjoint_insert, far])
  have uT : u ∈ T := both (by simp)
  have vT : v ∈ T := both (by simp)
  obtain ⟨a, inj, lists⟩ : ∃ a : Cluster n ζ, Function.Injective a ∧ univ.image a = L.domain u :=
    ⟨_, (orderEmbOfFin _ size).injective, image_orderEmbOfFin_univ _ size⟩
  have label (x : Fin n) : ∃ c : Cluster n ζ, (x = u → c = a) ∧ (x ∈ T → Function.Injective c ∧ univ.image c = L.domain x ∧
      (∀ i, a i = u → c i = x) ∧ (x ≠ u → L.Everywhere m (exchange a c))) := by
    by_cases other : x ∈ T ∧ x ≠ u
    · obtain ⟨c, h⟩ := hC.exists_everywhere hu (sub other.1) room inj lists (apart uT other.1 other.2.symm)
      exact ⟨c, by grind⟩
    · exact ⟨a, by grind⟩
  choose cluster first good using label
  have far (x) (hx : x ∈ T) (y) (hy : y ∈ T) (ne : x ≠ y) : Apart (cluster x) (cluster y) :=
    .of_disjoint (good x hx).1 (good y hy).1 (good x hx).2.1 (good y hy).2.1 (apart hx hy ne)
  obtain ⟨i, -, base⟩ := mem_image.1 (lists ▸ hC.self_mem_domain hu)
  obtain rfl := first u rfl
  refine ⟨T, cluster, uT, vT, ?_, ⟨i, base, (good v vT).2.2.1 i base⟩, fun x hx y hy ne => ⟨far x hx y hy ne, ?_⟩⟩
  · calc #C ≤ #(T.biUnion L.domain) := card_le_card fun x hx => mem_biUnion.2 ((all x hx).imp fun _ h => ⟨h.1, h.2.2⟩)
      _ ≤ _ := card_biUnion_le_card_mul _ _ _ fun x hx => size ▸ hC.card_domain_le (sub hx) hu
  have hub (z) (hz : z ∈ T) := (good z hz).2.2.2
  obtain rfl | xu := eq_or_ne x u
  · exact hub y hy ne.symm
  obtain rfl | yu := eq_or_ne y u
  · exact exchange_comm (cluster x) _ ▸ hub x hx xu
  have := ((hub x hx xu).mul (hub y hy yu)).mul (hub x hx xu).inv
  rw [conj_exchange] at this
  simpa only [Function.comp_def, exchange_apply_left (far u uT x hx xu.symm),
    exchange_apply_apart (far u uT y hy yu.symm) (far x hx y hy ne)] using this

end HasBlocks
end SymmetricActions.LocalSymmetries
