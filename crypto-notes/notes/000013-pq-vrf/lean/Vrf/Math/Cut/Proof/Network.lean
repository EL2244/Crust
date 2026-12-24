import Vrf.Math.Cut.Statement
import Vrf.Math.Cut.Proof.Nested
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
/-! # The network of the lemma

The nodes are numbered by e. A node u becomes a path (u, 0), (u, 1), …, and (u, e w + 1) has a second edge to (w, 0) if w
is an input of u. The vertices of a node in T have one edge, to the sink. -/
namespace Vrf.Math.Cut
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ} (inp : V → Finset V) (e : V ≃ Fin N) (T : Finset V)

def along (x : V × Fin (N + 1)) : Finset (V × Fin (N + 1)) := univ.filter fun y => y.1 = x.1 ∧ y.2.val = x.2.val + 1
def down (x : V × Fin (N + 1)) : Finset (V × Fin (N + 1)) :=
  univ.filter fun y => y.2 = 0 ∧ y.1 ∈ inp x.1 ∧ (e y.1).val + 1 = x.2.val
def edges (x : V × Fin (N + 1)) : Finset (V × Fin (N + 1)) := if x.1 ∈ T then ∅ else along x ∪ down inp e x
def sink (x : V × Fin (N + 1)) : ℕ := if x.1 ∈ T then 1 else 0
/-- The vertices made from S, and the first vertex of each outside input. -/
def made (N : ℕ) (S : Finset V) : Finset (V × Fin (N + 1)) := S ×ˢ univ ∪ outside inp S ×ˢ {0}

theorem along_le (x : V × Fin (N + 1)) : (along x).card ≤ 1 :=
  card_le_one.2 fun a ha b hb => by
    simp only [along, mem_filter, mem_univ, true_and] at ha hb
    exact Prod.ext (ha.1.trans hb.1.symm) (Fin.ext (by omega))

theorem down_le (x : V × Fin (N + 1)) : (down inp e x).card ≤ 1 :=
  card_le_one.2 fun a ha b hb => by
    simp only [down, mem_filter, mem_univ, true_and] at ha hb
    exact Prod.ext (e.injective (Fin.ext (by omega))) (ha.1.trans hb.1.symm)

theorem two_edges (x : V × Fin (N + 1)) : sink T x + (edges inp e T x).card ≤ 2 := by
  have := along_le x
  have := down_le inp e x
  have := card_union_le (along x) (down inp e x)
  unfold sink edges
  split_ifs
  · simp
  · omega

theorem one_edge (u : V) : sink T (u, (0 : Fin (N + 1))) + (edges inp e T (u, 0)).card ≤ 1 := by
  have := along_le (u, (0 : Fin (N + 1)))
  have h : down inp e (u, 0) = ∅ := by simp [down]
  unfold sink edges
  split_ifs
  · simp
  · rw [h, union_empty]; omega

theorem first_mem {S : Finset V} {u w : V} (hu : u ∈ S) (hw : w ∈ inp u) : (w, 0) ∈ made inp N S := by
  by_cases h : w ∈ S
  · simp [made, h]
  · simp only [made, outside, mem_union, mem_product, mem_sdiff, mem_biUnion, mem_singleton]
    exact Or.inr ⟨⟨⟨u, hu, hw⟩, h⟩, trivial⟩

theorem leave_made {S : Finset V} (hT : ∀ u ∈ S, u ∉ T) :
    leave (edges inp e T) (sink T) (made inp N S) ≤ (outside inp S).card := by
  have dis : Disjoint (S ×ˢ (univ : Finset (Fin (N + 1)))) (outside inp S ×ˢ {0}) := by
    rw [disjoint_left]
    intro x h1 h2
    simp only [outside, mem_product, mem_sdiff] at h1 h2
    exact h2.1.2 h1.1
  have a : ∑ x ∈ S ×ˢ (univ : Finset (Fin (N + 1))), (sink T x + (edges inp e T x \ made inp N S).card) = 0 := by
    refine sum_eq_zero fun x hx => ?_
    have hx := (mem_product.1 hx).1
    have : edges inp e T x ⊆ made inp N S := by
      intro y hy
      simp only [edges, if_neg (hT _ hx), along, down, mem_union, mem_filter, mem_univ, true_and] at hy
      rcases hy with hy | hy
      · simp [made, hy.1, hx]
      · have := first_mem inp (N := N) hx hy.2.1
        rwa [← hy.1] at this
    rw [sdiff_eq_empty_iff_subset.2 this, sink, if_neg (hT _ hx)]; simp
  have b : ∑ x ∈ outside inp S ×ˢ ({0} : Finset (Fin (N + 1))), (sink T x + (edges inp e T x \ made inp N S).card) ≤
      (outside inp S ×ˢ ({0} : Finset (Fin (N + 1)))).card • 1 := by
    refine sum_le_card_nsmul _ _ _ ?_
    rintro ⟨u, j⟩ hx
    obtain rfl : j = 0 := by simpa using (mem_product.1 hx).2
    exact le_trans (Nat.add_le_add_left (card_le_card sdiff_subset) _) (one_edge inp e T u)
  have c := sum_union (f := fun x => sink T x + (edges inp e T x \ made inp N S).card) dis
  rw [leave]
  refine le_trans (le_of_eq c) ?_
  rw [a]
  simpa using b

theorem made_reach {S : Finset V} {r v : V} {k : ℕ} (hT : ∀ u ∈ S, u ∉ T) (h : Opens inp k r v S)
    (B : Finset (V × Fin (N + 1))) (hr : {(r, 0)} ⊆ B) (hB : made inp N S ∩ grow (edges inp e T) B ⊆ B) :
    made inp N S ⊆ B := by
  have step : ∀ x ∈ B, ∀ y ∈ edges inp e T x, y ∈ made inp N S → y ∈ B := fun x hx y hy hm =>
    hB (mem_inter.2 ⟨hm, mem_union_right _ (mem_biUnion.2 ⟨x, hx, hy⟩)⟩)
  have path : ∀ u ∈ S, (u, 0) ∈ B → ∀ j, (u, j) ∈ B := fun u hu h0 j => by
    induction j using Fin.induction with
    | zero => exact h0
    | succ j ih => exact step _ ih _ (by simp [edges, hT u hu, along]) (by simp [made, hu])
  have next : ∀ u ∈ S, (u, 0) ∈ B → ∀ w ∈ inp u, (w, 0) ∈ B := fun u hu h0 w hw =>
    step _ (path u hu h0 (e w).succ) _ (by simp [edges, hT u hu, down, hw]) (first_mem inp hu hw)
  have all : ∀ u, Feeds inp S r u → (u, 0) ∈ B := fun u hu => by
    induction hu with
    | refl => exact hr (mem_singleton_self _)
    | tail _ hb ih => exact next _ hb.1 ih _ hb.2.2
  rintro ⟨u, j⟩ hx
  simp only [made, outside, mem_union, mem_product, mem_univ, and_true, mem_sdiff, mem_biUnion, mem_singleton] at hx
  rcases hx with hx | ⟨⟨⟨a, ha, hu⟩, -⟩, rfl⟩
  · exact path u hx (all u (h.feeds u hx)) j
  · exact next a ha (all a (h.feeds a ha)) u hu

theorem cut_proof {ι : Type} [Fintype ι] {k : ℕ} (r : V) (v : ι → V) (hv : Function.Injective v) (S : ι → Finset V)
    (h : ∀ i, Opens inp k r (v i) (S i)) (hno : ∀ i j, v j ∉ S i) : Fintype.card ι ≤ 2 ^ (k - 1) := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · simp
  let e := Fintype.equivFin V
  let T := univ.image v
  have hT : ∀ i, ∀ u ∈ S i, u ∉ T := fun i u hu ht => by
    obtain ⟨j, -, rfl⟩ := mem_image.1 ht
    exact hno i j hu
  have hv0 : ∀ i, (v i, 0) ∈ made inp (Fintype.card V) (S i) := fun i => by simp [made, (h i).among]
  have hs : ∀ i, sink T (v i, (0 : Fin (Fintype.card V + 1))) = 1 := fun i => by simp [sink, T]
  obtain ⟨A, hA, hX⟩ := covers (leave (edges inp e T) (sink T)) (leave_sub _ _) (grow (edges inp e T))
    (fun _ => subset_union_left) (leave_grow _ _ (two_edges inp e T)) {(r, 0)}
    (by
      rw [leave, sum_singleton]
      exact le_trans (Nat.add_le_add_left (card_le_card sdiff_subset) _) (one_edge inp e T r))
    (fun B hB => Nat.pos_of_ne_zero fun h0 => by
      rw [leave, sum_eq_zero_iff] at h0
      have : made inp _ (S i₀) ⊆ B := made_reach inp e T (hT i₀) (h i₀) B hB fun y hy => by
        rcases mem_union.1 (mem_inter.1 hy).2 with hy | hy
        · exact hy
        · obtain ⟨x, hx, hy⟩ := mem_biUnion.1 hy
          have := h0 x hx
          exact sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 (by omega)) hy
      have := h0 _ (this (hv0 i₀))
      have := hs i₀
      omega) (k - 1)
  have hin : univ.image (fun i => (v i, (0 : Fin (Fintype.card V + 1)))) ⊆ A := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    refine hX _ (by simp [made, (h i).root]) (made_reach inp e T (hT i) (h i)) ?_ (hv0 i)
    have := leave_made inp e T (hT i)
    have := (h i).few
    omega
  refine le_trans ?_ ((sum_le_sum_of_subset hin).trans hA)
  rw [sum_image fun a _ b _ hab => hv (congrArg Prod.fst hab), ← card_univ, card_eq_sum_ones]
  exact sum_le_sum fun i _ => by rw [hs i]; omega
end Vrf.Math.Cut
