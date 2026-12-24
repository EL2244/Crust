import Vrf.Math.Cut.Proof.Network
/-! # From any graph to the finite part that the sets touch, and the lemma for each class of slots -/
namespace Vrf.Math.Cut
open Finset
variable {V ι : Type} [DecidableEq V] {inp : V → Finset V} {k : ℕ}

theorem Opens.restrict {U S : Finset V} {r v : V} (h : Opens inp k r v S) (hS : S ⊆ U) (hr : r ∈ U) (hv : v ∈ U) :
    Opens (fun u : {x // x ∈ U} => (inp u.1).subtype (· ∈ U)) k ⟨r, hr⟩ ⟨v, hv⟩ (S.subtype (· ∈ U)) := by
  have out : outside (fun u : {x // x ∈ U} => (inp u.1).subtype (· ∈ U)) (S.subtype (· ∈ U)) =
      (outside inp S).subtype (· ∈ U) := by
    ext x
    simp only [outside, mem_sdiff, mem_biUnion, mem_subtype]
    exact and_congr_left fun _ => ⟨fun ⟨a, ha⟩ => ⟨a.1, ha⟩, fun ⟨a, ha⟩ => ⟨⟨a, hS ha.1⟩, ha⟩⟩
  have feeds : ∀ u, Feeds inp S r u → ∀ hu : u ∈ U,
      Feeds (fun u : {x // x ∈ U} => (inp u.1).subtype (· ∈ U)) (S.subtype (· ∈ U)) ⟨r, hr⟩ ⟨u, hu⟩ := fun u hu => by
    induction hu with
    | refl => exact fun _ => .refl
    | tail _ hb ih => exact fun _ => .tail (ih (hS hb.1)) (by simpa using hb)
  refine ⟨mem_subtype.2 h.root, fun u hu => feeds u.1 (h.feeds _ (mem_subtype.1 hu)) u.2, ?_, ?_⟩
  · rw [out, card_subtype]
    exact (card_filter_le _ _).trans h.few
  · rw [out]
    exact mem_subtype.2 h.among

theorem cut_any [Fintype ι] (r : V) (v : ι → V) (hv : Function.Injective v) (S : ι → Finset V)
    (h : ∀ i, Opens inp k r (v i) (S i)) (hno : ∀ i j, v j ∉ S i) : Fintype.card ι ≤ 2 ^ (k - 1) := by
  let U := insert r (univ.biUnion S ∪ univ.image v)
  have hU : ∀ i, v i ∈ U := fun i => by simp [U]
  have hS : ∀ i, S i ⊆ U := fun i x hx =>
    mem_insert_of_mem (mem_union_left _ (mem_biUnion.2 ⟨i, mem_univ i, hx⟩))
  have hr : r ∈ U := mem_insert_self _ _
  exact cut_proof _ _ _ (fun a b e => hv (congrArg Subtype.val e)) _ (fun i => (h i).restrict (hS i) hr (hU i))
    fun i j hm => hno i j (mem_subtype.1 hm)

theorem by_class {K : Type} (I : Finset ι) (C : Finset K) (κ : ι → K) (hκ : ∀ i ∈ I, κ i ∈ C) (r v : ι → V)
    (hv : Function.Injective v) (S : ι → Finset V) (h : ∀ i, Opens inp k (r i) (v i) (S i))
    (hc : ∀ i ∈ I, ∀ j ∈ I, κ i = κ j → r i = r j ∧ v j ∉ S i) : I.card ≤ C.card * 2 ^ (k - 1) := by
  classical
  rw [mul_comm]
  refine card_le_mul_card_image_of_maps_to hκ _ fun x _ => ?_
  rcases (I.filter (κ · = x)).eq_empty_or_nonempty with e | ⟨i₀, h₀⟩
  · simp [e]
  have same : ∀ i j : I.filter (κ · = x), r i = r j ∧ v j ∉ S i := fun i j =>
    hc i (mem_filter.1 i.2).1 j (mem_filter.1 j.2).1 ((mem_filter.1 i.2).2.trans (mem_filter.1 j.2).2.symm)
  rw [← Fintype.card_coe]
  exact cut_any (r i₀) (fun i => v i) (fun a b e => Subtype.ext (hv e)) (fun i => S i)
    (fun i => (same i ⟨i₀, h₀⟩).1 ▸ h i) fun i j => (same i j).2
end Vrf.Math.Cut
