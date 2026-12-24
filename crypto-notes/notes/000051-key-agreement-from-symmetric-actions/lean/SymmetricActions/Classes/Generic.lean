import SymmetricActions.Classes.Stable

/-! # Generic points and free sets (Definition 11.4, Lemmas 13.5 and 14.3)

A point is generic over `F` if naming the points of `F` leaves it with more than half of its class. This behaves like
linear independence: if `a` is generic and `b` is generic over `a`, then `a` is generic over `b`. So points that are chosen
generically one after another form a set that looks the same in every order. The paper finds such sets by sampling; the
exchange property does the same with a count of pairs. -/

noncomputable section
namespace SymmetricActions.LocalSymmetries
open Equiv Finset

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] {k t : ℕ} {L : LocalSymmetries Ω k} {C F G Y Z : Finset Ω} {σ : Perm Ω}
  {a b p q : Ω}

/-! ## Generic points -/

/-- The type of `p` over `F` has more than half of the points of its class. -/
def Generic (L : LocalSymmetries Ω k) (F : Finset Ω) (p : Ω) : Prop := #(L.classOf p) < 2 * #(L.typeOver F p)

theorem generic_empty (pos : 0 < k) : L.Generic ∅ p := by
  have := card_pos.2 ⟨p, self_mem_classOf (L := L) pos⟩
  rw [Generic, typeOver_empty]
  omega

theorem Generic.mono (h : L.Generic G p) (sub : F ⊆ G) : L.Generic F p :=
  h.trans_le (Nat.mul_le_mul_left 2 (card_le_card (typeOver_subset sub)))

theorem Generic.notMem (h : L.Generic F p) (large : 1 < #(L.classOf p)) : p ∉ F := fun hp => by
  have := card_typeOver_le_one (L := L) hp
  unfold Generic at h
  omega

theorem Generic.card_le (h : L.Generic F p) : #(insert p F) ≤ k :=
  let ⟨_, hq⟩ := card_pos.1 (show 0 < #(L.typeOver F p) by unfold Generic at h; omega)
  let ⟨_, hσ, _⟩ := mem_typeOver.1 hq
  L.card_le hσ

theorem Generic.of_mem_typeOver (h : L.Generic F p) (hq : q ∈ L.typeOver F p) : L.Generic F q := by
  rwa [Generic, typeOver_eq hq, classOf_eq (typeOver_subset_classOf hq)]

/-- Two generic types in one class meet. -/
theorem Generic.exists_common (h : L.Generic F p) (h' : L.Generic G q) (hq : q ∈ L.classOf p) :
    ∃ r ∈ L.typeOver F p, r ∈ L.typeOver G q := by
  rw [Generic, classOf_eq hq] at h'
  unfold Generic at h
  exact (inter_nonempty_of_card_lt_card_add_card (s := L.classOf p) (t := L.typeOver F p) (u := L.typeOver G q)
    typeOver_subset_classOf (classOf_eq hq ▸ typeOver_subset_classOf) (by omega)).imp fun _ => mem_inter.1

/-- So a class has at most one generic type over `F`. -/
theorem Generic.mem_typeOver (h : L.Generic F p) (h' : L.Generic F q) (hq : q ∈ L.classOf p) : q ∈ L.typeOver F p :=
  let ⟨_, hr, hr'⟩ := h.exists_common h' hq
  typeOver_eq hr ▸ mem_typeOver_symm hr'

/-- Local symmetries preserve genericity. -/
theorem Holds.generic_iff (h : L.Holds G σ) (sub : insert p F ⊆ G) : L.Generic (F.image σ) (σ p) ↔ L.Generic F p := by
  have map {F : Finset Ω} {p : Ω} {σ : Perm Ω} (h : L.Holds (insert p F) σ) (hp : L.Generic F p) :
      L.Generic (F.image σ) (σ p) := by
    rw [Generic, classOf_eq (h.mem_classOf (mem_insert_self _ _))]
    exact hp.trans_le (Nat.mul_le_mul_left 2 h.card_typeOver_le)
  refine ⟨fun hp => ?_, map (h.mono sub)⟩
  have back := L.inv (h.mono sub)
  rw [image_insert] at back
  have := map back hp
  rwa [image_inv_image, show σ⁻¹ (σ p) = p from σ.symm_apply_apply p] at this

/-- A local symmetry can be extended so that it sends any generic point to any other one of the same class. -/
theorem Holds.extend_generic (h : L.Holds F σ) (hp : L.Generic F p) (hq : L.Generic (F.image σ) q)
    (same : q ∈ L.classOf p) : ∃ τ : Perm Ω, L.Holds (insert p F) τ ∧ (∀ a ∈ F, τ a = σ a) ∧ τ p = q := by
  obtain ⟨ψ, hψ, eq⟩ := h.extendTo (subset_insert p F) hp.card_le
  rw [← image_congr (g := σ) eq] at hq
  obtain ⟨ρ, hρ, fix, rfl⟩ := LocalSymmetries.mem_typeOver.1 <| ((hψ.generic_iff (Subset.refl _)).2 hp).mem_typeOver hq
    (classOf_eq (hψ.mem_classOf (mem_insert_self _ _)) ▸ same)
  exact ⟨ρ * ψ, L.mul hψ (by rwa [image_insert]), fun a ha => (fix _ (mem_image_of_mem _ ha)).trans (eq a ha), rfl⟩

/-- All generic pairs in a class look alike. -/
theorem exists_holds_pair {a' b' : Ω} (ha : L.Generic F a) (hb : L.Generic (insert a F) b) (ha' : L.Generic F a')
    (hb' : L.Generic (insert a' F) b') (sameA : a' ∈ L.classOf a) (sameB : b' ∈ L.classOf b) :
    ∃ σ : Perm Ω, L.Holds (insert b (insert a F)) σ ∧ (∀ c ∈ F, σ c = c) ∧ σ a = a' ∧ σ b = b' := by
  obtain ⟨σ, hσ, fix, rfl⟩ := mem_typeOver.1 (ha.mem_typeOver ha' sameA)
  obtain ⟨τ, hτ, eq, rfl⟩ := hσ.extend_generic hb (by rwa [image_insert, image_of_fixes fix]) sameB
  exact ⟨τ, hτ, fun c hc => (eq c (mem_insert_of_mem hc)).trans (fix c hc), eq a (mem_insert_self _ _), rfl⟩

omit [DecidableEq Ω] [Fintype Ω] in
/-- If everybody points at more than half of the people, then two people point at each other. -/
theorem exists_mutual (r : Ω → Ω → Prop) [∀ a, DecidablePred (r a)] (ne : G.Nonempty)
    (most : ∀ a ∈ G, #G < 2 * #(G.filter (r a))) : ∃ a ∈ G, ∃ b ∈ G, r a b ∧ r b a := by
  by_contra! none
  refine absurd (sum_lt_sum_of_nonempty ne most) (not_lt.2 ?_)
  calc ∑ a ∈ G, 2 * #(G.filter (r a))
      = ∑ a ∈ G, ∑ b ∈ G, ((if r a b then 1 else 0) + if r b a then 1 else 0) := by
        simp only [two_mul, sum_add_distrib, card_filter]
        rw [sum_comm (f := fun a b => if r b a then 1 else 0)]
    _ ≤ ∑ _a ∈ G, ∑ _b ∈ G, 1 := sum_le_sum fun a ha => sum_le_sum fun b hb => by have := none a ha b hb; grind
    _ = _ := by simp

/-- **The exchange property.** Most pairs are generic, so some pair is generic in both orders, and then all are. -/
theorem Generic.swap (ha : L.Generic F a) (hb : L.Generic (insert a F) b) (same : b ∈ L.classOf a) :
    L.Generic (insert b F) a := by
  classical
  have most (a' : Ω) (ha' : a' ∈ L.typeOver F a) :
      #(L.typeOver F a) < 2 * #((L.typeOver F a).filter (L.Generic (insert a' F))) := by
    obtain ⟨σ, hσ, fix, rfl⟩ := LocalSymmetries.mem_typeOver.1 ha'
    obtain ⟨τ, hτ, eq⟩ := hσ.extendTo (subset_insert b _) hb.card_le
    have hb' := (hτ.generic_iff (Subset.refl _)).2 hb
    rw [image_congr (g := σ) eq, image_insert, image_of_fixes fix] at hb'
    have cls := (classOf_eq (hτ.mem_classOf (mem_insert_self _ _))).trans (classOf_eq same)
    refine ((card_le_card (cls ▸ typeOver_subset_classOf)).trans_lt hb').trans_le
      (Nat.mul_le_mul_left 2 (card_le_card fun c hc => mem_filter.2 ⟨?_, hb'.of_mem_typeOver hc⟩))
    exact ha.mem_typeOver ((hb'.of_mem_typeOver hc).mono (subset_insert _ _)) (cls ▸ typeOver_subset_classOf hc)
  obtain ⟨a', ha', b', hb', forth, back⟩ := exists_mutual (fun a' => L.Generic (insert a' F))
    ⟨b, ha.mem_typeOver (hb.mono (subset_insert _ _)) same⟩ most
  obtain ⟨σ, hσ, fix, rfl, rfl⟩ := exists_holds_pair ha hb (ha.of_mem_typeOver ha') forth (typeOver_subset_classOf ha')
    (classOf_eq same ▸ typeOver_subset_classOf hb')
  rwa [← hσ.generic_iff (insert_comm a b F).subset, image_insert, image_of_fixes fix]

/-! ## Free sets -/

/-- Each point of `Y` is generic over `F` and the other points of `Y`. -/
def Free (L : LocalSymmetries Ω k) (F Y : Finset Ω) : Prop := ∀ y ∈ Y, L.Generic (F ∪ Y.erase y) y

theorem Free.mono (h : L.Free G Z) (subF : F ⊆ G) (subY : Y ⊆ Z) : L.Free F Y :=
  fun y hy => (h y (subY hy)).mono (union_subset_union subF (erase_subset_erase y subY))

theorem Free.generic (h : L.Free F Y) (ha : a ∈ Y) : L.Generic F a := (h a ha).mono subset_union_left

theorem Free.generic_insert (h : L.Free F Y) (ha : a ∈ Y) (hb : b ∈ Y) (ne : a ≠ b) : L.Generic (insert a F) b :=
  (h b hb).mono (insert_subset (by simp [ha, ne]) subset_union_left)

/-- A free set stays free when a generic point of its class is added. -/
theorem Free.insert (h : L.Free F Y) (hb : L.Generic (F ∪ Y) b) (same : ∀ y ∈ Y, b ∈ L.classOf y) :
    L.Free F (insert b Y) := by
  intro y hy
  by_cases new : y = b
  · rw [new]
    exact hb.mono fun c => by simp; grind
  · have hy : y ∈ Y := by simpa [new] using hy
    exact ((h y hy).swap (hb.mono fun c => by simp; grind) (same y hy)).mono fun c => by simp; grind

/-- **A free set looks the same in every order,** and the same as any other free set of its class. -/
theorem Free.holds (h : L.Free F Y) (h' : L.Free F (Y.image σ)) (fix : ∀ a ∈ F, σ a = a)
    (same : ∀ y ∈ Y, σ y ∈ L.classOf y) (small : #F ≤ k) : L.Holds (F ∪ Y) σ := by
  induction Y using Finset.induction_on with
  | empty => simpa using (L.one small).congr fix
  | insert y Y new ih =>
    rw [image_insert] at h'
    have old := ih (h.mono (Subset.refl _) (subset_insert _ _)) (h'.mono (Subset.refl _) (subset_insert _ _))
      fun z hz => same z (mem_insert_of_mem hz)
    have hy := h y (mem_insert_self _ _)
    have hy' := h' (σ y) (mem_insert_self _ _)
    rw [erase_insert new] at hy
    rw [erase_insert (by simpa using new), ← image_of_fixes fix, ← image_union] at hy'
    obtain ⟨τ, hτ, eq, last⟩ := old.extend_generic hy hy' (same y (mem_insert_self _ _))
    rw [union_insert]
    exact hτ.congr ((forall_mem_insert ..).2 ⟨last.symm, fun a ha => (eq a ha).symm⟩)

/-! ## Classes that resist halving -/

/-- `C` is a class, and naming fewer than `t` points never cuts it into types of at most half its size. -/
structure Resists (L : LocalSymmetries Ω k) (C : Finset Ω) (t : ℕ) : Prop where
  isClass : ∀ u ∈ C, L.classOf u = C
  one_lt : 1 < #C
  le : t ≤ k
  exists_generic : ∀ F : Finset Ω, #F < t → ∃ u ∈ C, L.Generic F u

theorem Resists.mem_classOf (h : L.Resists C t) (ha : a ∈ C) (hb : b ∈ C) : b ∈ L.classOf a := (h.isClass a ha).symm ▸ hb

theorem Resists.notMem (h : L.Resists C t) (ha : a ∈ C) (generic : L.Generic F a) : a ∉ F :=
  generic.notMem ((h.isClass a ha).symm ▸ h.one_lt)

/-- Such a class contains large free sets over any few points. -/
theorem Resists.exists_free (h : L.Resists C t) (F : Finset Ω) (m : ℕ) (small : #F + m ≤ t) :
    ∃ Y ⊆ C, #Y = m ∧ L.Free F Y := by
  induction m with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp [Free]⟩
  | succ m ih =>
    obtain ⟨Y, sub, rfl, free⟩ := ih (by omega)
    obtain ⟨u, hu, generic⟩ := h.exists_generic (F ∪ Y) ((card_union_le _ _).trans_lt small)
    exact ⟨insert u Y, insert_subset hu sub, card_insert_of_notMem (h.notMem hu (generic.mono subset_union_right)),
      free.insert generic fun y hy => h.mem_classOf (sub hy) hu⟩

end SymmetricActions.LocalSymmetries
