import GraphIsomorphism.Deduction.Tools

/-!
# Intersecting a coset with a normal subgroup

This is the method of Furst, Hopcroft and Luks. Keep the elements of the coset that agree with some element of the
normal subgroup on the first `i` points. Each further point costs an index of at most the degree.
-/

noncomputable section

namespace GraphIsomorphism.Deduction

open Complexity Equiv PermGroups

section
variable {V : Type} {F N : Subgroup (Perm V)}

/-- The elements of `F` that agree with an element of `N` on the listed points. -/
def agreeing (normal : ∀ g ∈ F, ∀ n ∈ N, g * n * g⁻¹ ∈ N) (l : List V) : Subgroup (Perm V) where
  carrier := {g | g ∈ F ∧ ∃ n ∈ N, ∀ v ∈ l, n v = g v}
  one_mem' := ⟨F.one_mem, 1, N.one_mem, fun _ _ => rfl⟩
  mul_mem' {g _} := fun ⟨hg, n, hn, eq⟩ ⟨hh, m, hm, eq'⟩ =>
    ⟨F.mul_mem hg hh, _, N.mul_mem (normal g hg m hm) hn, fun v hv => by simp [eq v hv, eq' v hv]⟩
  inv_mem' := fun ⟨hg, n, hn, eq⟩ =>
    ⟨F.inv_mem hg, _, normal _ (F.inv_mem hg) _ (N.inv_mem hn), fun v hv => by simp [← eq v hv]⟩

/-- A further point costs an index of at most the degree. -/
theorem relIndex_agreeing_le [Finite V] {normal : ∀ g ∈ F, ∀ n ∈ N, g * n * g⁻¹ ∈ N} {l : List V} {v : V}
    {G : Subgroup (Perm V)} (le : G ≤ agreeing normal l) : (agreeing normal (l ++ [v])).relIndex G ≤ Nat.card V := by
  refine relIndex_le_card (fun g w => ∃ n ∈ N, (∀ u ∈ l, n u = g u) ∧ n w = g v) (fun g hg => ?_) ?_
  · obtain ⟨n, hn, eq⟩ := (le hg).2
    exact ⟨n.symm (g v), n, hn, eq, by simp⟩
  · rintro g hg h hh w ⟨n, hn, eq, last⟩ ⟨m, hm, eq', last'⟩
    refine ⟨(le (mul_mem (inv_mem hg) hh)).1, _, normal _ (inv_mem (le hg).1) _ (mul_mem hm (inv_mem hn)),
      fun u hu => ?_⟩
    obtain hu | hu := List.mem_append.1 hu
    · simp [← eq u hu, eq' u hu]
    · simp [List.mem_singleton.1 hu, ← last, last']

end

variable {α : Type} {e : α → Tree} {V : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  {F N : ∀ a, Subgroup (Perm (V a))} {C : ∀ a, Set (Perm (V a))}

/-- One more point. -/
private theorem one_more (normal : ∀ a, ∀ g ∈ F a, ∀ n ∈ N a, g * n * g⁻¹ ∈ N a) {l : ∀ a, List (V a)} {v : ∀ a, V a}
    (hF : PTime e F) (hN : PTime e N) (hl : PTime e l) (hv : PTime e v) (coset : ∀ a, IsCoset (C a))
    (before : PTime e fun a => C a ∩ (agreeing (normal a) (l a) : Set (Perm (V a)))) :
    PTime e fun a => C a ∩ (agreeing (normal a) (l a ++ [v a]) : Set (Perm (V a))) := by
  have hV := hF.coeSubgroup.points
  have test : PDec (ext e fun a => Perm (V a)) fun p => p.2 ∈ agreeing (normal p.1) (l p.1 ++ [v p.1]) :=
    .congr (p := fun p : Σ a, Perm (V a) => p.2 ∈ F p.1 ∧
      (transporter (N p.1 : Set (Perm (V p.1))) (l p.1 ++ [v p.1]).toFinset fun v => p.2 • v).Nonempty) (by polytime)
      fun p => and_congr_right' (exists_congr fun n =>
        and_congr_right' (forall_congr' fun _ => by rw [List.mem_toFinset]; rfl))
  refine (before.subcoset (P := fun a g => g ∈ agreeing (normal a) (l a ++ [v a]))
    (fun a => agreeing (normal a) (l a ++ [v a]))
    (fun a => (coset a).inter (isCoset_coe _)) test test
    (hV.pbound_card.of_le fun a => relIndex_agreeing_le (groupOf_le fun g hg h hh =>
      Subgroup.mul_mem _ (Subgroup.inv_mem _ hg.2) hh.2))
    fun a g _ h _ hg => (Subgroup.mul_mem_cancel_left _ (inv_mem hg)).symm).congr fun a => Set.ext fun g => ?_
  exact ⟨fun ⟨hg, h⟩ => ⟨⟨hg, h.1, h.2.imp fun _ h => ⟨h.1, fun v hv => h.2 v (List.mem_append_left _ hv)⟩⟩, h⟩,
    fun h => ⟨h.1.1, h.2⟩⟩

/-- A coset inside a group that normalizes `N` can be intersected with `N` in polynomial time. -/
theorem ptime_inter_normal (hF : PTime e F) (hN : PTime e N) (hC : PTime e C) (coset : ∀ a, IsCoset (C a))
    (subset : ∀ a, C a ⊆ F a) (normal : ∀ a, ∀ g ∈ F a, ∀ n ∈ N a, g * n * g⁻¹ ∈ N a) :
    PTime e fun a => C a ∩ (N a : Set (Perm (V a))) := by
  have points := PTime.allOf hC.points
  obtain ⟨b, hb, small⟩ := Bounded.cosets hC.points
  have start : PTime e fun a => C a ∩ (agreeing (normal a) [] : Set (Perm (V a))) :=
    hC.congr fun a => Set.ext fun g => and_iff_left_of_imp fun hg => ⟨subset a hg, 1, one_mem _, by simp⟩
  refine (PTime.trajectory (σ := fun a i => C a ∩ (agreeing (normal a) ((allOf (V a)).take i) : Set (Perm (V a))))
    points.length start hb (fun a i _ => small a ⟨_, (coset a).inter (isCoset_coe _)⟩) ?_).congr
    fun a => Set.ext fun g => ?_
  · let Input := Σ a, Fin (allOf (V a)).length
    have code := PTree.self (e := fun p : Input => .node (.node (e p.1) (enc p.2))
      (enc (C p.1 ∩ (agreeing (normal p.1) ((allOf (V p.1)).take p.2) : Set (Perm (V p.1))))))
    have index : PTime _ fun p : Input => p.2.1 := code.fst.snd
    have points := points.pull _ code.fst.fst
    refine (one_more (C := fun p : Input => C p.1) (fun p : Input => normal p.1) (hF.pull _ code.fst.fst)
      (hN.pull _ code.fst.fst) (.take index points) (.getElem (h := fun p : Input => p.2.2) points index)
      (fun _ => coset _) code.snd).congr fun p => ?_
    rw [List.take_succ_eq_append_getElem p.2.2]
  · refine and_congr_right fun hg => ⟨fun hn => ⟨subset a hg, g, hn, fun _ _ => rfl⟩, fun ⟨_, n, hn, eq⟩ => ?_⟩
    rwa [← Equiv.ext fun v => eq v (by rw [List.take_length]; exact mem_allOf v)]

end GraphIsomorphism.Deduction
