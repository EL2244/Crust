import Shared.Complexity.PermGroups.Components
import Shared.Complexity.PermGroups.Stabilizers

/-!
# Computing the isomorphisms of disjoint unions

Greedy matching completes any partial isomorphism. To get all isomorphisms, take one of them, and for each component in
turn complete the generators of the ways to deviate from it first at that component.
-/

noncomputable section

open Complexity Equiv Finset PermGroups Pointwise

/-- **Sims's criterion.** A coset `D ⊆ M` is all of `M` if it can follow each element of `M` for one step beyond the
place where that element parts from `m`. -/
theorem PermGroups.IsCoset.subset_of_follows {V : Type} {M D : Set (Perm V)} {m : Perm V} (hM : IsCoset M)
    (hD : IsCoset D) (sub : D ⊆ M) (hm : m ∈ M) (l : List (Finset V))
    (last : ∀ g ∈ M, (∀ c ∈ l, ∀ v ∈ c, g v = m v) → g ∈ D)
    (follows : ∀ i < l.length, ∀ c ∈ l, ∀ g ∈ M, (∀ b ∈ l.take i, ∀ v ∈ b, g v = m v) →
      ∃ d ∈ D, (∀ b ∈ l.take i, ∀ v ∈ b, d v = m v) ∧ ∀ v ∈ c, d v = g v) : M ⊆ D := by
  have key (j i) (le : l.length ≤ i + j) : ∀ g ∈ M, (∀ b ∈ l.take i, ∀ v ∈ b, g v = m v) → g ∈ D := by
    induction j generalizing i with
    | zero => rwa [List.take_of_length_le (show l.length ≤ i from le)]
    | succ j ih =>
      obtain lt | ge := Nat.lt_or_ge i l.length
      case inr => rwa [List.take_of_length_le ge]
      intro g hg agrees
      obtain ⟨d, hd, before, here⟩ := follows i lt l[i] (List.getElem_mem lt) g hg agrees
      have rest := ih (i + 1) (by omega) _ (hM hm (sub hd) hg) fun b hb v hv => by
        rw [List.take_succ_eq_append_getElem lt, List.mem_append, List.mem_singleton] at hb
        exact smul_eq_of_smul_eq (a := m) (b := d) (c := g) (p := v) rfl
          (hb.elim (fun hb => (before b hb v hv).trans (agrees b hb v hv).symm) fun eq => here v (eq ▸ hv))
      simpa [mul_assoc] using hD hd (last m hm fun _ _ _ _ => rfl) rest
  exact fun g hg => key l.length 0 (by omega) g hg (by simp)

namespace Complexity

variable {α : Type} {e : α → Tree} {V : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  {P P' : ∀ a, Finset (Finset (V a))} {iso : ∀ a, Finset (V a) → Finset (V a) → Set (Perm (V a))}

/-- Greedy matching. If there is an isomorphism, we find one that agrees with `g` on every component that `g` maps
isomorphically. -/
theorem exists_completion {g : ∀ a, Perm (V a)} (hP : PTime e P) (hP' : PTime e P') (hg : PTime e g)
    (hiso : PTime (ext e fun a => Finset (V a) × Finset (V a)) fun p => iso p.1 p.2.1 p.2.2)
    (loc : ∀ a, IsLocal (iso a)) (disjoint : ∀ a, ∀ c ∈ P' a, ∀ d ∈ P' a, ∀ v ∈ c, v ∈ d → c = d) :
    ∃ m : ∀ a, Perm (V a), PTime e m ∧ ∀ a, (∀ c ∈ P a, ∀ c' ∈ P' a, g a ∈ iso a c c' → ∀ v ∈ c, m a v = g a v) ∧
      ((componentwise (P a) (P' a) (iso a)).Nonempty → m a ∈ componentwise (P a) (P' a) (iso a)) := by
  classical
  have hV := hg.equivCoe.listed
  let done (a) (f : Perm (V a)) := (P a).filter fun c => ∃ c' ∈ P' a, f ∈ iso a c c'
  let ways (a) (f : Perm (V a)) (c : Finset (V a) × Finset (V a)) :=
    transporter (iso a c.1 c.2) ((done a f).biUnion fun d => d) fun v => f v
  have small : SmallIf e fun a (f : Perm (V a)) => ∀ c ∈ P a, ∀ c' ∈ P' a, g a ∈ iso a c c' → ∀ v ∈ c, f v = g a v :=
    .of_bounded (.permutations hV)
  obtain ⟨m, hm, stuck⟩ := small.local_search g
    (fun a f => ((P a \ done a f) ×ˢ P' a).biUnion fun c => generators (ways a f c)) (fun a f => #(P a \ done a f)) hg
    (by polytime [PDec.bex]) (hP.card.pbound.of_le fun _ => card_le_card sdiff_subset) (fun _ _ _ _ _ _ _ _ => rfl)
    fun a f inv f' move => by
      obtain ⟨⟨c, c'⟩, hc, way⟩ := mem_biUnion.1 move
      obtain ⟨new, same⟩ := mem_of_mem_generators way
      have same {d} (hd : d ∈ done a f) (v) (hv : v ∈ d) : f' v = f v := same v (mem_biUnion.2 ⟨d, hd, hv⟩)
      have more : done a f ⊆ done a f' := fun d hd =>
        let ⟨mem, d', hd', old⟩ := mem_filter.1 hd
        mem_filter.2 ⟨mem, d', hd', (loc a).congr old (same hd)⟩
      refine ⟨fun d hd d' hd' old v hv => ?_, card_lt_card ⟨sdiff_subset_sdiff le_rfl more, fun sub => ?_⟩⟩
      · rw [same (mem_filter.2 ⟨hd, d', hd', (loc a).congr old (inv d hd d' hd' old)⟩) v hv, inv d hd d' hd' old v hv]
      · have left := mem_sdiff.1 (sub (mem_product.1 hc).1)
        exact left.2 (mem_filter.2 ⟨left.1, c', (mem_product.1 hc).2, new⟩)
  refine ⟨m, hm, fun a => ⟨(stuck a).1, fun ⟨_, full⟩ c hc => ?_⟩⟩
  by_contra no
  have new : c ∉ done a (m a) := fun h => no (mem_filter.1 h).2
  obtain ⟨c', hc', f, hf, same⟩ := (loc a).exists_extension (disjoint a) full (g := m a)
    (fun _ hd => (mem_filter.1 hd).2) (filter_subset ..) hc new
  obtain ⟨f, way⟩ := generators_nonempty.2 (show (ways a (m a) (c, c')).Nonempty from
    ⟨f, hf, fun v hv => let ⟨d, hd, hv⟩ := mem_biUnion.1 hv; same d hd v hv⟩)
  exact eq_empty_iff_forall_notMem.1 (stuck a).2 f
    (mem_biUnion.2 ⟨(c, c'), mem_product.2 ⟨mem_sdiff.2 ⟨hc, new⟩, hc'⟩, way⟩)

theorem ptime_componentwise (hV : Listed e V) (hP : PTime e P) (hP' : PTime e P')
    (hiso : PTime (ext e fun a => Finset (V a) × Finset (V a)) fun p => iso p.1 p.2.1 p.2.2)
    (loc : ∀ a, IsLocal (iso a)) (cover : ∀ a v, ∃ c ∈ P a, v ∈ c)
    (disjoint : ∀ a, ∀ c ∈ P' a, ∀ d ∈ P' a, ∀ v ∈ c, v ∈ d → c = d) :
    PTime e fun a => componentwise (P a) (P' a) (iso a) := by
  classical
  obtain ⟨fill, hfill, filled⟩ := exists_completion (e := ext e fun a => Perm (V a)) (iso := fun p => iso p.1)
    hP.weaken hP'.weaken .var (by polytime) (fun p => loc p.1) fun p => disjoint p.1
  obtain ⟨fill, rfl⟩ : ∃ f : ∀ a, Perm (V a) → Perm (V a), fill = fun p : Σ a, Perm (V a) => f p.1 p.2 :=
    ⟨fun a g => fill ⟨a, g⟩, rfl⟩
  let ways (a) (x : ℕ × Finset (V a) × Finset (V a)) :=
    transporter (iso a x.2.1 x.2.2) (((sorted (P a)).take x.1).toFinset.biUnion fun d => d) fun v => fill a 1 v
  let T (a) := ((insert 1 ((range (#(P a) + 1) ×ˢ P a ×ˢ P' a).biUnion fun x => generators (ways a x))).image
    (fill a)).filter fun g => ∀ c ∈ P a, ∃ c' ∈ P' a, g ∈ iso a c c'
  refine (PTime.hullFinset (T := T) hV (by polytime [PDec.bex, PDec.ball])).congr fun a => ?_
  have coset := (loc a).isCoset_componentwise (cover a) (disjoint a)
  have sound := coset.hull_subset (S := (T a : Set (Perm (V a)))) fun g hg => (mem_filter.1 (mem_coe.1 hg)).2
  refine Set.Subset.antisymm (fun σ hσ => ?_) sound
  have full (g) := (filled ⟨a, g⟩).2 ⟨σ, hσ⟩
  have gen {g} (hg : g ∈ insert 1 ((range (#(P a) + 1) ×ˢ P a ×ˢ P' a).biUnion fun x => generators (ways a x))) :
      fill a g ∈ hull (T a : Set (Perm (V a))) := subset_hull (mem_coe.2 (mem_filter.2 ⟨mem_image_of_mem _ hg, full g⟩))
  refine coset.subset_of_follows isCoset_hull sound (full 1) (sorted (P a)) (fun g _ same => ?_)
    (fun i hi c hc g hg same => ?_) hσ
  · rw [Equiv.ext (f := g) fun v => let ⟨c, hc, hv⟩ := cover a v; same c (mem_sorted.2 hc) v hv]
    exact gen (mem_insert_self ..)
  obtain ⟨c', hc', here⟩ := hg c (mem_sorted.1 hc)
  have way : g ∈ ways a (i, c, c') :=
    ⟨here, fun v hv => let ⟨b, hb, hv⟩ := mem_biUnion.1 hv; same b (List.mem_toFinset.1 hb) v hv⟩
  have followed := (loc a).isCoset_extending ((isCoset_hull (S := (T a : Set (Perm (V a))))).transporter
    (((sorted (P a)).take i).toFinset.biUnion fun d => d) fun v => fill a 1 v) c c'
  obtain ⟨-, d, ⟨hd, before⟩, same⟩ := followed.hull_subset (fun f hf => by
    obtain ⟨here, before⟩ := mem_of_mem_generators (mem_coe.1 hf)
    refine ⟨here, fill a f, ⟨gen (mem_insert_of_mem (mem_biUnion.2 ⟨(i, c, c'), ?_, hf⟩)), fun v hv => ?_⟩,
      (filled ⟨a, f⟩).1 c (mem_sorted.1 hc) c' hc' here⟩
    · exact mem_product.2
        ⟨mem_range.2 (Nat.lt_succ_of_lt (length_sorted (P a) ▸ hi)), mem_product.2 ⟨mem_sorted.1 hc, hc'⟩⟩
    obtain ⟨b, hb, mem⟩ := mem_biUnion.1 hv
    have part := mem_sorted.1 (List.mem_of_mem_take (List.mem_toFinset.1 hb))
    obtain ⟨b', hb', old⟩ := full 1 b part
    exact ((filled ⟨a, f⟩).1 b part b' hb' ((loc a).congr old fun w hw => before w (mem_biUnion.2 ⟨b, hb, hw⟩))
      v mem).trans (before v hv)) (subset_hull_generators way)
  exact ⟨d, hd, fun b hb v hv => before v (mem_biUnion.2 ⟨b, List.mem_toFinset.2 hb, hv⟩), same⟩

/-- **The isomorphisms between two disjoint unions are computed from those between their components.** -/
protected theorem PTime.componentwise (hV : Listed e V) (hP : PTime e P) (hP' : PTime e P')
    (hiso : PTime (Complexity.sub (ext e fun a => Finset (V a) × Finset (V a)) fun p => p.2.1 ∈ P p.1 ∧ p.2.2 ∈ P' p.1)
      fun p => iso p.1.1 p.1.2.1 p.1.2.2)
    (loc : ∀ a, IsLocal (iso a)) (cover : ∀ a v, ∃ c ∈ P a, v ∈ c)
    (disjoint : ∀ a, ∀ c ∈ P' a, ∀ d ∈ P' a, ∀ v ∈ c, v ∈ d → c = d) :
    PTime e fun a => componentwise (P a) (P' a) (iso a) := by
  have test : PDec (ext e fun a => Finset (V a) × Finset (V a)) fun p => p.2.1 ∈ P p.1 ∧ p.2.2 ∈ P' p.1 := by polytime
  refine (ptime_componentwise (iso := fun a c c' => {g | (c ∈ P a ∧ c' ∈ P' a) ∧ g ∈ iso a c c'}) hV hP hP'
    (test.branch (PTime.congr hiso fun p => Set.ext fun _ => and_iff_right p.2)
      (PTime.congr (PTime.emptyCoset hV).weaken.restrict fun p => Set.ext fun _ => iff_of_false (p.2 ·.1) id))
    (fun a => ⟨fun h => (loc a).smul_eq h.2, fun h same => ⟨h.1, (loc a).congr h.2 same⟩,
      fun hf hg hh => ⟨⟨hh.1.1, hf.1.2⟩, (loc a).trans hf.2 hg.2 hh.2⟩⟩) cover disjoint).congr fun a => ?_
  exact Set.ext fun _ => forall₂_congr fun _ hc =>
    exists_congr fun _ => and_congr_right fun hc' => (and_iff_right ⟨hc, hc'⟩).symm

end Complexity
