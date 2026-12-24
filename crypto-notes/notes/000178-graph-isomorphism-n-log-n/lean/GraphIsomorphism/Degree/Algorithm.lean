import GraphIsomorphism.Algorithms
import GraphIsomorphism.Degree.Layers
import Shared.Complexity.PermGroups.DisjointUnions
import Shared.Complexity.PolyTime.Search.Graphs

/-!
# Graphs of bounded degree (Corollary 1.4)

Each component is read layer by layer, for every image of its root. Then the components are matched.
-/

noncomputable section

namespace GraphIsomorphism.Degree

open Complexity Equiv PermGroups Pointwise

variable {α : Type} {e : α → Tree} {V : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  {X Y : ∀ a, V a → V a → Bool} {v v' : ∀ a, V a} {d : α → ℕ}

omit [∀ a, DecidableEq (V a)] in
theorem ptime_component (hX : PTime e X) (hv : PTime e v) : PTime e fun a => component (X a) (v a) := by
  have hV : Listed e V := hX.listed
  polytime [PDec.reachable]

variable (schreier : Schreier) (gns : GroheNeuenSchweitzer) (time : HasTime e (fun a => Fintype.card (V a)) d)
  (hd : PTime e d) (two : ∀ a, 2 ≤ d a) (hX : PTime e X) (hY : PTime e Y)

include schreier gns time hd two hX hY

/-- The next layer is read by Theorem 11.2. -/
theorem ptime_nextRows {D : ∀ a, Finset (V a)} {g : ∀ a, Perm (V a)} {H : ∀ a, Subgroup (Perm (V a))} (hv : PTime e v)
    (hD : PTime e D) (hg : PTime e g) (hH : PTime e H)
    (L : ∀ a, Layer (X a) (Y a) (v a) (v' a) (d a) (D a) (g a) (H a)) :
    PTime e fun a => (nextRows (X a) (Y a) (v a) (D a) (g a) (H a)).solution :=
  have hV : Listed e V := hX.listed
  ptime_solution_of_youngType schreier gns (D := fun a => reached (X a) (v a) (D a)) time hV hd two (by polytime)
    (by polytime) (fun a => youngType_rows (L a).invariant (L a).free) fun a => (L a).gamma

variable (degree : ∀ a p, ({q | X a p q = true} : Finset _).card ≤ d a)

include degree

/-- The isomorphisms that map the component of `v` to that of `v'`, and `v` to `v'`. -/
theorem ptime_rooted (hv : PTime e v) (hv' : PTime e v') :
    PTime e fun a => rooted (X a) (Y a) (v a) (v' a) (component (X a) (v a)) := by
  classical
  have hV : Listed e V := hX.listed
  let Inv (a) (s : Finset (V a) × Perm (V a) × Subgroup (Perm (V a))) :=
    Layer (X a) (Y a) (v a) (v' a) (d a) s.1 s.2.1 s.2.2
  refine Computes.ptime (Finds.computes (P := fun a C => C = rooted (X a) (Y a) (v a) (v' a) (component (X a) (v a)))
    (Finds.repeat (c := fun _ => 0) Inv (fun _ s => s.1ᶜ.card) (fun a => (∅, swap (v a) (v' a), fixing ⊤ {v a}))
      ((Bounded.finset hV).prod ((Bounded.permutations hV).prod (.subgroups hV))).subtype (by polytime)
      (fun a => layer_start (Nat.le_of_succ_le (two a))) (PTime.pbound (by polytime)) ?_) fun _ _ h => h)
  have solved := ptime_nextRows schreier gns (e := sub (ext e _) fun p => Inv p.1 p.2)
    (X := fun p : With Inv => X p.1.1)
    (Y := fun p => Y p.1.1) (time.pull (fun p : With Inv => p.1.1) PTree.self.fst) (by polytime) (fun _ => two _)
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime) (by polytime) fun p => p.2
  -- Stop if no new vertex is reached, or if no candidate is left.
  refine ⟨_, solved.computes.map (g := fun p C =>
    if reached (X p.1.1) (v p.1.1) p.1.2.1 = p.1.2.1 then Sum.inr (p.1.2.2.1 • (p.1.2.2.2 : Set (Perm (V p.1.1))))
    else if C.Nonempty then Sum.inl (reached (X p.1.1) (v p.1.1) p.1.2.1, p.1.2.2.1 * pick C, groupOf C) else Sum.inr ∅)
    (by polytime), ?_⟩
  rintro ⟨⟨a, D, g, H⟩, L⟩
  dsimp only at L ⊢
  split_ifs with closed some
  · exact L.eq_component closed ▸ L.eq.symm
  · exact ⟨L.next (Nat.le_of_succ_le (two a)) (degree a) (pick_mem some),
      Finset.card_lt_card (compl_lt_compl_iff_lt.2 (lt_of_le_of_ne subset_reached (Ne.symm closed)))⟩
  · exact (Set.eq_empty_of_forall_notMem fun k hk =>
      some ⟨_, mem_smul_iff.1 (L.rooted_next.le ⟨hk.1, fun p hp => hk.2 p (L.reached_subset hp)⟩)⟩).symm

variable (symm : ∀ a p q, Y a p q = Y a q p)

include symm

/-- The isomorphisms between two components: choose a root in the first, and try all its images. -/
theorem ptime_matched {c c' : ∀ a, Finset (V a)} (hc : PTime e c) (hc' : PTime e c')
    (mem : ∀ a, c a ∈ components (X a) ∧ c' a ∈ components (Y a)) :
    PTime e fun a => matched (X a) (Y a) (c a) (c' a) := by
  have hV : Listed e V := hX.listed
  obtain ⟨root, hroot, eq⟩ := PDec.exists_ptime (p := fun a v => component (X a) v = c a) hV
    (by polytime [ptime_component]) fun a => (Finset.mem_image.1 (mem a).1).imp fun _ h => h.2
  have each := ptime_rooted schreier gns (e := ext e V) (time.pull Sigma.fst ptree_ext) hd.weaken (fun _ => two _)
    hX.weaken hY.weaken (fun _ => degree _) hroot.weaken .var
  refine .of_union (s := c') (fun a v' => rooted (X a) (Y a) (root a) v' (component (X a) (root a))) hV hc'
    each.restrict (fun _ => isLocal_matched.isCoset _ _) fun a g => ?_
  obtain ⟨w, -, eq'⟩ := Finset.mem_image.1 (mem a).2
  rw [← eq a, ← eq']
  exact mem_matched_iff (symm a)

/-- **Corollary 1.4.** All the isomorphisms are computed. -/
theorem ptime_isomorphisms : PTime e fun a => {g : Perm (V a) | ∀ p q, Y a (g p) (g q) = X a p q} := by
  have hV : Listed e V := hX.listed
  refine (PTime.componentwise (P := fun a => components (X a)) (P' := fun a => components (Y a))
    (iso := fun a => matched (X a) (Y a)) hV (by polytime [ptime_component]) (by polytime [ptime_component]) ?_
    (fun _ => isLocal_matched) (fun _ p => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ p), mem_component.2 .refl⟩)
    fun a => Finset.forall_mem_image.2 fun _ _ => Finset.forall_mem_image.2 fun _ _ _ h h' =>
      (component_eq (symm a) h).symm.trans (component_eq (symm a) h')).congr
    fun a => Set.ext fun _ => (mem_componentwise_iff (symm a)).symm
  let Pair := With fun a (c : Finset (V a) × Finset (V a)) => c.1 ∈ components (X a) ∧ c.2 ∈ components (Y a)
  exact ptime_matched schreier gns (time.pull (fun p : Pair => p.1.1) PTree.self.fst) (by polytime) (fun _ => two _)
    (by polytime) (by polytime) (fun _ => degree _) (fun _ => symm _) (by polytime) (by polytime) fun p => p.2

end GraphIsomorphism.Degree
