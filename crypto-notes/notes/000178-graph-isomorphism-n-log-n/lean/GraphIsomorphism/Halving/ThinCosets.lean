import GraphIsomorphism.Groups.Thickness
import GraphIsomorphism.Halving.ThreeCases
import GraphIsomorphism.Strings.Basic
import Shared.Complexity.PermGroups.Young

/-! In each of the three cases, the isomorphisms that agree with the guesses lie in a coset of half the thickness. -/

noncomputable section

namespace GraphIsomorphism

open Equiv Finset PermGroups Pointwise

variable {V C : Type} [Fintype V] [DecidableEq V] [DecidableEq C] {c c' : V → V → C} {v v' : V} {k : C} {h : ℕ}
  {g : Perm V}

/-- `M` lies in a coset of thickness at most `h`, and contains every isomorphism from `c` to `c'` that maps `v` to
`v'`. -/
structure ThinCover (h : ℕ) (c c' : V → V → C) (v v' : V) (M : Set (Perm V)) : Prop where
  thin : thickness (groupOf M) ≤ h
  contains : ∀ g : Perm V, g v = v' → (∀ a b, c' (g a) (g b) = c a b) → g ∈ M

theorem smul_around (iso : ∀ a b, c' (g a) (g b) = c a b) (a : V) : g • around c k a = around c' k (g a) := by
  ext b
  obtain ⟨b, rfl⟩ := MulAction.surjective g b
  rw [smul_mem_smul_finset_iff, mem_around, mem_around, ← iso]
  rfl

/-- Case 1: match the colors over `v`. -/
theorem SmallClasses.thinCover (small : SmallClasses h c v) (four : 4 ≤ h) :
    ThinCover h c c' v v' (colorIsos (fun b => c v b) fun b => c' v' b) := by
  refine ⟨thickness_le_of_card_orb_le four fun z => (card_le_card fun b hb => ?_).trans (small z),
    fun g eq iso => eq ▸ iso v⟩
  obtain ⟨g, hg, rfl⟩ := mem_orb.1 hb
  have mem := groupOf_le (G := aut ⊤ univ (c v)) (S := colorIsos (fun b => c v b) fun b => c' v' b)
    (fun a ha b hb => (mem_aut (G := ⊤) invariant_univ).2
      ⟨Subgroup.mem_top _, fun p _ => (ha _).symm.trans (by simpa using hb p)⟩) hg
  exact mem_block.2 ⟨mem_univ _, mem.2.2 z (mem_univ z)⟩

/-- The cliques of the graph. -/
def cliquesOf (c : V → V → C) (k : C) : Finset (Finset V) := blocks univ fun a => around c k a

theorem cliquesOf_cover (a : V) : ∃ X ∈ cliquesOf c k, a ∈ X :=
  ⟨_, block_mem_blocks (mem_univ a), mem_block.2 ⟨mem_univ a, rfl⟩⟩

theorem cliquesOf_disjoint : ∀ X ∈ cliquesOf c k, ∀ Y ∈ cliquesOf c k, ∀ a ∈ X, a ∈ Y → X = Y :=
  forall_mem_image.2 fun p _ => forall_mem_image.2 fun _ _ _ hX hY =>
    (block_eq_iff (mem_univ p)).2 ((mem_block.1 hX).2.symm.trans (mem_block.1 hY).2)

/-- Case 2: map cliques to cliques. -/
theorem Cliques.thinCover (cliques : Cliques h c k) (four : 4 ≤ h) :
    ThinCover h c c' v v' {g : Perm V | ∀ X ∈ cliquesOf c k, g • X ∈ cliquesOf c' k} := by
  refine ⟨?_, fun g _ iso => forall_mem_image.2 fun a _ => mem_image.2 ⟨g a, mem_univ _, Finset.ext fun b => ?_⟩⟩
  · have le : groupOf {g : Perm V | ∀ X ∈ cliquesOf c k, g • X ∈ cliquesOf c' k} ≤
        MulAction.stabilizer _ (cliquesOf c k) :=
      groupOf_le fun a ha b hb => MulAction.mem_stabilizer_finset'.2 fun X hX => by
        obtain ⟨p, -, eq⟩ := mem_image.1 hX
        obtain ⟨Y, hY, mem⟩ := cliquesOf_cover (c := c) (k := k) (a⁻¹ • b • p)
        rwa [mul_smul, cliquesOf_disjoint _ (hb X hX) _ (ha Y hY) (b • p)
          ((smul_mem_smul_finset_iff b).2 (eq ▸ mem_block.2 ⟨mem_univ p, rfl⟩)) (inv_smul_mem_iff.1 mem), inv_smul_smul]
    refine (madeOf_fixing fun g hg X hX => MulAction.mem_stabilizer_finset'.1 (le hg) hX).thickness_le
      (thickness_le_of_card_orb_le four fun z => (card_le_card fun b hb => ?_).trans (cliques.2 z))
      (thickness_induced_le four (card_blocks.trans_le cliques.1))
    obtain ⟨g, hg, rfl⟩ := mem_orb.1 hb
    exact MulAction.mem_stabilizer_finset'.1 ((mem_fixing.1 hg).2 _ (block_mem_blocks (mem_univ z)))
      (mem_block.2 ⟨mem_univ z, rfl⟩)
  · obtain ⟨b, rfl⟩ := MulAction.surjective g b
    rw [smul_mem_smul_finset_iff]
    simp only [mem_block, mem_univ, true_and, Perm.smul_def, ← smul_around iso, (MulAction.injective g).eq_iff]

/-- The matrix with rows `D`, and its counterpart under a bijection `g` that matches the rows. -/
def matrixInstance (c c' : V → V → C) (D : Finset V) (g : Perm V) : Instance V (V × V) C :=
  ⟨MulAction.stabilizer _ D, D ×ˢ univ, fun p => c p.1 p.2, fun p => c' (g p.1) (g p.2)⟩

omit [Fintype V] in
theorem invariant_stabilizer (D : Finset V) : Invariant (MulAction.stabilizer (Perm V) D) D :=
  fun _ hg _ hp => MulAction.mem_stabilizer_finset'.1 hg hp

/-- Case 3: match the two matrices whose rows are the neighbors of `v` and of `v'`. -/
theorem Coordinates.thinCover (coords : Coordinates h c (around c k v)) (four : 4 ≤ h)
    (rows : ∀ g' : Perm V, g' • around c k v = around c' k v' → g • around c k v = around c' k v') :
    ThinCover h c c' v v' (g • (matrixInstance c c' (around c k v) g).solution) := by
  refine ⟨?_, fun g' eq iso => mem_smul_iff.2 ⟨?_, fun p _ => by simpa [matrixInstance] using iso p.1 p.2⟩⟩
  · generalize around c k v = D at coords
    have inv := (invariant_stabilizer D).rows (Z := V)
    have le : groupOf (matrixInstance c c' D g).solution ≤
        aut (MulAction.stabilizer _ D) (D ×ˢ univ) fun p => c p.1 p.2 :=
      groupOf_le fun a ha b hb => mem_smul_iff.1 ((isos_eq_smul_aut inv ha).le hb)
    rw [groupOf_smul]
    refine (isSection_of_le le).thickness_le.trans ((madeOf_fixing ((invariant_stabilizer D).mono aut_le)).thickness_le
      (thickness_le_of_card_orb_le four fun z => ?_) (thickness_induced_le four coords.1))
    by_cases hz : z ∈ D
    · exact (card_le_card (((invariant_stabilizer D).mono (fixing_le.trans aut_le)).orb_subset hz)).trans coords.1
    refine (card_le_card fun b hb => mem_filter.2 ⟨mem_univ _, fun a ha => ?_⟩).trans (coords.2 z hz)
    obtain ⟨j, hj, rfl⟩ := mem_orb.1 hb
    exact (congrArg (c · _) ((mem_fixing.1 hj).2 a ha)).symm.trans (hj.1.2.2 (a, z) (mem_product.2 ⟨ha, mem_univ z⟩))
  · have maps : g' • around c k v = around c' k v' := eq ▸ smul_around iso v
    exact (mul_smul ..).trans (inv_smul_eq_iff.2 (maps.trans (rows g' maps).symm))

end GraphIsomorphism
