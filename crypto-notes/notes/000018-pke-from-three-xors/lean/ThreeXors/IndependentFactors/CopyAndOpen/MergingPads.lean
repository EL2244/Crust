import ThreeXors.IndependentFactors.CopyAndOpen.AffineMapsAndPosts
import ThreeXors.IndependentFactors.Share.SumsOverClasses
import ThreeXors.ThinTables.Tables.ScalingAndMixing

/-! # Merged pads

Lemma 21.7, which is the simplest form of the tool Open. A sum of independent pads is a single product (Σ P)(Σ Q), up to
the masks of the pads and the cross terms. Each product P Q is cut along the union of two sets. One is its own, and
makes the cross terms thin. The other is common to all, so that the merged factors still respect a cut. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys

variable {X I : Type} [DecidableEq X]

/-- The sets of **Lemma 21.7.** Pad `i` has the window `α i`, which contains `D`. Its product `y` is cut along
`H ∪ G i y`, where the sets `G i y` lie in a set `E` that is disjoint from the common cut `H`. -/
structure Merge (T : PadTree X) (I : Type) : Type where
  D : Finset X
  α : I → Finset X
  (H E : Finset X)
  G : I → T.Node → Finset X
  D_subset : ∀ i, D ⊆ α i
  G_subset : ∀ i y, G i y ⊆ E
  disjoint : Disjoint H E

namespace Merge
variable {T : PadTree X} (m : Merge T I)

/-- The space of the remainder, which consists of the masks of the pads and the cross terms between different
products. -/
def free : Keys.Sub X :=
  T.mask m.D ⊔ ⨆ (x : I × T.Node) (x' : I × T.Node) (_ : x ≠ x'),
    Bl (m.D ∪ T.lam x.2 ∩ T.lam x'.2 ∩ (m.G x'.1 x'.2 \ m.G x.1 x.2))

variable [Fintype X] [Fintype I]

/-- The conclusion of Lemma 21.7. The pads `z` look jointly uniform, and their sum is (Σ `p`)(Σ `q`) plus the remainder
`free`. -/
structure Maps (s : ℕ) (ε : ℝ) : Type 1 where
  Key : Type
  [finite : Finite Key] [nonempty : Nonempty Key]
  z : Key → I → Table X
  /-- The left factors and the right factors of the product `y`, each summed over all the pads. -/
  (p q : Key → T.Node → Table X)
  free : Key → Table X
  z_mem : ∀ k i, z k i ∈ Bl (m.α i)
  p_mem : ∀ k y, p k y ∈ Bl (m.D ∪ T.lam y \ (m.H ∪ m.E))
  q_mem : ∀ k y, q k y ∈ Bl (m.D ∪ T.lam y ∩ m.H)
  sum_q_mem : ∀ k, ∑ y, q k y ∈ ⨆ i, Bl (m.α i)
  free_mem : ∀ k, free k ∈ m.free
  sum_z : ∀ k, ∑ i, z k i = free k + (∑ y, p k y) * ∑ y, q k y
  hides : law z ≈[s, ε] unifIn fun i => Bl (m.α i)

attribute [instance] Maps.finite Maps.nonempty

/-- **Lemma 21.7.** Take a single pad for each index and add up the left factors and the right factors. Each pad costs
one hybrid. -/
theorem nonempty_maps {idx size s N : ℕ} {ε : ℝ} (pad : T.Holds idx size s ε) (hN : Fintype.card I ≤ N) :
    Nonempty (m.Maps s (N * ε)) := by
  classical
  -- Take a single pad for each index, cut along `H` and its own sets.
  obtain ⟨u⟩ := pad.single m.α fun i y => m.H ∪ m.G i y
  -- Any pad shows that `ε` is not negative.
  obtain ⟨u₀⟩ := pad.single (fun _ : Unit => ∅) fun _ _ => ∅
  have hε := (u₀.hides ()).nonneg
  let P (k : ∀ i, T.Key × T.mask (m.α i)) (x : I × T.Node) := u.P x.1 (k x.1).1 x.2 ()
  let Q (k : ∀ i, T.Key × T.mask (m.α i)) (x : I × T.Node) := u.Q x.1 (k x.1).1 x.2 ()
  have hP (k x) : P k x ∈ Bl (m.α x.1 ∪ T.lam x.2 \ (m.H ∪ m.G x.1 x.2)) := u.P_mem _ _ _ _
  have hQ (k x) : Q k x ∈ Bl (m.α x.1 ∪ T.lam x.2 ∩ (m.H ∪ m.G x.1 x.2)) := u.Q_mem _ _ _ _
  refine ⟨{
    Key := ∀ i, T.Key × T.mask (m.α i)
    z k i := (k i).2 + u.diag i (k i).1 () ()
    p k y := ∑ i, P k (i, y)
    q k y := ∑ i, Q k (i, y)
    free k := ∑ i, ((k i).2 : Table X) + ∑ x, ∑ x' with x ≠ x', P k x * Q k x'
    z_mem k i := add_mem (PadTree.mask_le _ (k i).2.2) (u.diag_mem _ _ _ _)
    p_mem k y := sum_mem fun i _ => Bl.mono (hP k (i, y)) (Finset.union_subset_union (m.D_subset i)
      (Finset.sdiff_subset_sdiff le_rfl (Finset.union_subset_union_right (m.G_subset i y))))
    q_mem k y := sum_mem fun i _ => Bl.mono (hQ k (i, y)) (Finset.union_subset_union (m.D_subset i)
      (Finset.inter_subset_inter_left Finset.subset_union_left))
    sum_q_mem k := sum_mem fun y _ => sum_mem fun i _ =>
      Submodule.mem_iSup_of_mem i (Bl.mono (hQ k (i, y)) Finset.subset_union_left)
    free_mem k := add_mem (Submodule.mem_sup_left (sum_mem fun i _ => ?_))
      (Submodule.mem_sup_right (sum_mem fun x _ => sum_mem fun x' hx => ?_))
    sum_z k := ?_
    hides := ?_ }⟩
  -- The masks lie in the space of the remainder.
  · exact (iSup_mono fun f => Bl_antitone (Finset.union_subset_union_left (m.D_subset i)) : T.mask _ ≤ _) (k i).2.2
  -- So do the cross terms: a coordinate that lies in the set `G` of the right factor only is inside its cut and outside
  -- the cut of the left factor.
  · refine Submodule.mem_iSup_of_mem x (Submodule.mem_iSup_of_mem x' (Submodule.mem_iSup_of_mem
      (Finset.mem_filter.1 hx).2 (Bl.mono (Bl.mul_inter (hP k x) (hQ k x')) fun c hc => ?_)))
    have := @m.D_subset x.1 c
    have := @m.D_subset x'.1 c
    have := @m.G_subset x'.1 x'.2 c
    have := @Finset.disjoint_left.1 m.disjoint c
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hc ⊢
    tauto
  -- The merged product is the sum of the products of the pads and of the cross terms.
  · have split (x : I × T.Node) : ∑ x', P k x * Q k x' = P k x * Q k x + ∑ x' with x ≠ x', P k x * Q k x' := by
      rw [Finset.filter_ne]
      exact (Finset.add_sum_erase _ (fun x' => P k x * Q k x') (Finset.mem_univ x)).symm
    rw [← Fintype.sum_prod_type_right (P k), ← Fintype.sum_prod_type_right (Q k), Finset.sum_mul_sum]
    simp only [split, Finset.sum_add_distrib]
    rw [add_add_add_comm, Table.add_self, add_zero, Fintype.sum_prod_type]
    rfl
  -- The pads are independent, so they can be replaced one at a time.
  · refine (Indist.pi_shift (fun i => u.hides_single i) (Φ := fun w => w) fun w i =>
      IsProj.isShift (by fun_prop)).mono le_rfl ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    gcongr

end Merge

end Pke.IndependentFactors
