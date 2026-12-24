import ThreeXors.Background.Library
import ThreeXors.Compression.Encoding.NoiseSystemRequirements
import ThreeXors.Pads.Tree.SplittingCondition
import ThreeXors.Pads.Tree.TruncatedTree

/-! # Pads from splittings at all nodes

If every inner node of the tree has, for any prescribed cuts, a pseudorandom array that splits into products plus
leftovers, then the tree cut off at any depth has pads (`padTree_holds_of_isSplit`, a form of Lemma 18.12). -/

open scoped Classical

noncomputable section
namespace Pke.Keys.Fix
open Finset

/-- Bounds the sizes of disjoint sets, weighted as in the hypothesis of Theorem 18.17, by the size of a set `R` that
contains them all. -/
theorem card_add_mul_sum_le {X ι : Type} [DecidableEq X] {Y R : Finset X} {G : ι → Finset X} {I : Finset ι}
    {g : ℕ} (hg : 0 < g) (hY : ∀ i, Disjoint Y (G i)) (hG : Pairwise fun i i' => Disjoint (G i) (G i')) (hYR : Y ⊆ R)
    (hGR : ∀ i ∈ I, G i ⊆ R) : #Y + g * ∑ i ∈ I, #(G i) ≤ g * #R :=
  calc _ ≤ g * (#Y + ∑ i ∈ I, #(G i)) := by
        rw [mul_add]
        exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hg) _
    _ = g * #(Y ∪ I.biUnion G) := by
        rw [card_union_of_disjoint (disjoint_biUnion_right _ _ _ |>.2 fun i _ => hY i),
          card_biUnion fun i _ i' _ e => hG e]
    _ ≤ g * #R := Nat.mul_le_mul_left _ (card_le_card (union_subset hYR (biUnion_subset.2 hGR)))

open System in
/-- A form of Lemma 18.12, proved by a hybrid argument that climbs the tree. The mask absorbs the leftovers of the
deepest inner nodes, so their products can be replaced by their pseudorandom arrays, and then by uniform ones. These
absorb the leftovers one level up. Each inner node adds `ε` to the advantage. -/
theorem padTree_holds_of_isSplit {Nd : Type} {C : Codes} {X : Type} [Fintype Nd] [Fintype X] [DecidableEq X]
    {σ : System Nd C X} {J A₀ B₀ : Type} [Fintype J] [Fintype A₀] [Fintype B₀] {e lam idx size s : ℕ} {ε : ℝ}
    (h : ∀ ν, σ.depth ν < σ.last → ∀ (D : Finset X) (S : J → Finset X),
      ∃ (f : A₀ → B₀ → (Fin lam → F2) → Table X) (P : _) (Q : _),
        Pseudorandom s ε (fun k (i : A₀ × B₀) => f i.1 i.2 k) ∧ σ.IsSplit f size ν D S P Q)
    (he : e ≤ σ.last) (hA : 2 ^ idx ≤ Fintype.card A₀) (hB : 2 ^ idx ≤ Fintype.card B₀) :
    (σ.padTree J e lam).Holds idx (Fintype.card (σ.Inner e × J) * (2 ^ idx * size)) s
      (Fintype.card (σ.Inner e) * ε) := by
  classical
  intro D S A B _ _ cardA cardB
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le (cardA.trans hA)
  obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le (cardB.trans hB)
  -- Split the array of every inner node. The key of the pad lists the keys of all these nodes.
  choose f P Q hf split using fun o : σ.Inner e => h o (o.2.trans_le he) D fun j => S (o, j)
  let at' : σ.Inner e × Fin lam ≃ Fin (Fintype.card (σ.Inner e) * lam) :=
    ((Fintype.equivFin _).prodCongr (.refl _)).trans finProdFinEquiv
  let key (k : (σ.padTree J e lam).Key) (o : σ.Inner e) (i : Fin lam) : F2 := k (at' (o, i))
  have circ {A A₀ : Type} [Fintype A] (cardA : Fintype.card A ≤ 2 ^ idx) (r : A → A₀)
      {P : σ.Inner e → J → A₀ → (Fin lam → F2) → Table X} (hP : ∀ o j a, HasCirc (P o j a) size) :
      HasCirc (fun k (y : σ.Inner e × J) a => P y.1 y.2 (r a) (key k y.1))
        (Fintype.card (σ.Inner e × J) * (2 ^ idx * size)) :=
    .pi_const fun y => (HasCirc.pi_const fun a => (hP ..).comp_proj (by fun_prop)).mono (by gcongr)
  refine ⟨fun k y a => P y.1 y.2 (r a) (key k y.1), fun k y b => Q y.1 y.2 (c b) (key k y.1),
    fun k y a => (split y.1).left_mem y.2 _ _, fun k y b => (split y.1).right_mem y.2 _ _,
    circ cardA r fun o => (split o).left_circ, circ cardB c fun o => (split o).right_circ, ?_⟩
  -- The leftovers of a node are absorbed by the mask or by the uniform tables of deeper nodes.
  let M := (σ.padTree J e lam).mask D
  have next (o : σ.Inner e) : (⨆ (ν : Nd) (_ : σ.depth ν = σ.depth o + 1), Bl (D ∪ σ.path ν)) ≤
      M ⊔ ⨆ (o' : σ.Inner e) (_ : σ.depth o < σ.depth o'), Bl (D ∪ σ.path o') := iSup₂_le fun ν hν => by
    by_cases hνe : σ.depth ν < e
    · exact le_sup_of_le_right (le_iSup₂_of_le ⟨ν, hνe⟩ (hν ▸ Nat.lt_succ_self _) le_rfl)
    · exact le_sup_of_le_left (le_iSup_of_le ⟨ν, by have := o.2; omega⟩ le_rfl)
  -- The path of the root is empty, so together these spaces make up all the tables blind to D.
  have all : (M ⊔ ⨆ o : σ.Inner e, Bl (D ∪ σ.path o)) = Bl D := by
    refine le_antisymm (sup_le (iSup_le fun _ => Bl_antitone Finset.subset_union_left)
      (iSup_le fun _ => Bl_antitone Finset.subset_union_left)) ?_
    have root : Bl D ≤ Bl (D ∪ σ.path σ.root) := by rw [σ.path_root, Finset.union_empty]
    rcases e.eq_zero_or_pos with rfl | pos
    · exact le_sup_of_le_left (le_iSup_of_le ⟨σ.root, σ.depth_root⟩ root)
    · exact le_sup_of_le_right (le_iSup_of_le ⟨σ.root, σ.depth_root.trans_lt pos⟩ root)
  -- The hybrid argument is triangular replacement (Lemma 12.23), with the depth as rank.
  have main := indist_unifOn_of_triangular (M := .pi Set.univ fun _ : A × B => M) (fun o : σ.Inner e => σ.depth o)
    (R := fun o k i => ∑ j, P o j (r i.1) k * Q o j (c i.2) k)
    (fun o => indist_unifOn_Bl ((hf o).restrict (r.prodMap c).injective) (D ∪ σ.path o)) fun o k => by
      simp only [← pi_iSup, ← pi_sup]
      exact fun i _ => next o (by simpa [CharTwo.sub_eq_add, add_comm] using (split o).rest_mem (r i.1) (c i.2) k)
  -- A uniform key of the pad consists of independent uniform keys for the nodes.
  have keys : law key = unif _ := law_bijective
    ((Equiv.arrowCongr at'.symm (.refl F2)).trans (Equiv.curry ..)).bijective
  rw [← pi_iSup, ← pi_sup, law_prod, ← keys, law_bind] at main
  simp only [all] at main
  rw [unifOn_pi, law_prod]
  convert main using 3 with k
  refine (law_comp_congr (unifOn_pi fun _ : A × B => M) fun u i => u i + ∑ y : σ.Inner e × J,
    P y.1 y.2 (r i.1) (key k y.1) * Q y.1 y.2 (c i.2) (key k y.1)).trans (law_congr fun u => funext fun i => ?_)
  simp [Fintype.sum_prod_type]

end Pke.Keys.Fix
