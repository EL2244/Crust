import BlockCiphers.SumsOfProducts.Pads.SplittingOverSetSystems
import ThreeXors.Pads.Tree.TruncatedTree

/-! A pseudorandom array of tables that splits at every non-leaf node gives pads, with the tree cut off at any depth
(`Splits.holds`). Each inner node has its own key, and its remainder is absorbed by deeper nodes and a uniform mask,
so the masked sum of all products looks uniform in `Bl D`. -/

open scoped Classical

noncomputable section

namespace Pke.Keys.System

variable {Nd : Type} {C : Codes} {X : Type} [Fintype Nd] [Fintype X] [DecidableEq X] (σ : System Nd C X)

variable {σ} {J A₀ B₀ : Type} [Fintype J] [Fintype A₀] [Fintype B₀] {e lam idx size s : ℕ} {ε : ℝ}
  {f : A₀ → B₀ → (Fin lam → F2) → Table X}

theorem Splits.holds (h : σ.Splits J f size) (he : e ≤ σ.last) (hA : 2 ^ idx ≤ Fintype.card A₀)
    (hB : 2 ^ idx ≤ Fintype.card B₀) (hf : Pseudorandom s ε fun k (i : A₀ × B₀) => f i.1 i.2 k) :
    (σ.padTree J e lam).Holds idx (Fintype.card (σ.Inner e × J) * (2 ^ idx * size)) s
      (Fintype.card (σ.Inner e) * ε) := by
  classical
  intro D S A B _ _ cardA cardB
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le (cardA.trans hA)
  obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le (cardB.trans hB)
  choose P Q split using fun o : σ.Inner e => h o (o.2.trans_le he) D fun j => S (o, j)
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
  let M := (σ.padTree J e lam).mask D
  have next (o : σ.Inner e) : (⨆ (ν : Nd) (_ : σ.depth ν = σ.depth o + 1), Bl (D ∪ σ.path ν)) ≤
      M ⊔ ⨆ (o' : σ.Inner e) (_ : σ.depth o < σ.depth o'), Bl (D ∪ σ.path o') := iSup₂_le fun ν hν => by
    by_cases hνe : σ.depth ν < e
    · exact le_sup_of_le_right (le_iSup₂_of_le ⟨ν, hνe⟩ (hν ▸ Nat.lt_succ_self _) le_rfl)
    · exact le_sup_of_le_left (le_iSup_of_le ⟨ν, by have := o.2; omega⟩ le_rfl)
  have all : (M ⊔ ⨆ o : σ.Inner e, Bl (D ∪ σ.path o)) = Bl D := by
    refine le_antisymm (sup_le (iSup_le fun _ => Bl_antitone Finset.subset_union_left)
      (iSup_le fun _ => Bl_antitone Finset.subset_union_left)) ?_
    have root : Bl D ≤ Bl (D ∪ σ.path σ.root) := by rw [σ.path_root, Finset.union_empty]
    rcases e.eq_zero_or_pos with rfl | pos
    · exact le_sup_of_le_left (le_iSup_of_le ⟨σ.root, σ.depth_root⟩ root)
    · exact le_sup_of_le_right (le_iSup_of_le ⟨σ.root, σ.depth_root.trans_lt pos⟩ root)
  have main := indist_unifOn_of_triangular (M := .pi Set.univ fun _ : A × B => M) (fun o : σ.Inner e => σ.depth o)
    (R := fun o k i => ∑ j, P o j (r i.1) k * Q o j (c i.2) k)
    (fun o => indist_unifOn_Bl (hf.restrict (r.prodMap c).injective) (D ∪ σ.path o)) fun o k => by
      simp only [← pi_iSup, ← pi_sup]
      exact fun i _ => next o (by simpa [CharTwo.sub_eq_add, add_comm] using (split o).rest_mem (r i.1) (c i.2) k)
  have keys : law key = unif _ := law_bijective
    ((Equiv.arrowCongr at'.symm (.refl F2)).trans (Equiv.curry ..)).bijective
  rw [← pi_iSup, ← pi_sup, law_prod, ← keys, law_bind] at main
  simp only [all] at main
  rw [unifOn_pi, law_prod]
  convert main using 3 with k
  refine (law_comp_congr (unifOn_pi fun _ : A × B => M) fun u i => u i + ∑ y : σ.Inner e × J,
    P y.1 y.2 (r i.1) (key k y.1) * Q y.1 y.2 (c i.2) (key k y.1)).trans (law_congr fun u => funext fun i => ?_)
  simp [Fintype.sum_prod_type]

end Pke.Keys.System
