import ThreeXors.IndependentFactors.CopyAndOpen.SpacesOfAggregates
import ThreeXors.IndependentFactors.QuadraticGenerator.ChoiceOfWindows
import ThreeXors.IndependentFactors.Share.IntersectionsInAllRounds

/-! # The listed windows span the spaces of the setting

The reduction proves security for the spaces `words` of the setting, and the generator is defined by the windows in
`lists`. The two agree (`words_eq`), as the proof of Theorem 21.32(b) observes. -/

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors.Quad.Frame

open Pke.Keys Classical

variable {Nd J V Jx X : Type} [Fintype Nd] [Fintype J] [Fintype V] [Fintype Jx] [Fintype X] [DecidableEq X]
  {C : Codes} {b : ℕ} (Φ : Frame Nd J V Jx C b) (lam : ℕ) {σ : System Nd (template C b) X} (Λ : Levels σ)

omit [Fintype Nd] [Fintype J] [Fintype V] [Fintype Jx] [Fintype X] [DecidableEq X] in
theorem space_list {α : Type} {l : ℕ} (win : α → Finset X) (c : Naming α C.Chunk l) (p : α → Prop) (hl : l ≤ Φ.len) :
    (Φ.list win c p hl).space = ⨆ (i) (_ : p i), Bl (win i) := Listing.space_filter ..

omit [Fintype Nd] [Fintype J] [Fintype V] [Fintype Jx] [Fintype X] in
/-- The windows of the posts of an aggregate of a plan span the space of that aggregate. -/
theorem space_posts {P : Pairs X} {T : PadTree X} {Cl Ta Nm : Type} [Fintype Cl] (π : Plan P T Cl Ta Nm) {l l' : ℕ}
    (c : Naming P.A C.Chunk l) (c' : Naming P.B C.Chunk l') (hl : l ≤ Φ.len) (hl' : l' ≤ Φ.len) (t : Cl ⊕ Cl) :
    (Φ.posts π.cls c c' hl hl' t).space = π.copy.space t := by
  cases t
  exacts [(Φ.space_list ..).trans (π.space_inl _).symm, (Φ.space_list ..).trans (π.space_inr _).symm]

omit [Fintype Nd] [Fintype J] [Fintype V] [Fintype Jx] in
variable (σ) in
/-- The sets of the allowed terms span the same space as all allowed windows. -/
theorem space_terms (o : Option (Ty b × Fin 2)) : (Φ.terms σ o).space = span (Φ.Short σ o) := Listing.space_terms

/-- The listed windows of an aggregate span its space in the setting. -/
theorem space_aggregateWindows (t : Letter b) :
    (Φ.aggregateWindows lam Λ t).space = (Φ.setting lam Λ).space (Φ.letterEquiv lam Λ t) := by
  rcases t with t | (t | t) | t | t
  · exact (Φ.space_posts (Φ.along lam Λ).plan ..).trans ((Φ.along lam Λ).plan.copy.space_rename ..).symm
  · exact (Φ.space_posts (Φ.joining lam Λ).first ..).trans
      ((Φ.joining lam Λ).first.copy.space_comp_inl (Φ.joining lam Λ).second.copy t).symm
  · exact (Φ.space_posts (Φ.joining lam Λ).second ..).trans
      ((Φ.joining lam Λ).first.copy.space_comp_inr (Φ.joining lam Λ).second.copy t).symm
  · exact (Φ.space_list ..).trans ((Φ.fall lam Λ).space_fall ..).symm
  · exact Φ.space_posts (Φ.sides lam Λ) ..

/-- The space of each role in the setting is spanned by the listed windows of the role. -/
theorem words_eq (o : Option (Ty b × Fin 2)) :
    (Φ.setting lam Λ).words (o.map (Prod.map ((Equiv.refl _).sumCongr (Φ.letterEquiv lam Λ)) id)) =
      (Φ.lists lam Λ o).space := by
  rcases o with _ | ⟨(_ | a') | t, a⟩
  · exact (Φ.space_terms σ none).symm
  · refine .trans ?_ (Φ.space_list ..).symm
    exact le_antisymm (iSup₂_le fun u j => le_iSup₂_of_le (u, a, j) rfl le_rfl)
      (iSup₂_le fun ⟨u, _, j⟩ e => le_iSup₂_of_le u j (e ▸ le_rfl))
  · refine .trans ?_ (Φ.space_list ..).symm
    exact le_antisymm (iSup₂_le fun g e => iSup_le fun j => le_iSup₂_of_le (g, j) e le_rfl)
      (iSup₂_le fun x e => le_iSup₂_of_le x.1 e (le_iSup_of_le x.2 le_rfl))
  · refine .trans (ite_congr rfl (fun _ => (Φ.space_aggregateWindows lam Λ t).symm) fun _ => ?_) (apply_ite ..).symm
    rw [space_terms]
    exact congrArg (fun t => span (Φ.Short σ (some (.inr t, 1)))) (Equiv.symm_apply_apply ..)

end Pke.IndependentFactors.Quad.Frame
