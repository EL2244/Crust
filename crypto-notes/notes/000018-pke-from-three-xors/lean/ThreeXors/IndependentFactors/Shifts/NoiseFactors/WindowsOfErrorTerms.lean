import ThreeXors.IndependentFactors.Shifts.NoiseFactors.InclusionsForNoiseSystem

/-! # The windows of an unknown term

Lemma 25.8: the box and the name of an unknown term have the same noise factor, and the set D of the name lies in the
windows of both the known table and the box. The last theorem is the fact (∗) in the proof of Lemma 25.14. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Noise Finset

variable {Nd : Type} {C : Codes} {X : Type} [Fintype X] [DecidableEq X]

namespace Lane.Data
open Classical

variable [Fintype Nd] {w : World Nd C X} {N : Sys w} {D : Data N} {S : Keys.Sub X}

/-- The tail of an edge has the factor content and the helper tag of the site of the edge. -/
theorem next_spot {σ σ' : D.Site} {e} (h : (D.geo S).next σ e = some σ') : σ'.1.c = σ.1.c ∧ σ'.1.t = σ.1.t :=
  let ⟨_, _, e⟩ := next_eq_some h
  ⟨(congrArg Spot.c e :), (congrArg Spot.t e :)⟩

omit [Fintype Nd] in
theorem contentWindow_subset_spotWin (σ : D.Spot) : N.contentWindow σ.c.1 ⊆ D.spotWin σ := subset_union_left

/-- The set of the factor content at the tail of an edge name lies in both windows of that name. -/
theorem contentWindow_next_subset {v : (D.geo S).Pair} {σ} (h : (D.geo S).next v.1 v.2 = some σ)
    (lam : Cores w D.J) (a) :
    N.contentWindow σ.1.c.1 ⊆ N.helperWindow (helperIndexOf N (D.helperNameOf (.inl v)) lam) a :=
  (next_spot h).1 ▸ Sys.contentWindow_subset_helperWindow (helperIndexOf N (D.helperNameOf (.inl v)) lam) a

/-- The window w₁ of an edge name lies in the window of the site at its tail. -/
theorem helperWindow_subset_next {v : (D.geo S).Pair} {σ} (h : (D.geo S).next v.1 v.2 = some σ) (lam : Cores w D.J) :
    N.helperWindow (helperIndexOf N (D.helperNameOf (.inl v)) lam) true ⊆ D.spotWin σ.1 := by
  rw [spotWin, (next_spot h).1, (next_spot h).2]
  exact union_subset_union_right inter_subset_right

/-- The set D of the name lies in the window of the known table, in each of the seven rows. -/
theorem carrier_subset_debtWin (d : (D.geo S).Debt) : (D.geo S).carrier (Geo.target d) ⊆ Geo.debtWin d := by
  rcases d with ⟨_ | _ | _ | ⟨v, lam, _, σ, h⟩, e⟩ | ⟨v, lam⟩ | ⟨v, lam, d, i, _, h⟩ | _
  · exact contentWindow_subset_spotWin _
  · exact contentWindow_subset_spotWin _
  · exact contentWindow_subset_spotWin _
  · exact subset_inter (contentWindow_next_subset h lam true) (contentWindow_subset_spotWin _)
  · exact Sys.contentWindow_subset_helperWindow (helperIndexOf N (D.helperNameOf (.inl v)) lam) false
  · exact (Sys.contentWindow_subset ((D.geo S).optCont v lam d h).2).trans
      (inter_subset_right.trans (Sys.optionSet_optOf_subset _))
  · exact subset_univ _

/-- The set D of the name lies in the window of the box, in each of the seven rows. -/
theorem carrier_subset_cellWin (d : (D.geo S).Debt) :
    (D.geo S).carrier (Geo.target d) ⊆ (D.geo S).cellWin ((D.geo S).debts.cell d) := by
  rcases d with ⟨⟨ρ, d, h⟩ | ⟨u, lam, d, h⟩ | ⟨u, _, lam, a⟩ | ⟨v, _, lam, σ, h⟩, e⟩ | ⟨v, _, lam⟩ |
    ⟨v, lam, d, i, _, h⟩ | _
  · exact (Sys.contentWindow_subset ((D.geo S).siteRoot ρ d h).1.c.2).trans inter_subset_left
  · exact (Sys.contentWindow_subset ((D.geo S).siteLeg u lam d h).1.c.2).trans inter_subset_left
  · exact Sys.contentWindow_subset_helperWindow (D.inputHelperIndex u lam) _
  · exact contentWindow_next_subset h lam false
  · exact Sys.contentWindow_subset_helperWindow (helperIndexOf N (D.helperNameOf (.inl v)) lam) true
  · exact (Sys.contentWindow_subset ((D.geo S).optCont v lam d h).2).trans inter_subset_left
  · exact subset_rfl

/-- The box and the name of an unknown term have the same noise factor. -/
theorem cellLane_cell (d : (D.geo S).Debt) :
    (D.geo S).cellLane ((D.geo S).debts.cell d) = (D.geo S).lane (Geo.target d) := by
  rcases d with ⟨_ | _ | _ | ⟨v, lam, _, σ, h⟩, e⟩ | _ | _ | _
  case inl.tail => exact congrArg contLane (next_spot h).1.symm
  all_goals rfl

variable {ω : C.Label}

omit [Fintype Nd] in
/-- The set of the helper tag of a site is (1, 4)-anchored (Definition 24.38) under every label `ω` that matches the
input helper of its sort and has the sign of the tag in the code of that helper. -/
theorem tagSet_anchored (σ : D.Site) (seated : w.ground.MatchesHelper N.me (σ.1.c.1.lane.sort N.me, false) ω)
    (fits : (Signs.const σ.1.t.form.sign).Fits ((w.codes.high N.me (σ.1.c.1.lane.sort N.me, false)).region none) ω) :
    w.ground.Holds N.me (σ.1.c.1.lane.sort N.me) ω 1 4 (N.tagSet σ.1.c.1.lane true σ.1.t) :=
  Ground.IsHTag.holds σ.2.tag (Lane.avoids_sort _ _ _) seated fun _ => fits

end Lane.Data

end Pke.IndependentFactors
