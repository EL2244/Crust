import ThreeXors.IndependentFactors.CopyAndOpen.CopiesFromPads
import ThreeXors.IndependentFactors.CopyAndOpen.MergingCopiedProducts

/-! # A copy of a copy

Lemma 21.11. The desired cut cannot always be reached by one copy, so a product may pass through another cut on the way.
Copying the new products of a copy gives a copy of the old ones, and the advantages add (`Copy.Holds.comp`). -/

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Classical

variable {X : Type} [DecidableEq X]

section OfComps
variable {O Comp : Type} [Fintype O] [DecidableEq O] [Fintype Comp] (w : O → Comp → Fin 2 → Finset X)

/-- The data with the components `v` at the origins that satisfy `p`, and zero elsewhere. -/
noncomputable def Pairs.dataOn (p : O → Prop) (v : O → Comp → Fin 2 → Table X) : (Pairs.ofComps O Comp w).Data :=
  (fun i => if p i.1 then v i.1 i.2 0 else 0, fun j => if p j.1 then v j.1 j.2 1 else 0)

variable {w} {p : O → Prop} {v : O → Comp → Fin 2 → Table X} {o : O}

omit [DecidableEq X] in
/-- For `dataOn` to be valid, only the chosen origins have to be checked. -/
theorem Pairs.valid_dataOn (h : ∀ o, p o → ∀ c a, v o c a ∈ Bl (w o c a)) :
    (Pairs.ofComps O Comp w).Valid (dataOn w p v) := by
  constructor <;> intro i <;> simp only [dataOn] <;> split_ifs with e
  exacts [h _ e _ _, zero_mem _, h _ e _ _, zero_mem _]

omit [DecidableEq X] in
/-- The left factor at a chosen origin. -/
theorem Pairs.left_dataOn (h : p o) : (Pairs.ofComps O Comp w).left (dataOn w p v) o = ∑ c, v o c 0 :=
  (sum_filter_fst ..).trans (by simp [dataOn, h])

omit [DecidableEq X] in
/-- The right factor at a chosen origin. -/
theorem Pairs.right_dataOn (h : p o) : (Pairs.ofComps O Comp w).right (dataOn w p v) o = ∑ c, v o c 1 :=
  (sum_filter_fst ..).trans (by simp [dataOn, h])

omit [DecidableEq X] in
/-- A sum of tables with the right windows of an origin lies in the space of its right factor. -/
theorem Pairs.sum_mem_rightSpace {v : Comp → Table X} (h : ∀ c, v c ∈ Bl (w o c 1)) :
    ∑ c, v c ∈ (Pairs.ofComps O Comp w).rightSpace o :=
  sum_mem fun c _ => Submodule.mem_iSup_of_mem (o, c) (Submodule.mem_iSup_of_mem rfl (h c))

end OfComps

omit [DecidableEq X] in
/-- **Lemma 21.11.** The second copy takes the new factors of the first as its data. They depend only on the first key,
and for each value of that key the second posts look uniform. -/
theorem Copy.Holds.comp [Fintype X] {P : Pairs X} {σ : Copy P} {w : P.O → σ.Comp → Fin 2 → Finset X}
    {σ' : Copy (.ofComps P.O σ.Comp w)} {s : ℕ} {ε δ : ℝ} (h : σ.Holds s ε) (h' : σ'.Holds s δ)
    (hw : ∀ o c a, w o c a ⊆ σ.out o c a) : (σ.comp σ').Holds s (ε + δ) := by
  obtain ⟨⟨μ⟩, ⟨μ'⟩⟩ := And.intro h h'
  -- The new factors of the first copy are valid data for the second.
  let data (o) (k : μ.Key o) := Pairs.dataOn w (· = o) fun _ => μ.out o k
  have valid (o k) : (Pairs.ofComps P.O σ.Comp w).Valid (data o k) :=
    Pairs.valid_dataOn (by rintro _ rfl c a; exact Bl.mono (μ.out_mem _ k c a) (hw _ c a))
  have right (o k) := Pairs.sum_mem_rightSpace fun c => Bl.mono (μ.out_mem o k c 1) (hw o c 1)
  -- A posting splits into one for each copy.
  have inl : TableAffine X fun (po : (σ.comp σ').Posts) o i => po o (.inl i) :=
    .pi fun o => .pi fun i => (TableAffine.id.apply o).apply _
  have inr : TableAffine X fun (po : (σ.comp σ').Posts) o i => po o (.inr i) :=
    .pi fun o => .pi fun i => (TableAffine.id.apply o).apply _
  -- The posts of the second copy depend only on the two keys, so they count as masks without a payload.
  refine ⟨{
    Key o := μ.Key o × μ'.Key o
    pad o k := Sum.elim (μ.pad o k.1) (μ'.post o k.2 (data o k.1))
    out o k := μ'.out o k.2
    rest o k b po := μ.rest o k.1 b (fun o i => po o (.inl i)) +
      μ'.rest o k.2 (∑ c, μ.out o k.1 c 1) fun o i => po o (.inr i)
    cof o k b := Sum.elim (μ.cof o k.1 b) (μ'.cof o k.2 (∑ c, μ.out o k.1 c 1))
    pad_mem o k := by rintro (i | j); exacts [μ.pad_mem o _ i, μ'.post_mem o _ (valid o _) j]
    out_mem o k := μ'.out_mem o _
    rest_mem o k b hb po hpo := Submodule.add_mem_sup (μ.rest_mem o _ b hb _ fun o i => hpo o (.inl i))
      (μ'.rest_mem o _ _ (right o _) _ fun o i => hpo o (.inr i))
    cof_mem o k b hb := by rintro (l | l); exacts [μ.cof_mem o _ b hb l, μ'.cof_mem o _ _ (right o _) l]
    rest_posts o k b := ((μ.rest_posts ..).comp inl).add ((μ'.rest_posts ..).comp inr)
    rest_right o k po := (μ.rest_right ..).add (.const _)
    cof_right o k := .pi (by rintro (l | l); exacts [(μ.cof_right o k.1).apply l, .const _])
    identity o k d po h := ?_
    hides o := indist_unifIn_sum (V := fun i => Bl ((σ.comp σ').win o i)) (f := μ.pad o)
      (g := fun k k' => μ'.post o k' (data o k)) (μ.hides o) fun k => μ'.post_hides o (valid o k) }⟩
  -- Add the identities of the two copies.
  have first := μ.identity o k.1 d (fun o i => po o (.inl i)) fun i => h (.inl i)
  have second := μ'.identity o k.2 (data o k.1) (fun o i => po o (.inr i)) fun i => (h (.inr i)).trans (add_zero _)
  rw [Pairs.left_dataOn (p := (· = o)) rfl, Pairs.right_dataOn (p := (· = o)) rfl] at second
  have total (l) : (σ.comp σ').total po l =
      l.elim (σ.total fun o i => po o (.inl i)) (σ'.total fun o i => po o (.inr i)) := by
    cases l <;> refine Finset.sum_congr rfl fun o _ => ?_ <;> rw [Finset.sum_filter, Finset.sum_filter] <;>
      exact (Fintype.sum_sum_type _).trans (by simp [Copy.comp])
  refine .trans ?_ (congrArg _ (Fintype.sum_sum_type _).symm)
  simp only [total, Sum.elim_inl, Sum.elim_inr]
  rw [first, second]
  abel

section Join
variable {P : Pairs X} {T : PadTree X} {Cl Cl' Ta Ta' Nm Nm' : Type} [Fintype Cl] [Fintype Cl']

/-- The new products of the copy of a plan, as a family to be copied again. Their windows keep the primary sets and
forget the origin names. -/
abbrev Plan.next (π : Plan P T Cl Ta Nm) : Pairs X :=
  .ofComps P.O (T.Node × T.Node) fun o => pairWin T (π.D o) ((π.target o).side (π.ta o))

/-- The copy of the plan `π`, followed by the copy of the plan `π'`. -/
noncomputable def Plan.join (π : Plan P T Cl Ta Nm) (π' : Plan π.next T Cl' Ta' Nm') : Copy P :=
  π.copy.comp π'.copy

/-- There are no more pairs with a given first entry than there are second entries. This bounds the components of one
origin. -/
theorem card_fiber_fst {O Comp : Type} [Fintype O] [DecidableEq O] [Fintype Comp] (o : O)
    [Fintype {i : O × Comp // i.1 = o}] : Fintype.card {i : O × Comp // i.1 = o} ≤ Fintype.card Comp :=
  Fintype.card_le_of_injective (·.1.2) fun i j e => Subtype.ext (Prod.ext (i.2.trans j.2.symm) e)

/-- Pads realize two copies in a row. -/
theorem Plan.join_holds [Fintype X] (π : Plan P T Cl Ta Nm) (π' : Plan π.next T Cl' Ta' Nm') {idx size s N : ℕ}
    {ε : ℝ} (pad : T.Holds idx size s ε) (hA : ∀ o, Fintype.card {i // P.orgA i = o} ≤ N)
    (hB : ∀ o, Fintype.card {j // P.orgB j = o} ≤ N) :
    (π.join π').Holds s (2 * N * ε + 2 * Fintype.card (T.Node × T.Node) * ε) :=
  (π.holds pad hA hB).comp (π'.holds pad (fun o => card_fiber_fst o) fun o => card_fiber_fst o)
    fun _ => pairWin_mono subset_rfl (Target.side_subset_marked _ _ _)

end Join

end Pke.IndependentFactors
