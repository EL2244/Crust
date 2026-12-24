import ThreeXors.Compression.NoiseSpaces.SetsContainingBaseTerms
import ThreeXors.IndependentFactors.Shifts.NoiseFactors.ProgramsAndSites
import ThreeXors.IndependentFactors.Shifts.NoiseFactors.TablesFromSeeds
import ThreeXors.IndependentFactors.Shifts.NoiseFactors.ToolsFromCodes

/-! # The abstract conditions hold for a noise design

Lemma 25.6(a) and (d) to (f). The index sets and windows of a noise design with factor data satisfy `Geo.Good`
(`geo_good`), and the spaces of the revealed tables are the spaces L, C, H and Q of the design. If the wires are
evaluated and carry the selected candidates, then the branching programs are evaluated too (`runs`). -/

noncomputable section

namespace Pke.IndependentFactors.Lane.Data

open Pke.Keys Noise Classical

variable {Nd : Type} {C : Codes} {X : Type} [Fintype Nd] [Fintype X] [DecidableEq X] {w : World Nd C X} {N : Sys w}
  (D : Data N)

/-- The space S of Section 25: the sum of the spaces of tables blind to an output grid of the other sheet. -/
noncomputable abbrev outputs (N : Sys w) : Keys.Sub X := ⨆ (φ) (_ : w.ground.Terminal (!N.me) φ), Bl (w.real φ)

omit [Fintype Nd] in
/-- Every name stands for a helper name of the design. -/
theorem isHName_helperNameOf (num : D.Numbered) (n) : N.IsHName (D.helperNameOf n) :=
  match n with
  | .inl (σ, e) => ⟨σ.1.c.2, σ.2.tag, num.lt (σ.1.ρ, σ.1.x, e) σ.2.vertex⟩
  | .inr u => D.isHName_inputHelperName u

omit [Fintype Nd] in
/-- Lemma 25.6(a): different names stand for different helper names. -/
theorem helperNameOf_injective (num : D.Numbered) : D.helperNameOf.Injective := by
  rintro (⟨⟨⟨ρ, x, ⟨c, _⟩, t⟩, h⟩, e⟩ | ⟨⟨c, _⟩, i⟩) (⟨⟨⟨ρ', x', ⟨c', _⟩, t'⟩, h'⟩, e'⟩ | ⟨⟨c', _⟩, i'⟩) eq <;>
    simp only [helperNameOf, inputHelperName, HName.mk.injEq, reduceCtorEq, false_and, and_false, true_and] at eq
  · obtain ⟨rfl, rfl, eq⟩ := eq
    cases num.inj (x₁ := (ρ, x, e)) h.vertex (x₂ := (ρ', x', e')) h'.vertex eq
    rfl
  · obtain ⟨rfl, eq⟩ := eq
    cases D.inp_inj eq
    rfl

section Names
variable {D} {S : Keys.Sub X}

/-- A name has the noise factor of its helper name. -/
theorem lane_helperNameOf (n : (D.geo S).Name) :
    (D.helperNameOf n).lane = (((D.geo S).lane n).1.1, ((D.geo S).lane n).2) := by
  cases n <;> rfl

/-- A name has the mode of its helper name. -/
theorem kind_helperNameOf (n : (D.geo S).Name) : (D.helperNameOf n).e = (D.geo S).kind n := by
  cases n <;> rfl

/-- A name has the helper of its helper name. -/
theorem frame_helperNameOf (n : (D.geo S).Name) : (D.helperNameOf n).frame N.me = (D.geo S).nameFrame n := by
  cases n <;> rfl

/-- The base space at a name is that of the noise factor of its helper name. -/
theorem baseSpace_helperNameOf (n : (D.geo S).Name) :
    (D.geo S).B ((D.geo S).lane n) = N.space (.B (D.helperNameOf n).lane) := by
  cases n <;> rfl

/-- The site at the tail of an edge differs from the site of the edge only in its stack. -/
theorem next_eq_some {σ σ' : D.Site} {e} (h : (D.geo S).next σ e = some σ') :
    ∃ y, (D.heads σ.1.ρ).next σ.1.x e = some y ∧ σ'.1 = { σ.1 with x := y } := by
  simp only [Option.pmap_eq_some_iff] at h
  obtain ⟨y, hy, -, rfl⟩ := h
  exact ⟨y, hy, rfl⟩

end Names

omit [Fintype Nd] in
/-- The base space absorbs the product of tables on opposite sides of two different helper names with the same
helper. -/
private theorem mul_cross {v v' : HelperIndex w.p Nd C} (h : N.IsHelperIndex v) (h' : N.IsHelperIndex v')
    (ne : v'.toHName ≠ v.toHName) (e : v'.frame N.me = v.frame N.me) :
    Bl (N.helperWindow v' false ∩ N.helperWindow v true) ≤ N.space (.B v.lane) :=
  (Sys.hasBase_cross h h' ne (Prod.mk.inj (Option.some.inj e)).2).Bl_le

omit [Fintype Nd] in
/-- The base space absorbs the products of S with side 1 of a helper index. -/
private theorem outputs_mul {v : HelperIndex w.p Nd C} (h : N.IsHelperIndex v) :
    outputs N * Bl (N.helperWindow v true) ≤ N.space (.B v.lane) := by
  simp only [outputs, Submodule.iSup_mul]
  exact iSup₂_le fun φ hφ => Bl_mul_le.trans (Sys.hasBase_final h hφ).Bl_le

/-- The conditions that involve no gadget hold for a noise design. Those on spaces are Lemma 25.6(d) and (e). -/
theorem geo_good (num : D.Numbered) : (D.geo (outputs N)).Good := by
  have cell (n) (lam : Cores w D.J) := isHelperIndex_helperIndexOf (D.isHName_helperNameOf num n) lam
  refine ⟨fun σ e σ' h => ?_, fun σ e σ' h => ?_, fun σ e σ' h => ?_, fun _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun v lam => Finset.union_subset_union_right Finset.inter_subset_right,
    fun n n' lam lam' ne e => ?_, fun n lam => ?_, fun l e => ?_, fun n lam => ?_, fun n lam l e h => ?_⟩
  -- a tail has the content and the window of its site, and a smaller rank
  · obtain ⟨y, -, eq⟩ := next_eq_some h
    exact (congrArg Spot.c eq :)
  · obtain ⟨y, -, eq⟩ := next_eq_some h
    exact (congrArg D.spotWin eq).ge
  · obtain ⟨y, hy, eq⟩ := next_eq_some h
    exact (congrArg (fun σ : D.Spot => rank D.L σ.x) eq).trans_lt (Head.rank_next σ.2.vertex hy)
  -- side 0 of one name times side 1 of another
  · rw [baseSpace_helperNameOf]
    exact mul_cross (cell n lam) (cell n' lam') ((D.helperNameOf_injective num).ne ne.symm)
      ((frame_helperNameOf n').trans (e.trans (frame_helperNameOf n).symm))
  -- S times side 1 of a name, and of an unassigned helper name
  · rw [baseSpace_helperNameOf]
    exact outputs_mul (cell n lam)
  · simp only [Submodule.mul_iSup]
    exact iSup₂_le fun v hv => (outputs_mul hv.1).trans_eq (congrArg (fun l => N.space (.B l)) hv.2.1)
  -- a name and an unassigned helper name are different helper names, in either order
  · rw [baseSpace_helperNameOf]
    simp only [Submodule.iSup_mul]
    exact iSup₂_le fun v hv => Bl_mul_le.trans
      (mul_cross (cell n lam) hv.1 (fun e => hv.2.2 ⟨n, e.symm⟩) (hv.2.1.trans (frame_helperNameOf n).symm))
  · simp only [Submodule.mul_iSup]
    refine iSup₂_le fun v hv => Bl_mul_le.trans ((mul_cross hv.1 (cell n lam) (fun e => hv.2.2.2 ⟨n, e⟩)
      ((frame_helperNameOf n).trans (h.trans ?_))).trans_eq (congrArg (fun l => N.space (.B l)) hv.2.1))
    rw [HName.frame, HName.helper, hv.2.1, hv.2.2.1]

omit [Fintype Nd] in
/-- Node pairs suffice: the window of any helper index contains that of a node pair with the same helper name. -/
theorem exists_nodePair_window_subset {v : HelperIndex w.p Nd C} (h : N.IsHelperIndex v) (a : Bool) :
    ∃ lam : Cores w D.J, N.helperWindow (helperIndexOf N v.toHName lam) a ⊆ N.helperWindow v a := by
  obtain ⟨lam, sub⟩ := exists_coreAtoms (J := D.J) D.mid_pos h.core
  have core : w.ground.coreSet (helperIndexOf N v.toHName lam).lam ⊆ w.ground.coreSet v.lam :=
    Finset.union_subset_union_right (Ground.meet_antitone sub)
  refine ⟨lam, ?_⟩
  cases a
  · exact Finset.union_subset_union_right (Finset.sdiff_subset_sdiff core Finset.Subset.rfl)
  · exact Finset.union_subset_union_right (Finset.inter_subset_inter_right (Finset.inter_subset_inter_right core))

section Spaces
variable {S : Keys.Sub X} {σ : System Nd C X} (κ : Coding (D.geo S) σ)

omit [Fintype Nd] in
private theorem lane_ext {l l' : N.chart.Lane} (h : (l.1.1, l.2) = (l'.1.1, l'.2)) : l = l' :=
  Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2

/-- The space of p_l is the space L(l) of the design. -/
theorem space_L (l) : κ.setting.space (.inr (.inl l)) = N.chart.L l := by
  refine le_antisymm
    (iSup₂_le fun d h => Sys.Bl_le_space (s := .L _) (o := .leg d.1) ⟨d.2, h ▸ rfl⟩ Finset.Subset.rfl)
    (Sys.space_le.2 ?_)
  rintro (_ | _ | _ | d | _ | _) h <;> try exact h.elim
  exact le_iSup₂_of_le (⟨d, h.1⟩ : Legs N) (lane_ext h.2) le_rfl

/-- The space of the shift ζ_l is the space C(l) of the design. -/
theorem space_C (l) : κ.setting.space (.inr (.inr (.inl l))) = N.chart.C l := by
  refine le_antisymm
    (iSup₂_le fun c h => Sys.Bl_le_space (s := .C _) (o := .cont c.1) ⟨c.2, h ▸ rfl⟩ Finset.Subset.rfl)
    (Sys.space_le.2 ?_)
  rintro (_ | _ | _ | _ | c | _) h <;> try exact h.elim
  exact le_iSup₂_of_le (⟨c, h.1⟩ : Conts N) (lane_ext h.2) le_rfl

/-- Lemma 25.6(f): the names and the unassigned helper names together fill the space H(g). -/
theorem space_H (num : D.Numbered) (g) : κ.setting.space (.inr (.inr (.inr (.inl g)))) = N.chart.H g := by
  refine le_antisymm (sup_le
    (iSup₂_le fun v h => Sys.Bl_le_space (s := .H g) (o := .helper false v) ⟨rfl, h.1, h.2.1⟩ Finset.Subset.rfl)
    (iSup₂_le fun n h => iSup_le fun lam => Sys.Bl_le_space (s := .H g) (o := .helper false _)
      ⟨rfl, isHelperIndex_helperIndexOf (D.isHName_helperNameOf num n) lam, (frame_helperNameOf n).trans h⟩
      Finset.Subset.rfl)) (Sys.space_le.2 ?_)
  rintro (_ | _ | _ | _ | _ | ⟨a, v⟩) h <;> try exact h.elim
  obtain ⟨rfl, hv, e⟩ := h
  by_cases used : v.toHName ∈ Set.range D.helperNameOf
  · obtain ⟨n, hn⟩ := used
    obtain ⟨lam, sub⟩ := D.exists_nodePair_window_subset hv false
    rw [← hn] at sub e
    exact le_sup_of_le_right
      (le_iSup₂_of_le n ((frame_helperNameOf n).symm.trans e) (le_iSup_of_le lam (Bl_antitone sub)))
  · exact le_sup_of_le_left (le_iSup₂_of_le v ⟨hv, e, used⟩ le_rfl)

/-- Lemma 25.6(f): the names and the unassigned helper names together fill the space Q(l, e). -/
theorem space_Q (num : D.Numbered) (l e) : κ.setting.space (.inr (.inr (.inr (.inr (l, e))))) = N.chart.Q l e := by
  refine le_antisymm (sup_le
    (iSup₂_le fun v h => Sys.Bl_le_space (s := .Q _ e) (o := .helper true v)
      ⟨rfl, h.1, h.2.1, h.2.2.1⟩ Finset.Subset.rfl)
    (iSup₂_le fun n h => iSup_le fun lam => Sys.Bl_le_space (s := .Q _ e) (o := .helper true _)
      ⟨rfl, isHelperIndex_helperIndexOf (D.isHName_helperNameOf num n) lam, h.1 ▸ lane_helperNameOf n,
        (kind_helperNameOf n).trans h.2⟩
      Finset.Subset.rfl)) (Sys.space_le.2 ?_)
  rintro (_ | _ | _ | _ | _ | ⟨a, v⟩) h <;> try exact h.elim
  obtain ⟨rfl, hv, hl, he⟩ := h
  by_cases used : v.toHName ∈ Set.range D.helperNameOf
  · obtain ⟨n, hn⟩ := used
    obtain ⟨lam, sub⟩ := D.exists_nodePair_window_subset hv true
    rw [← hn] at sub hl he
    rw [lane_helperNameOf (S := S)] at hl
    exact le_sup_of_le_right (le_iSup₂_of_le n ⟨lane_ext hl, (kind_helperNameOf n).symm.trans he⟩
      (le_iSup_of_le lam (Bl_antitone sub)))
  · exact le_sup_of_le_left (le_iSup₂_of_le v ⟨hv, hl, he, used⟩ le_rfl)

/-- If the wires are evaluated at `c` and the item wires carry the tables `live`, then the programs are evaluated at
`c`, with the values of the sinks and these tables as their results. -/
theorem runs {c coef val} (h : D.W.Runs c coef val) {C₀ : D.Root → Table X} (hC : ∀ ρ, C₀ ρ ∈ Bl (w.real (D.out ρ)))
    {live : κ.setting.Live} (item : ∀ u lam a, val (D.item u lam a) = live u lam a) :
    Setting.Runs (T := κ.setting) c (D.sinkValue C₀ val) live (D.tabs C₀ coef) (D.vals C₀ val) := by
  -- the table of a program is blind to its window, which contains the windows of its sites
  have mem (ρ) : D.headTable C₀ ρ ∈ Bl (D.heads ρ).win := by
    cases ρ with
    | inl ρ => exact Bl.mono (hC ρ) (D.head_win ρ).le
    | inr => exact one_mem_Bl
  have sub (σ : D.Site) : D.spotWin σ.1 ⊆ (D.heads σ.1.ρ).win := σ.2.subset
  have last (u lam a) : (1 : Table X) * (val (D.item u lam a) * 1) = live u lam a := by rw [one_mul, mul_one, item]
  -- so Lemma 25.4(c) and (d) apply at each site
  refine ⟨fun σ e => Bl.mono (Head.tab_mem h (mem _) σ.2.vertex e) (sub σ),
    fun σ => Bl.mono (Head.val_mem h (mem _) σ.2.vertex) (sub σ),
    fun σ => (Head.val_eq h σ.2.vertex).trans (Finset.sum_congr rfl fun e _ => ?_), fun _ _ _ => rfl,
    fun u lam _ _ => last u lam false, last⟩
  -- the value of the site at a tail is the value of its stack
  have key (o : Option (Option (List D.W.Wire))) (ho : ∀ y, o = some y → (D.heads σ.1.ρ).next σ.1.x e = some y) :
      (o.pmap (fun y h => (⟨_, D.isSite_next σ e y h⟩ : D.Site)) ho).elim 1 (D.vals C₀ val) =
        o.elim 1 ((D.heads σ.1.ρ).val (D.headTable C₀ σ.1.ρ) val) := by
    cases o <;> rfl
  rw [← key _ fun _ h => h]
  rfl

end Spaces

omit [Fintype Nd] in
/-- The coefficients of the programs are affine in the wire tables: each is 0, 1, the table of a sink or a coefficient
of the circuit. -/
theorem tableAffine_tabs : TableAffine X fun p : (D.Root → Table X) × (D.W.Wire → D.W.Ed → Table X) =>
    D.tabs p.1 p.2 := by
  have fst := TableAffine.linear (.fst (Table X) (D.Root → Table X) (D.W.Wire → D.W.Ed → Table X))
  have snd := TableAffine.linear (.snd (Table X) (D.Root → Table X) (D.W.Wire → D.W.Ed → Table X))
  refine .pi fun ⟨⟨ρ, x, _, _⟩, _⟩ => .pi fun e => ?_
  match x, e with
  | none, none =>
    cases ρ with
    | inl ρ => exact fst.apply ρ
    | inr => exact .const 1
  | none, some _ => exact .const 0
  | some [], _ => exact .const 0
  | some (g :: _), none => exact .const _
  | some (g :: _), some a =>
    simp only [tabs, tab]
    split_ifs
    exacts [.const 0, (snd.apply g).apply a]

end Pke.IndependentFactors.Lane.Data
