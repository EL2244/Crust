import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.IdentityOfSharing

/-! # The monomials of the symbolic sharing

(Share form) and (Remainder form) in Theorem 23.35(d). This file gives the windows and multidegrees of the monomials in
the masks, multipliers and shares of an origin, and then in its remainder (`rest_mem`). That these windows are large is
proved in `WindowsContainShortTerms`. -/

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys MvPolynomial Classical

variable {X N Cl : Type} [DecidableEq X] {S : Symbols X N Cl}

/-- To describe the product of `f` with a sum of components, it is enough to describe its product with each of them. -/
theorem Symbols.mul_mem_span_of_iSup {ι : Type} {F G : Finset X} {F' G' : ι → Finset X} {T T' : Set (Multiset Cl)}
    {r : Finset X → Finset X → Multiset Cl → Prop} {f g : Poly X N} (hf : f ∈ S.Mon F G T)
    (hg : g ∈ ⨆ j, S.Mon (F' j) (G' j) T') (h : ∀ j, ∀ t ∈ T, ∀ t' ∈ T', r (F ∩ F' j) (G ∩ G' j) (t + t')) :
    f * g ∈ S.span r := by
  rw [mul_comm]
  refine mul_mem_of_mem_iSup hg fun j u hu => Symbols.Mon_le_span ?_ (mul_comm f u ▸ Symbols.mul_mem_Mon_inter hf hu)
  rintro _ ⟨t, ht, t', ht', rfl⟩
  exact h j t ht t' ht'

namespace Top.Parts

variable [Fintype X] {T : PadTree X} {O I I' Name Col Mask Sy J Cp Kd : Type} [Fintype Sy] [Fintype J]
  {a : Top T O I I' Name Col Mask} {D : O → TopTask I I' Name Col T.Node → Draw X Cl Sy J Cp} {s : ℕ} {δ : ℝ}
  {P : a.Parts D s δ} {κ : DrawRole → Cl} {A : Set Cl} {kind : Name ⊕ Col × T.Node → Kd}

omit [Fintype X] [DecidableEq X] in
/-- The multidegree of a single top symbol is allowed. -/
theorem role_mem_distinct₁ (r : DrawRole) : {κ r} ∈ Distinct₁ (A ∪ .range κ) 1 :=
  singleton_mem_distinct₁ (.inr ⟨r, rfl⟩)

omit [Fintype X] [DecidableEq X] in
/-- The multidegree of an own factor times a common factor is allowed, since the own factor and the masks ζ have
different classes. -/
theorem left_add_mem_distinct₁ (inj : Function.Injective κ) {t : Multiset Cl} (ht : t ∈ Distinct {κ (.col true)} 1) :
    {κ .left} + t ∈ Distinct₁ (A ∪ .range κ) 2 :=
  Distinct₁.mono (by rintro _ (rfl | rfl) <;> exact .inr ⟨_, rfl⟩) le_rfl
    (add_mem_distinct₁ (singleton_mem_distinct₁ (Set.mem_singleton _)) ht (by simp [inj.eq_iff]))

section Origin
variable {o : O} (k : P.Key o) {v : TopSymbol I Name Col Mask T.Leaf ⊕ TopTask I I' Name Col T.Node × Sy → Poly X N}

/-- The second factor g is blind to its window. -/
theorem second_mem (x) : second k x ∈ Bl (a.second o x) := (P.f o x.1).second_mem _ _

/-- As a polynomial without symbols, g is a cofactor for the split masks of its tasks. -/
theorem C_second_mem (fit : a.Fit D A) (c) : C (second k c.1) ∈ S.Mon (D o c).cof ∅ (Distinct ∅ 1) :=
  Symbols.Mon_mono subset_rfl subset_rfl (Set.singleton_subset_iff.2 zero_mem_distinct)
    (Symbols.C_mem_Mon (Bl.mono (second_mem k c.1) (by simpa using fit.cof o c)))

variable (hv : S.Stands ((a.share D κ A kind).sym o) v)
include hv

/-- The first factor f is one symbol times a coefficient. -/
theorem first_mem (x) : first k v x ∈ S.Mon (a.first o x) (a.firstCoefWin o x) {{κ .left}} :=
  Finset.univ_inter (a.firstCoefWin o x) ▸
    Symbols.mul_C_mem_Mon (hv (.inl (x.1, .inr (.inl (Rows.row x.2))))) ((P.f o x.1).first_mem (k.1 x.1) x.2)

omit [Fintype Sy] [Fintype J] in
/-- What stands for the symbols of an origin stands for those of each of its split masks. -/
theorem stands_task (c) : S.Stands (D o c).sym fun ν => v (.inr (c, ν)) := fun ν => hv (.inr (c, ν))

/-- (Mask form) for the split mask of a task. -/
theorem mask_mem (fit : a.Fit D A) (c) :
    mask k v c ∈ ⨆ i, S.Mon ((D o c).maskF i) ((D o c).maskG i) (Distinct₁ (A ∪ .range κ) 2) :=
  iSup_mono (fun _ => Symbols.Mon_mono subset_rfl subset_rfl
    (Distinct₁.mono ((fit.cls o c).trans Set.subset_union_left) le_rfl)) ((P.M o c).mask_mem (stands_task hv c) _)

/-- (Share form): the windows and multidegrees of the first factor of a share. -/
theorem fst_mem (fit : a.Fit D A) (x) :
    fst k v x ∈ ⨆ i, S.Mon ((D o x.1).fstF x.2 i) ((D o x.1).fstG x.2 i) (Distinct₁ (A ∪ .range κ) 2) :=
  iSup_mono (fun _ => Symbols.Mon_mono subset_rfl subset_rfl
    (Distinct₁.mono (Set.union_subset_union (fit.cls o x.1) (Set.empty_subset _)) le_rfl))
    ((P.M o x.1).fst_mem (stands_task hv x.1) (Set.disjoint_empty _) (C_second_mem k fit x.1) _ _)

variable [Fintype I] [Fintype Name] [Fintype Col]

/-- Each monomial of a multiplier has one symbol and is blind to the window of a left component. -/
theorem mul_mem (good : a.Good) (l) : mul k v kind l ∈
    S.span fun F _ t => (∃ i, F = (a.G o i).base) ∧ t ∈ Distinct₁ (A ∪ .range κ) 1 := sum_mem fun x _ => by
  have base : (a.G o x.1).base ⊆ a.first o x := Finset.subset_inter (good.base_own ..) <| by
    rcases x with ⟨i, y | x⟩
    exacts [Finset.subset_univ _, (good.base_common o i _).trans Finset.subset_union_left]
  exact Symbols.Mon_le_span_of ⟨⟨x.1, rfl⟩, role_mem_distinct₁ _⟩
    (Symbols.Mon_mono base (Finset.union_subset_union_left base) subset_rfl (first_mem k hv x))

/-- The mask in an aggregate is a sum of the pieces of the split masks of its kind. -/
theorem masks_mem [Fintype I'] (fit : a.Fit D A) (l) : masks k v kind l ∈
    ⨆ (c : TopTask I I' Name Col T.Node × Cp) (_ : kind c.1.1.2 = l),
      S.Mon ((D o c.1).maskF c.2) ((D o c.1).maskG c.2) (Distinct₁ (A ∪ .range κ) 2) := by
  refine sum_mem fun x hx => sum_mem fun j _ => SetLike.le_def.1 (iSup_le fun i => ?_) (mask_mem k hv fit (x, j))
  exact le_iSup₂_of_le ((x, j), i) (Finset.mem_filter.1 hx).2 le_rfl

/-- Each monomial in the mask of the left factor is blind to the window of a left component, and its coefficient is
constant or blind to a common window. -/
theorem pad_mem [Fintype Mask] (good : a.Good) (inj : Function.Injective κ) : pad k v ∈ S.span fun F G t =>
    (∃ i, F = (a.G o i).base ∧ (a.share D κ A kind).pad o i G) ∧ t ∈ Distinct₁ (A ∪ .range κ) 2 := by
  refine sum_mem fun i _ => add_mem (sum_mem fun m _ => ?_) (sum_mem fun y _ => ?_)
  · exact Symbols.Mon_le_span_of ⟨⟨i, rfl, .inl rfl⟩, Distinct₁.mono subset_rfl one_le_two (role_mem_distinct₁ _)⟩
      (Symbols.Mon_mono Finset.subset_union_right (by simp) subset_rfl (hv (.inl (i, .inl m))))
  · have base := Finset.subset_inter (good.base_own o i y) (good.base_common o i y)
    refine Symbols.Mon_le_span (F := (a.G o i).base) (G := (a.G o i).common y) ?_
      (Symbols.Mon_mono base (by grind) subset_rfl (Symbols.mul_mem_Mon
        (hv (.inl (i, .inr (.inl y))))
        ((P.f o i).common_mem_Mon (k.1 i) (fun w l => hv (.inl (i, .inr (.inr (w, l))))) y)))
    rintro _ ⟨_, rfl, t, ht, rfl⟩
    exact ⟨⟨i, rfl, .inr ⟨y, rfl⟩⟩, left_add_mem_distinct₁ inj ht⟩

end Origin

variable [Fintype O] [Fintype I] [Fintype I'] [Fintype Name] [Fintype Col] [Fintype Mask] [Fintype Kd]

/-- (Remainder form), from the four sums of `identity` in turn. -/
theorem rest_mem (good : a.Good) (fit : a.Fit D A) (inj : Function.Injective κ)
    {v : O → TopSymbol I Name Col Mask T.Leaf ⊕ TopTask I I' Name Col T.Node × Sy → Poly X N}
    (hv : ∀ o, S.Stands ((a.share D κ A kind).sym o) (v o)) {γ γ' U U'} {x y : O → Poly X N}
    (hx : ∀ o, x o ∈ ⨆ i, S.Mon (a.G o i).base (γ o i) U) (hy : ∀ o, y o ∈ ⨆ j, S.Mon (a.β o j) (γ' o j) U')
    (k : ∀ o, P.Key o) (o : O) :
    x o * y o + ∑ j, fst (k o) (v o) j * C (snd (k o) j) + post k v kind x y none * y o +
      ∑ l, post k v kind x y (some l) * C (cof (k o) kind l) ∈ S.span ((a.share D κ A kind).Rest γ γ' U U' o) := by
  have two (r : DrawRole) : {κ r} ∈ Distinct₁ (A ∪ .range κ) 2 :=
    Distinct₁.mono subset_rfl one_le_two (role_mem_distinct₁ r)
  rw [← algebraMap_eq, identity]
  refine add_mem (add_mem (add_mem (sum_mem fun o' ho => add_mem ?_ ?_) (sum_mem fun i _ => ?_))
    (sum_mem fun c _ => ?_)) (sum_mem fun z _ => sum_mem fun z' hz => ?_)
  -- the first sum: the left factors of the other origins, and then their masks
  · exact mul_mem_of_mem_iSup (hx o') fun i u hu => Symbols.mul_mem_span_of_iSup hu (hy o) fun j t ht t' ht' =>
      .data (Finset.ne_of_mem_erase ho) ht ht'
  · refine Symbols.span_induction (pad_mem (k o') (hv o') good inj) (by simp)
      (fun _ _ h h' => by simpa [add_mul] using add_mem h h') ?_
    rintro _ G t ⟨⟨i, rfl, hG⟩, ht⟩ u hu
    exact Symbols.mul_mem_span_of_iSup hu (hy o) fun j _ e t' ht' => .pad (Finset.ne_of_mem_erase ho) hG (e ▸ ht) ht'
  -- the second sum: the masks of the rows, and own factors times masks ζ
  · simp only [free, add_mul, Finset.sum_mul, Finset.mul_sum]
    refine add_mem (sum_mem fun m _ => ?_) (sum_mem fun w _ => sum_mem fun l _ => ?_)
    · exact Symbols.mul_mem_span_of_iSup (hv o (.inl (i, .inl m))) (hy o) fun j _ e t' ht' =>
        .right (.inl ⟨rfl, rfl, i, .inl ⟨m, rfl⟩⟩) (e ▸ two _) ht'
    · refine Symbols.mul_mem_span_of_iSup (Symbols.mul_mem_Mon_inter (hv o (.inl (i, .inr (.inl (.inr w)))))
        (hv o (.inl (i, .inr (.inr (w, l)))))) (hy o) ?_
      rintro j _ ⟨_, rfl, _, rfl, rfl⟩ t' ht'
      exact .right (.inl ⟨rfl, Finset.univ_inter _, i, .inr ⟨w, l, rfl⟩⟩)
        (left_add_mem_distinct₁ inj (singleton_mem_distinct₁ (Set.mem_singleton _)).2) ht'
  -- the third sum: the remainders of the split masks, by (Mask identity)
  · exact Symbols.span_le (fun F G t h => Symbols.Mon_le_span_of (.free (o' := o) (.inl ⟨rfl, c, h.1⟩)
      (Distinct₁.mono (Set.union_subset_union (fit.cls o c) (Set.empty_subset _)) le_rfl h.2)))
      ((P.M o c).rest_mem (stands_task (hv o) c) (Set.disjoint_empty _) (C_second_mem (k o) fit c) _)
  -- the fourth sum: g times another post, which consists of a product f b and split masks
  · obtain ⟨ne, same⟩ := Finset.mem_erase.1 hz
    replace same := (Finset.mem_filter.1 same).2
    have second : second (k o) z ∈ Bl (a.second o z ∪ a.second o z) := by simpa using second_mem (k o) z
    rw [hidden, add_mul, Finset.sum_mul, mul_right_comm]
    refine add_mem ?_ (sum_mem fun j _ => mul_mem_of_mem_iSup (mask_mem _ (hv _) fit _) fun i u hu => ?_)
    · exact Symbols.mul_mem_span_of_iSup (Symbols.mul_C_mem_Mon (first_mem _ (hv _) _) second) (hy _)
        fun j _ e t' ht' => .right (.inr ⟨z'.2, z, ne, same, Finset.inter_right_comm .., rfl⟩) (e ▸ two _) ht'
    · exact Symbols.Mon_le_span (fun t ht => .free (o' := z'.1) (.inr ⟨(z'.2, j), i, z, ne, same, rfl, rfl⟩)
        (Distinct₁.mono subset_rfl (Nat.le_succ 2) ht)) (Symbols.mul_C_mem_Mon hu second)

end Top.Parts

end Pke.IndependentFactors
