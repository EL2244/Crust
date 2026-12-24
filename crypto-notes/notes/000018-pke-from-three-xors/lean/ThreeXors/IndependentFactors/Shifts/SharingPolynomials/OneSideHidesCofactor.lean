import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.RowsWithLargerMasks

/-! # One side hides the cofactor

The realization of one step of a split mask, and (Mask hiding) for it, from the proof of Proposition 23.31. The shares
of either side hide the cofactor, and the mask looks uniform given those of side 1 (`Twin.hides`). One side shows only
the rows of one scheme and the key of the other. So the proof replaces the views of the submasks one at a time
(`replace_submasks`), and then these rows. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 512

namespace Pke.IndependentFactors

open Pke.Keys MvPolynomial

section Shift
variable {α X : Type} [Bits α] [Finite X]

theorem _root_.Pke.IsShift.mul_table {f : α → Table X} (h : IsShift f) (c : Table X) : IsShift fun a => f a * c :=
  IsShift.comp (g := fun t : Table X => t * c) (.pi fun x => (IsShift.of_F2 (· * c x)).comp (.apply x)) h

theorem _root_.Pke.IsShift.smul_table {f : α → Table X} (h : IsShift f) (c : F2) : IsShift fun a => c • f a :=
  IsShift.comp (g := fun t : Table X => c • t) (.pi fun x => (IsShift.of_F2 (c * ·)).comp (.apply x)) h

/-- A sum of tables is a 1-local function of each of them. -/
theorem isShift_sum_update {ι M : Type} [DecidableEq ι] [Fintype M] (p : ι → Table X) (i : ι) (g : M → ι) :
    IsShift fun a => ∑ m, Function.update p i a (g m) := IsShift.pi fun x => by
  simp only [Finset.sum_apply, Function.update_apply, ite_apply]
  exact (IsShift.of_F2 fun z => ∑ m, if g m = i then z else p (g m) x).comp (.apply x)

end Shift

namespace Twin
variable {X Cl Name Col Mask Sy J Cp : Type} [Fintype X] [DecidableEq X] [Fintype Name] [Fintype Col] [Fintype Mask]
  [Fintype Sy] [Fintype J] {T : PadTree X} {a : Twin T Name Col Mask}
  {D : DrawChild Name Col Mask → Draw X Cl Sy J Cp} {s : ℕ} {δ η : ℝ}

/-- The key of a step: a key for each of the two schemes and for each submask. -/
abbrev Key (f : a.Keyed) (M : ∀ c, (D c).Maps s δ) : Type := (∀ e, (f e).K) × ∀ c, (M c).K

variable {f : a.Keyed} {M : ∀ c, (D c).Maps s δ} (k : Key f M) {R R' : Type} [CommRing R] [Algebra (Table X) R]
  [CommRing R'] [Algebra (Table X) R'] (v : DrawOwn Name Col T.Leaf ⊕ DrawChild Name Col Mask × Sy → R) (b : R)

/-- The submasks, for the values `v` of the symbols. -/
noncomputable def masks (c : DrawChild Name Col Mask) : R := aeval (fun ν => v (.inr (c, ν))) ((M c).mask (k.2 c))

/-- The split mask of the step, which is the row ∗. It does not depend on the cofactor. -/
noncomputable def mask : R := row k.1 (fun o => v (.inl o)) 0 (masks k v) none

/-- The first factors of the shares: the new ones, and those of each submask for the cofactor of its row. -/
noncomputable def fst : DrawProd Name Col T.Node ⊕ DrawChild Name Col Mask × J → R
  | .inl x => first k.1 (fun o => v (.inl o)) b (masks k v) x
  | .inr x => aeval (Option.elim' (cofactor k.1 (fun o => v (.inl o)) b x.1.1) fun ν => v (.inr (x.1, ν)))
      ((M x.1).fst (k.2 x.1) x.2)

/-- The second factors of the shares, which come from the key. -/
def snd : DrawProd Name Col T.Node ⊕ DrawChild Name Col Mask × J → Table X :=
  Sum.elim (fun x => (f x.1).second (k.1 x.1) x.2) fun x => (M x.1).snd (k.2 x.1) x.2

omit [Fintype Name] [Fintype Col] [Fintype Mask] in
theorem map_masks (φ : R →ₐ[Table X] R') (c) : φ (masks k v c) = masks k (fun ν => φ (v ν)) c := comp_aeval_apply ..

theorem map_mask (φ : R →ₐ[Table X] R') : φ (mask k v) = mask k fun ν => φ (v ν) := by
  simp only [mask, map_row, map_masks, map_zero]

theorem map_fst (φ : R →ₐ[Table X] R') (j) : φ (fst k v b j) = fst k (fun ν => φ (v ν)) (φ b) j := by
  rcases j with x | x
  · simp only [fst, map_first, map_masks]
  · refine (comp_aeval_apply ..).trans (congrArg (aeval · _) (funext fun ν => ?_))
    cases ν
    exacts [map_cofactor .., rfl]

/-- The remainder of a step is the sum of the products of rows with the masks ζ and of the remainders of the
submasks. -/
theorem mask_mul : mask k v * b + ∑ j, fst k v b j * algebraMap _ R (snd k j) =
    ∑ e, ∑ w, row k.1 (fun o => v (.inl o)) b (masks k v) (some (e, .inr w)) * ∑ l, v (.inl (.inr (e, w, l))) +
      ∑ c, (masks k v c * cofactor k.1 (fun o => v (.inl o)) b c.1 +
        ∑ j, fst k v b (.inr (c, j)) * algebraMap _ R (snd k (.inr (c, j)))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type (α₂ := J), Finset.sum_add_distrib, ← add_assoc, ← add_assoc]
  exact congrArg (· + _) (identity k.1 (fun o => v (.inl o)) b (masks k v))

/-- The side of the new shares of a scheme. It is also what is added to the sides of the submasks in the rows of that
scheme. -/
abbrev sideOf (e : Bool) : F2 := if e then 0 else 1

/-- The two factors of each new share, for the values `ρ` of the rows. -/
def prods (k : ∀ e, (f e).K) (ρ : Option (Bool × (Name ⊕ Col)) → Table X) (x : DrawProd Name Col T.Node) :
    Fin 2 → Table X := ![ρ (some (x.1, Rows.row x.2)) * (f x.1).first (k x.1) x.2, (f x.1).second (k x.1) x.2]

/-- The view at the side `t` in (Mask hiding), from the values `ρ` of the rows and the live pairs `z` of the
submasks. -/
def view (t : F2) (k : ∀ e, (f e).K) (ρ : Option (Bool × (Name ⊕ Col)) → Table X)
    (z : DrawChild Name Col Mask → J → Fin 2 → Table X) :
    Table X × (DrawProd Name Col T.Node ⊕ DrawChild Name Col Mask × J → Fin 2 → Table X) :=
  (t • ρ none, Sum.elim (onSide (fun x => sideOf x.1) t (prods k ρ)) fun x => z x.1 x.2)

omit [Fintype X] [Fintype Name] [Fintype Col] [Fintype Mask] [Fintype J] in
/-- The view depends only on the rows of one scheme, the visible rows, and on the key of the other. -/
theorem view_congr {t : F2} {k k' : ∀ e, (f e).K} {ρ ρ' : Option (Bool × (Name ⊕ Col)) → Table X} (z)
    (hk : ∀ e, sideOf e = t → k e = k' e) (hρ : ∀ r, t + sideOf (rowLaw r) = 1 → ρ r = ρ' r) :
    view (J := J) t k ρ z = view t k' ρ' z := by
  refine Prod.ext ?_ (congrArg₂ Sum.elim (funext fun (e, x) => if_ctx_congr .rfl (fun h => ?_) fun _ => rfl) rfl)
  · rcases F2.eq_zero_or_one t with rfl | rfl
    exacts [(zero_smul ..).trans (zero_smul ..).symm, congrArg ((1 : F2) • ·) (hρ none (add_zero _))]
  · simp only [prods, hk e h, hρ (some (e, Rows.row x)) (by rw [← h]; cases e <;> rfl)]

/-- For fixed keys the view is a 1-local function of the rows and the live pairs. -/
theorem isShift_view (t : F2) (k : ∀ e, (f e).K) {α : Type} [Bits α] {ρ : α → Option (Bool × (Name ⊕ Col)) → Table X}
    {z : α → DrawChild Name Col Mask → J → Fin 2 → Table X} (hρ : ∀ r, IsShift (ρ · r)) (hz : ∀ c, IsShift (z · c)) :
    IsShift fun y => view t k (ρ y) (z y) := by
  refine .prodMk ((hρ none).smul_table t) (.sumElim (.pi fun x => .ite _ (.pi fun n => ?_) (.const _))
    (.pi fun x => (IsShift.apply x.2).comp (hz x.1)))
  fin_cases n
  exacts [(hρ _).mul_table _, .const _]

variable {κ : DrawRole → Cl} {A : Set Cl} [Inhabited Cp]

omit [Fintype X] [DecidableEq X] [Fintype Name] [Fintype Col] [Fintype Mask] [Fintype Sy] [Fintype J]
  [Inhabited Cp] in
/-- The space of a row is the sum of the spaces of its pieces. -/
theorem rowSpace_eq (r) : a.rowSpace (fun c => (D c).space) r = ⨆ c, Bl (a.pieceWin D r c) := by
  refine le_antisymm (sup_le (le_iSup_of_le (.inl none) le_rfl)
    (iSup_le fun m => iSup_le fun i => le_iSup_of_le (.inr (some m, i)) le_rfl)) (iSup_le ?_)
  rintro (_ | ⟨_ | m, i⟩)
  exacts [le_sup_left, le_sup_left, le_sup_of_le_right (le_iSup_of_le m (le_iSup_of_le i le_rfl))]

omit [Fintype Name] [Fintype Col] [Fintype Mask] [Fintype Sy] [Fintype J] in
/-- The live pairs of the step are the new shares of the side `t` and the live pairs of the submasks, each at its own
side. -/
theorem view_eq (t : F2) (k : ∀ e, (f e).K) (ρ) (z : DrawChild Name Col Mask → J → Fin 2 → Table X) :
    view t k ρ (fun c => onSide (D c).side (t + sideOf (rowLaw c.1)) (z c)) =
      (t • ρ none, onSide (Draw.step a κ A D).side t (Sum.elim (prods k ρ) fun x => z x.1 x.2)) := by
  refine Prod.ext rfl (funext fun j => ?_)
  rcases j with x | x
  · rfl
  · refine if_congr ?_ rfl rfl
    rw [← sub_eq_iff_eq_add, CharTwo.sub_eq_add]
    rfl

omit [Fintype Name] [Fintype Col] [Fintype Mask] [Fintype Sy] [Fintype J] in
/-- Rows in their spaces and valid families for the submasks give a valid family for the step. -/
theorem fits (k : ∀ e, (f e).K) {ρ : Option (Bool × (Name ⊕ Col)) → Table X}
    (hρ : ∀ r, ρ (some r) ∈ a.rowSpace (fun c => (D c).space) (some r))
    {z : DrawChild Name Col Mask → J → Fin 2 → Table X} (hz : ∀ c, (D c).Fits (z c)) :
    (Draw.step a κ A D).Fits (Sum.elim (prods k ρ) fun x => z x.1 x.2) := by
  rintro (⟨e, x⟩ | ⟨c, j⟩)
  · exact ⟨mul_mem_of_mem_iSup (rowSpace_eq (D := D) _ ▸ hρ (e, Rows.row x)) fun c _ h => Submodule.mem_iSup_of_mem c
      (Bl.mul_inter h (Bl.mono ((f e).first_mem (k e) x) Finset.subset_union_left)), (f e).second_mem (k e) x⟩
  · refine ⟨SetLike.le_def.1 (iSup_le fun i => ?_) (hz c j).1, (hz c j).2⟩
    exact le_iSup (fun c' => Bl ((Draw.step a κ A D).fstF (.inr (c, j)) c')) (.inr (none, i))

/-- The first hybrid: the real views of the submasks are replaced by their ideal views one at a time, with a loss of `δ`
for each. -/
theorem replace_submasks (fit : a.Fit D A) (t : F2) {Ξ : DrawChild Name Col Mask → Type} [∀ c, Finite (Ξ c)]
    [∀ c, Nonempty (Ξ c)] {U : ∀ c, Ξ c → J → Fin 2 → Table X}
    (H : ∀ c, ∀ b ∈ Bl (D c).cof, (law fun ω : (M c).K × ∀ ν, Bl ((D c).sym.win ν) =>
      ((t + sideOf (rowLaw c.1)) • (D c).sym.value ω.2 ((M c).mask ω.1), onSide (D c).side (t + sideOf (rowLaw c.1))
        fun j => ![eval (Option.elim' b fun ν => ω.2 ν) ((M c).fst ω.1 j), (M c).snd ω.1 j])) ≈[s, δ]
      law fun q : (D c).space × Ξ c =>
        ((t + sideOf (rowLaw c.1)) • (q.1 : Table X), onSide (D c).side (t + sideOf (rowLaw c.1)) (U c q.2)))
    {b : Table X} (hb : b ∈ Bl a.cof) :
    (law fun ω : Key f M × ∀ ν, Bl ((Draw.step a κ A D).sym.win ν) => (t • mask ω.1 fun ν => (ω.2 ν : Table X),
      onSide (Draw.step a κ A D).side t fun j => ![fst ω.1 (fun ν => (ω.2 ν : Table X)) b j, snd ω.1 j]))
      ≈[s, Fintype.card (DrawChild Name Col Mask) * δ]
      law fun q : Coins κ f (fun c => (D c).space) × ∀ c, Ξ c =>
        view t q.1.1.1 (row q.1.1.1 (fun o => (q.1.1.2 o : Table X)) b fun c => q.1.2 c)
          fun c => onSide (D c).side (t + sideOf (rowLaw c.1)) (U c (q.2 c)) := by
  classical
  -- fix the keys of the schemes and the values of the new symbols
  let e : ((∀ e, (f e).K) × ∀ o, Bl ((a.own κ).win o)) × (∀ c, (M c).K × ∀ ν, Bl ((D c).sym.win ν)) ≃
      Key f M × ∀ ν, Bl ((Draw.step a κ A D).sym.win ν) :=
    { toFun p := ((p.1.1, fun c => (p.2 c).1), fun | .inl o => p.1.2 o | .inr x => (p.2 x.1).2 x.2)
      invFun ω := ((ω.1.1, fun o => ω.2 (.inl o)), fun c => (ω.1.2 c, fun ν => ω.2 (.inr (c, ν))))
      left_inv _ := rfl
      right_inv ω := Prod.ext rfl (funext fun ν => by cases ν <;> rfl) }
  let e' : ((∀ e, (f e).K) × ∀ o, Bl ((a.own κ).win o)) × (∀ c, (D c).space × Ξ c) ≃
      Coins κ f (fun c => (D c).space) × ∀ c, Ξ c :=
    ((Equiv.refl _).prodCongr (Equiv.arrowProdEquivProdArrow ..)).trans (Equiv.prodAssoc ..).symm
  rw [← law_equiv e, ← law_equiv e']
  refine Indist.law_prod fun q => ?_
  -- then each submask has a fixed cofactor, which is blind to its cofactor window
  have cof (c) : cofactor q.1 (fun o => (q.2 o : Table X)) b c.1 ∈ Bl (D c).cof := by
    refine Bl.mono ?_ (fit.cof c)
    rcases c with ⟨_ | ⟨e, y⟩, m⟩
    exacts [hb, (f e).common_mem _ (fun w l => (q.2 (.inr (e, w, l))).2) y]
  -- a visible row has only submasks that are seen at the side 1, whose values are part of their views
  have used (p : DrawChild Name Col Mask → Table X) (z) :
      view (J := J) t q.1 (row q.1 (fun o => (q.2 o : Table X)) b fun c => (t + sideOf (rowLaw c.1)) • p c) z =
        view t q.1 (row q.1 (fun o => (q.2 o : Table X)) b p) z :=
    view_congr z (fun _ _ => rfl) fun r hr => by simp only [row, hr, one_smul]
  -- so the view is a 1-local function of the view of each submask
  have main := Indist.pi_shift (fun c => H c _ (cof c))
    (Φ := fun y => view t q.1 (row q.1 (fun o => (q.2 o : Table X)) b fun c => (y c).1) fun c => (y c).2) fun y i => by
      refine isShift_view t q.1 (fun r => .add_const ?_ _) fun c => ?_
      · simp only [Function.apply_update (fun _ => Prod.fst)]
        exact (isShift_sum_update _ i _).comp IsShift.id.fst
      · simp only [Function.update_apply]
        fun_prop
  simp only [used, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at main
  refine ((Indist.of_eq (law_congr fun ω => ?_)).trans main).mono le_rfl (zero_add _).le
  rw [view_eq (κ := κ) (A := A)]
  exact congrArg₂ Prod.mk rfl (congrArg (onSide _ t) (funext fun j => by cases j <;> rfl))

/-- (Mask hiding) for one step. After the submasks, the visible rows are replaced: at the side 0 those of the scheme −,
which hide the cofactor, and at the side 1 those of the scheme +, which include the mask and do not depend on the
cofactor. -/
theorem hides (good : a.Good) (fit : a.Fit D A) (hf : Hide κ f s η) (M : ∀ c, (D c).Maps s δ) (t : F2) :
    ∃ (Ξ : Type) (_ : Finite Ξ) (_ : Nonempty Ξ) (U : Ξ → _ → Fin 2 → Table X),
      (∀ ξ, (Draw.step a κ A D).Fits (U ξ)) ∧ ∀ b ∈ Bl a.cof,
        (law fun ω : Key f M × ∀ ν, Bl ((Draw.step a κ A D).sym.win ν) => (t • mask ω.1 fun ν => (ω.2 ν : Table X),
          onSide (Draw.step a κ A D).side t fun j => ![fst ω.1 (fun ν => (ω.2 ν : Table X)) b j, snd ω.1 j]))
          ≈[s, η + Fintype.card (DrawChild Name Col Mask) * δ] law fun q : (Draw.step a κ A D).space × Ξ =>
            (t • (q.1 : Table X), onSide (Draw.step a κ A D).side t (U q.2)) := by
  classical
  -- the ideal families of the submasks, whose spaces contain those of the masks of the schemes
  choose Ξ _ _ U hU H using fun c => (M c).hides (t + sideOf (rowLaw c.1))
  have hV (c) : Bl (a.childWin c) ≤ (D c).space :=
    let ⟨i, hi⟩ := fit.win c
    le_iSup_of_le i (Bl_antitone hi)
  let k₀ : ∀ e, (f e).K := Classical.arbitrary _
  let z (ξ : ∀ c, Ξ c) (c) := onSide (D c).side (t + sideOf (rowLaw c.1)) (U c (ξ c))
  rcases F2.eq_zero_or_one t with rfl | rfl
  -- side 0: the visible rows are the (+, y)
  · let ρ (w : Name ⊕ Col → Table X) : Option (Bool × (Name ⊕ Col)) → Table X
      | some (true, y) => w y
      | _ => 0
    -- the ideal family has uniform tables for these rows, and a real key of the scheme +
    let U₀ (ξ : ((f true).K × ∀ y, a.rowSpace (fun c => (D c).space) (some (true, y))) × ∀ c, Ξ c) :=
      Sum.elim (prods (Function.update k₀ true ξ.1.1) (ρ fun y => ξ.1.2 y))
        fun x : DrawChild Name Col Mask × J => U x.1 (ξ.2 x.1) x.2
    refine ⟨_, inferInstance, inferInstance, U₀, fun ξ => fits _ ?_ fun c => hU c _, fun b hb => ?_⟩
    · rintro ⟨_ | _, y⟩
      exacts [zero_mem _, (ξ.1.2 y).2]
    -- replace the submasks
    rw [add_comm]
    refine (replace_submasks fit 0 H hb).trans ?_
    simp only [zero_smul]
    rw [law_snd fun ξ => ((0 : Table X), onSide (Draw.step a κ A D).side 0 (U₀ ξ))]
    refine Indist.law_prod' fun ξ => ?_
    -- replace the visible rows, the only ones on which the view depends
    have := hf.rows_second hV (b := b) (fun y => Bl.mono hb (good.own_cof y))
      (Ψ := fun k w => view 0 (Function.update k₀ true k) (ρ w) (z ξ)) fun k =>
        isShift_view _ _ (fun r => by rcases r with _ | ⟨_ | _, y⟩ <;> simp only [ρ] <;> fun_prop) fun _ => .const _
    refine (((Indist.of_eq (law_congr fun ω => view_congr _ ?_ ?_)).trans this).trans
      (.of_eq (law_congr fun q => ?_))).mono le_rfl (by simp)
    · rintro (_ | _) h
      exacts [absurd h (by decide), rfl]
    · rintro (_ | ⟨_ | _, y⟩) h
      exacts [absurd h (by simp [rowLaw]), absurd h (by simp [rowLaw]), rfl]
    · rw [view_eq (κ := κ) (A := A), zero_smul]
  -- side 1: the visible rows are ∗ and the (−, y)
  · let ρ (w : Option (Name ⊕ Col) → Table X) : Option (Bool × (Name ⊕ Col)) → Table X
      | none => w none
      | some (false, y) => w (some y)
      | some (true, _) => 0
    -- the ideal family has uniform tables for the rows (−, y), and a real key of the scheme −
    refine ⟨((f false).K × ∀ y, a.rowSpace (fun c => (D c).space) (some (false, y))) × ∀ c, Ξ c, inferInstance,
      inferInstance, fun ξ => Sum.elim (prods (Function.update k₀ false ξ.1.1) (ρ (·.elim 0 fun y => ξ.1.2 y)))
        fun x => U x.1 (ξ.2 x.1) x.2, fun ξ => fits _ ?_ fun c => hU c _, fun b hb => ?_⟩
    · rintro ⟨_ | _, y⟩
      exacts [(ξ.1.2 y).2, zero_mem _]
    -- replace the submasks
    rw [add_comm, show (Draw.step a κ A D).space = _ from (rowSpace_eq (a := a) (D := D) none).symm]
    refine (replace_submasks fit 1 H hb).trans ?_
    -- the uniform table for the row ∗ is the ideal value of the mask
    let e : ((f false).K × ∀ i : Option (Name ⊕ Col), a.rowSpace (fun c => (D c).space) (i.map (false, ·))) ×
        (∀ c, Ξ c) ≃ a.rowSpace (fun c => (D c).space) none ×
          ((f false).K × ∀ y, a.rowSpace (fun c => (D c).space) (some (false, y))) × ∀ c, Ξ c :=
      { toFun p := (p.1.2 none, (p.1.1, fun y => p.1.2 (some y)), p.2)
        invFun q := ((q.2.1.1, fun | none => q.1 | some y => q.2.1.2 y), q.2.2)
        left_inv p := Prod.ext (Prod.ext rfl (funext fun i => by cases i <;> rfl)) rfl
        right_inv _ := rfl }
    rw [← law_equiv e]
    refine Indist.law_prod' fun ξ => ?_
    -- replace the visible rows
    have := hf.rows_first hV (b := b) (Ψ := fun k w => view 1 (Function.update k₀ false k) (ρ w) (z ξ)) fun k =>
      isShift_view _ _ (fun r => by rcases r with _ | ⟨_ | _, y⟩ <;> simp only [ρ] <;> fun_prop) fun _ => .const _
    refine (((Indist.of_eq (law_congr fun ω => view_congr _ ?_ ?_)).trans this).trans
      (.of_eq (law_congr fun q => ?_))).mono le_rfl (by simp)
    · rintro (_ | _) h
      exacts [rfl, absurd h (by decide)]
    · rintro (_ | ⟨_ | _, y⟩) h
      exacts [rfl, rfl, absurd h (by simp [rowLaw])]
    · rw [view_eq (κ := κ) (A := A)]
      exact congrArg₂ Prod.mk rfl (congrArg (onSide _ 1) (funext fun j => by rcases j with ⟨_ | _, x⟩ | x <;> rfl))

end Twin

end Pke.IndependentFactors
