import NoAdvice.Shifts.SharingParts
import NoAdvice.Shifts.Sums
import NoAdvice.Method.Private

/-! # The sharing hides its factors

First the split masks are replaced, two at a time. For this the reduction draws the keys of the rows and computes the
cofactors from them. Then the rows that pad the left factors are replaced. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Pke.IndependentFactors.Shift Unif Fast Classical
fold_notions

reuse Pke.IndependentFactors.Top.Parts in ThreeXors.IndependentFactors.Shifts.SharingPolynomials.SharingHidesFactors :
  onSide_share

section Views
variable {X Cl O I I' Name Col Mask Sy J Cp : Type} [Fintype X] [DecidableEq X] [Fintype O] [Fintype I] [Fintype I']
  [Fintype Name] [Fintype Col] [Fintype Mask] [Fintype Sy] [Fintype J] {T : PadTree X}
  {w : IndependentFactors.Top T O I I' Name Col Mask} {D : O → TopTask I I' Name Col T.Node → Draw X Cl Sy J Cp}
  {P : w.Parts D 0 1} {κ : DrawRole → Cl} {A : Set Cl} (kind : Name ⊕ Col × T.Node → Fin 3)

variable (P) in
/-- The coins of all the split masks. There are two masks for each product of a row and each right component. -/
abbrev AllMasks : Type :=
  ∀ (z : (O × I × (Name ⊕ Col × T.Node)) × I') (i : F2), MaskCoins (P.M z.1.1 (z.1.2, z.2, i))

/-- The row that pads a left component. -/
def padRow (g : O × I) (p : P.RowCoins κ g) : Table X := ∑ m, (p.2 (.inl m) : Table X) +
  ∑ y, (p.2 (.inr (.inl y)) : Table X) * (P.f g.1 g.2).common p.1 (fun w l => (p.2 (.inr (.inr (w, l))) : Table X)) y

/-- What the split masks have to hide in the aggregate l. -/
def underMasks (y : O → Table X) (p : ∀ g, P.RowCoins κ g) (l : Fin 3) : Table X :=
  ∑ z : O × I × (Name ⊕ Col × T.Node) with kind z.2.2 = l,
    ((p (z.1, z.2.1)).2 (.inr (.inl (Rows.row z.2.2))) : Table X) *
      (P.f z.1 z.2.1).first (p (z.1, z.2.1)).1 z.2.2 * y z.1

theorem underMasks_mem (fit : w.Fit D A) {y : O → Table X} (right : ∀ o, y o ∈ ⨆ j, Bl (w.β o j))
    (p : ∀ g, P.RowCoins κ g) (l) : underMasks kind y p l ∈ (w.share D κ A kind).space (some l) := by
  rw [Top.Parts.space_some kind fit]
  refine sum_mem fun z hz => ?_
  rw [mul_comm]
  refine mul_mem_of_mem_iSup (right z.1) fun j b hb => ?_
  obtain ⟨c, hc⟩ := fit.win z.1 (z.2, j, 0)
  rw [mul_comm]
  exact Submodule.mem_iSup_of_mem (z, j) (Submodule.mem_iSup_of_mem (Finset.mem_filter.1 hz).2
    (Submodule.mem_iSup_of_mem c (Bl.mono (Bl.mul_inter (Bl.mul_inter (Subtype.property _)
      (Bl.mono ((P.f _ _).first_mem _ _) Finset.subset_union_left)) hb) hc)))

/-- The view, from the first aggregate u, the other aggregates, and the products of the masks. -/
def place {Pr : Type} (u : Table X) (r : (Fin 3 → Table X) × ((O × Pr) × I' → F2 → J → Fin 2 → Table X)) :=
  (fun l : Option (Fin 3) => l.elim u r.1, fun o (j : (Pr × I' × F2) × J) => r.2 ((o, j.1.1), j.1.2.1) j.1.2.2 j.2)

/-- The first aggregate is padded by the rows, and each of the others by a sum of split masks. -/
theorem post_eq (k : ∀ o, P.Key o) (v : ∀ o ν, Bl (((w.share D κ A kind).sym o).win ν)) (x y : O → Table X) (l) :
    Top.Parts.post k (fun o ν => (v o ν : Table X)) kind x y l =
      let c := (P.coins κ A kind).symm fun o => (k o, v o)
      l.elim (∑ o, x o + ∑ g, padRow g (c.1 g)) fun l => underMasks kind y c.1 l +
        ∑ z : (O × I × (Name ⊕ Col × T.Node)) × I' with kind z.1.2.2 = l, ∑ i, maskValue _ (c.2 z i) := by
  cases l with
  | none =>
    simp only [Top.Parts.post, Sharing.post, Top.Parts.pad, Option.elim, Finset.sum_add_distrib, Fintype.sum_prod_type]
    rfl
  | some l =>
    simp only [Top.Parts.post_some, Top.Parts.hidden, Option.elim, underMasks, Finset.sum_add_distrib]
    simp only [Finset.sum_filter, Fintype.sum_prod_type (α₁ := I'), Fintype.sum_prod_type (α₂ := I'),
      Finset.sum_ite_irrel, Finset.sum_const_zero]
    refine congrArg₂ (· + ·) ?_ ?_ <;> exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl

end Views

variable {α : Type} {e : α → Unif.Tree} {X Cl O I I' Name Col Mask Sy J Cp : α → Type} [∀ a, Coded (X a)]
  [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Coded (O a)] [∀ a, Fintype (O a)] [∀ a, Coded (I a)]
  [∀ a, Fintype (I a)] [∀ a, Coded (I' a)] [∀ a, Fintype (I' a)] [∀ a, Coded (Name a)] [∀ a, Fintype (Name a)]
  [∀ a, Coded (Col a)] [∀ a, Fintype (Col a)] [∀ a, Coded (Mask a)] [∀ a, Fintype (Mask a)] [∀ a, Coded (Sy a)]
  [∀ a, Fintype (Sy a)] [∀ a, Coded (J a)] [∀ a, Fintype (J a)] [∀ a, Coded (Cp a)] [∀ a, Finite (Cp a)]
  {T : ∀ a, PadTree (X a)} [∀ a, (T a).IsCoded]
  {w : ∀ a, IndependentFactors.Top (T a) (O a) (I a) (I' a) (Name a) (Col a) (Mask a)}
  {D : ∀ a, O a → TopTask (I a) (I' a) (Name a) (Col a) (T a).Node → Draw (X a) (Cl a) (Sy a) (J a) (Cp a)}
  {P : ∀ a, (w a).Parts (D a) 0 1} [∀ a o i, Coded ((P a).f o i).K] [∀ a o c, Coded ((P a).M o c).K]
  {κ : ∀ a, DrawRole → Cl a} {A : ∀ a, Set (Cl a)} {kind : ∀ a, Name a ⊕ Col a × (T a).Node → Fin 3}
  (h : UTop e P)
include h

/-! ## What the reduction draws and computes -/

theorem UTop.rowCoins : Coins (ext e fun a => O a × I a) fun p => (P p.1).RowCoins (κ p.1) p.2 := by
  obtain ⟨_, _, -, -, -, _, _, _, rows, keyed, -⟩ := h
  have hG : PTime (ext e fun a => O a × I a) fun p => (w p.1).G p.2.1 p.2.2 := by ptime
  have windows : PTime (ext e fun a => O a × I a) fun p => let G := (w p.1).G p.2.1 p.2.2
      Sum.elim (fun m => G.mask m ∪ G.base)
        (Sum.elim G.own fun x : Col p.1 × (T p.1).Leaf => G.common (.inr x.1) ∪ (T p.1).leaf x.2) := by ptime
  replace windows : PTime (ext e fun a => O a × I a) fun p n => ((w p.1).own (κ p.1) p.2.1).win (p.2.2, n) :=
    windows.congr fun _ => funext (by rintro (_ | _ | _) <;> rfl)
  have := keyed.coins; have := windows.unlam
  ptime

theorem UTop.allMasks : Coins e fun a => AllMasks (P a) := by
  obtain ⟨-, _, _, _, _, _, _, -, -, -, masks⟩ := h
  have one := masks.coins.pull
    (e' := ext (ext e fun a => (O a × I a × (Name a ⊕ Col a × (T a).Node)) × I' a) fun _ => F2)
    (fun q => ⟨⟨q.1.1, q.1.2.1.1⟩, q.1.2.1.2, q.1.2.2, q.2⟩) (by ptree)
  have two := Coins.pi (e := ext e fun a => (O a × I a × (Name a ⊕ Col a × (T a).Node)) × I' a)
    (δ := fun p i => MaskCoins ((P p.1).M p.2.1.1 (p.2.1.2, p.2.2, i))) (.const F2) one
  exact Coins.pi (δ := fun a (z : (O a × I a × (Name a ⊕ Col a × (T a).Node)) × I' a) =>
    ∀ i, MaskCoins ((P a).M z.1.1 (z.1.2, z.2, i))) (by ptime) two

@[ptime] theorem UTop.padRow {g : ∀ a, O a × I a} {p : ∀ a, (P a).RowCoins (κ a) (g a)} (hg : PTime e g)
    (hp : PTime e p) : PTime e fun a => Shifts.padRow (g a) (p a) := by
  obtain ⟨_, _, -, -, -, _, _, _, -, _, -⟩ := h
  unfold Shifts.padRow; ptime [UKeyed.common]

/-! ## The two replacements -/

variable [HasInput α] (hkind : PTime e kind) (fit : ∀ a, (w a).Fit (D a) (A a)) (good : ∀ a, (w a).Good)
  (inj : ∀ a, (κ a).Injective)
  (rows : KeyedHides (ext (ext e O) fun p => I p.1) (fun q => (P q.1.1).f q.1.2 q.2)
    (fun q (_ : Unit) m => Bl (((w q.1.1).G q.1.2 q.2).mask m ∪ ((w q.1.1).G q.1.2 q.2).base))
    (fun q _ => ((w q.1.1).G q.1.2 q.2).own) fun q _ => Bl ((w q.1.1).G q.1.2 q.2).base)
  (hides : MaskHides (ext (ext e O) fun p => TopTask (I p.1) (I' p.1) (Name p.1) (Col p.1) (T p.1).Node)
    fun q => (P q.1.1).M q.1.2 q.2) (hJ : Unif.Listed e J)
  (spaces : Coins (ext e fun _ => Option (Fin 3)) fun p => ((w p.1).share (D p.1) (κ p.1) (A p.1) (kind p.1)).space p.2)
  {t : ∀ a, O a → F2} {x y : ∀ a, O a → Table (X a)}

include rows in
/-- The rows that pad the left components look uniform. -/
theorem padRows_hidden :
    Secure e (fun a => law fun (p : ∀ g, (P a).RowCoins (κ a) g) g => padRow g (p g))
      fun a => law fun (u : ∀ g : O a × I a, Bl ((w a).G g.1 g.2).base) g => (u g : Table (X a)) := by
  have one := Secure.pull rows (e' := ext e fun a => O a × I a) fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩
  replace one := secure_image one fun _ u => u ()
  have := h.points; have := h.rows
  refine Secure.pi (fun a => padRow (P := P a) (κ := κ a))
    (fun a g (u : Bl ((w a).G g.1 g.2).base) => (u : Table (X a))) (one.congr (fun p => ?_) fun p => ?_)
    (h.origins.prod h.lefts) h.rowCoins
  · exact law_eq_of_inverse
      (fun q => ((q.1, fun w l => q.2 (.inr (.inr (w, l)))), fun _ m => q.2 (.inl m), fun _ y => q.2 (.inr (.inl y))))
      (fun q => (q.1.1, Sum.rec (q.2.1 ()) (Sum.rec (q.2.2 ()) fun x => q.1.2 x.1 x.2)))
      fun _ => Prod.ext rfl (funext fun n => by rcases n with _ | _ | _ <;> rfl)
  · exact law_eq_of_inverse (fun u _ => u) fun u => u ()

include hkind fit hides in
/-- The sums of the split masks look uniform beside their products, and these hide the cofactors b. -/
theorem masks_hidden {b : ∀ a, O a × I a × (Name a ⊕ Col a × (T a).Node) → Table (X a)} (ht : PTime e t)
    (hb : PTime e b) (mem : ∀ a z, b a z ∈ Bl ((w a).second z.1 z.2)) :
    Secure e (fun a => law fun k : AllMasks (P a) => (fun l => ∑ z with kind a z.1.2.2 = l, ∑ i, maskValue _ (k z i),
        fun z i => maskProducts _ (t a z.1.1 + i) (b a z.1) (k z i)))
      fun a => law fun p : (∀ l, ((w a).share (D a) (κ a) (A a) (kind a)).space (some l)) × AllMasks (P a) =>
        (fun l => (p.1 l : Table (X a)), fun z i => maskProducts _ (t a z.1.1 + i) 0 (p.2 z i)) := by
  have hZ := h.points; have := hb.listed; have := h.rights
  have task : Extends (ext (ext e fun a => (O a × I a × (Name a ⊕ Col a × (T a).Node)) × I' a) fun _ => F2)
      (ext (ext e O) fun p => TopTask (I p.1) (I' p.1) (Name p.1) (Col p.1) (T p.1).Node)
      fun q => ⟨⟨q.1.1, q.1.2.1.1⟩, q.1.2.1.2, q.1.2.2, q.2⟩ := ⟨by ptree, fun _ => rfl⟩
  have masks := h.masks.pull _ task.code
  dsimp only at masks
  have := masks.coins; have := masks.space
  have each := hides.along task (fun q => t q.1.1 q.1.2.1.1 + q.2) (fun q => b q.1.1 q.1.2.1) (by ptime)
    fun q => Bl.mono (mem _ _) ((fit _).cof q.1.2.1.1 (q.1.2.1.2, q.1.2.2, q.2))
  -- Of the two masks of a pair, one looks uniform and hides the other.
  have two := secure_two_masks (e := ext e fun a => (O a × I a × (Name a ⊕ Col a × (T a).Node)) × I' a)
    (W := fun p i => (D p.1 p.2.1.1 (p.2.1.2, p.2.2, i)).space)
    (V := fun p => (D p.1 p.2.1.1 (p.2.1.2, p.2.2, 0)).space)
    (fun p i => maskValue ((P p.1).M p.2.1.1 (p.2.1.2, p.2.2, i)))
    (fun p i => maskProducts _ (t p.1 p.2.1.1 + i) (b p.1 p.2.1))
    (fun p i => maskProducts _ (t p.1 p.2.1.1 + i) 0) (fun p => t p.1 p.2.1.1)
    (fun p i => by simp only [Draw.space, (fit p.1).space _ _ _ i])
    (fun p i k => Draw.Maps.value_mask_mem _ k.1 k.2) each
  exact secure_fiberSum
    (W := fun a (z : (O a × I a × (Name a ⊕ Col a × (T a).Node)) × I' a) => (D a z.1.1 (z.1.2, z.2, 0)).space)
    (fun a z => kind a z.1.2.2)
    (fun a z (k : ∀ i, MaskCoins ((P a).M z.1.1 (z.1.2, z.2, i))) => ∑ i, maskValue _ (k i))
    (fun a z k i => maskProducts _ (t a z.1.1 + i) (b a z.1) (k i))
    (fun a z (k : ∀ i, MaskCoins ((P a).M z.1.1 (z.1.2, z.2, i))) i => maskProducts _ (t a z.1.1 + i) 0 (k i))
    (fun a => Top.Parts.space_some (kind a) (fit a)) two hZ

include hJ

include hkind fit hides in
/-- The first step: all the aggregates but the first become uniform, and the products lose their cofactors. -/
theorem top_masks (ht : PTime e t) (hx : PTime e x) (hy : PTime e y) (right : ∀ a o, y a o ∈ ⨆ j, Bl ((w a).β o j)) :
    Secure e
      (fun a => law fun ω : ∀ o, (P a).Key o × ∀ ν, Bl ((((w a).share (D a) (κ a) (A a) (kind a)).sym o).win ν) =>
        (Top.Parts.post (fun o => (ω o).1) (fun o ν => ((ω o).2 ν : Table (X a))) (kind a) (x a) (y a),
          fun o => onSide (((w a).share (D a) (κ a) (A a) (kind a)).side o) (t a o) fun j =>
            ![Top.Parts.fst (ω o).1 (fun ν => ((ω o).2 ν : Table (X a))) j, Top.Parts.snd (ω o).1 j]))
      fun a => law fun q : (∀ g, (P a).RowCoins (κ a) g) ×
          (∀ l, ((w a).share (D a) (κ a) (A a) (kind a)).space (some l)) × AllMasks (P a) =>
        place (∑ o, x a o + ∑ g, padRow g (q.1 g))
          (fun l => q.2.1 l, fun z i => maskProducts _ (t a z.1.1 + i) 0 (q.2.2 z i)) := by
  have hZ := h.points; have := h.origins; have := h.lefts; have := h.rights; have := hkind.listed; have := h.keyed
  have := h.rowCoins (κ := κ)
  refine secure_equiv (fun a => (P a).coins (κ a) (A a) (kind a)) (fun _ => .refl _) (.law_prod ?_)
  have one := Extends.fst (e := e) (ι := fun a => ∀ g, (P a).RowCoins (κ a) g)
  have sums := masks_hidden (e := ext e fun a => ∀ g, (P a).RowCoins (κ a) g) (w := fun p => w p.1)
    (P := fun p => P p.1) (κ := fun p => κ p.1) (h.pull _ one.code) hkind.weaken (fun p => fit p.1)
    (hides.pull one.ext_map.ext_map) ht.weaken
    (b := fun p z => ((P p.1).f z.1 z.2.1).second (p.2 (z.1, z.2.1)).1 z.2.2) (by ptime)
    fun p z => ((P p.1).f z.1 z.2.1).second_mem _ _
  replace sums := secure_image sums (fun p r => place (∑ o, x p.1 o + ∑ g, padRow g (p.2 g))
    (fun l => underMasks (kind p.1) (y p.1) p.2 l + r.1 l, r.2)) (by unfold place underMasks; ptime)
  refine sums.congr (fun p => law_congr fun k => ?_) fun p => ?_
  · exact Prod.ext (funext fun l => post_eq (kind p.1) _ _ _ _ l) (funext fun o => onSide_share ..)
  · -- A uniform aggregate absorbs what it had to hide.
    let d (l) : ((w p.1).share (D p.1) (κ p.1) (A p.1) (kind p.1)).space (some l) :=
      ⟨_, underMasks_mem _ (fit p.1) (right p.1) p.2 l⟩
    exact (law_eq_of_inverse (fun q => (d + q.1, q.2)) (fun q => (-d + q.1, q.2))
      (fun _ => Prod.ext (neg_add_cancel_left ..) rfl) fun _ => Prod.ext (add_neg_cancel_left ..) rfl).symm

include rows spaces

/-- The second step: the first aggregate becomes uniform too. -/
theorem top_rows (ht : PTime e t) (hx : PTime e x) (left : ∀ a o, x a o ∈ ⨆ i, Bl ((w a).G o i).base) :
    Secure e
      (fun a => law fun q : (∀ g, (P a).RowCoins (κ a) g) ×
          (∀ l, ((w a).share (D a) (κ a) (A a) (kind a)).space (some l)) × AllMasks (P a) =>
        place (∑ o, x a o + ∑ g, padRow g (q.1 g))
          (fun l => q.2.1 l, fun z i => maskProducts _ (t a z.1.1 + i) 0 (q.2.2 z i)))
      fun a => law fun q : (∀ l, ((w a).share (D a) (κ a) (A a) (kind a)).space l) × AllMasks (P a) =>
        (fun l => (q.1 l : Table (X a)), fun o (j : TopTask (I a) (I' a) (Name a) (Col a) (T a).Node × J a) =>
          maskProducts ((P a).M o j.1) (t a o + j.1.2.2) 0 (q.2 ((o, j.1.1), j.1.2.1) j.1.2.2) j.2) := by
  have hZ := h.points; have := h.origins; have := h.lefts; have := h.rights; have := h.names; have := h.cols
  have := h.tree; have := h.masks
  have others : Coins e fun a => ∀ l, ((w a).share (D a) (κ a) (A a) (kind a)).space (some l) :=
    Coins.pi (δ := fun a l => ((w a).share (D a) (κ a) (A a) (kind a)).space (some l)) (.const _)
      (spaces.pull (fun p : Σ _ : α, Fin 3 => ⟨p.1, some p.2⟩) (ptree_ext.node PTime.var.some))
  refine secure_equiv (fun _ => .refl _) (fun a => ((Equiv.piOptionEquivProd.prodCongr (.refl _)).trans
    (Equiv.prodAssoc ..)).symm) (.law_prod' ?_ (others.prod h.allMasks))
  refine (secure_image (padRows_hidden (κ := κ) h rows).weaken
    (fun (p : Σ a, (∀ l, ((w a).share (D a) (κ a) (A a) (kind a)).space (some l)) × AllMasks (P a)) u =>
      place (∑ o, x p.1 o + ∑ g, u g) (fun l => p.2.1 l, fun z i => maskProducts _ (t p.1 z.1.1 + i) 0 (p.2.2 z i)))
    (by unfold place; ptime)).congr (fun _ => rfl) fun ⟨a, q⟩ => ?_
  -- The sum of the uniform rows absorbs the left factors.
  have mem : ∑ o, x a o ∈ ⨆ g : O a × I a, Bl ((w a).G g.1 g.2).base := sum_mem fun o _ => SetLike.le_def.1
    (iSup_le fun i => le_iSup_of_le (f := fun g : O a × I a => Bl ((w a).G g.1 g.2).base) (o, i) le_rfl) (left a o)
  have absorbed := law_comp (law_add_left (⟨_, mem⟩ : ↥(⨆ g : O a × I a, Bl ((w a).G g.1 g.2).base))) Subtype.val
  have sum := (law_comp_congr (law_sum_iSup fun g : O a × I a => Bl ((w a).G g.1 g.2).base) (∑ o, x a o + ·)).trans
    absorbed
  rw [iSup_prod] at sum
  refine Eq.trans (law_congr fun u => ?_) (law_comp_congr sum
    fun u => place u (fun l => q.1 l, fun z i => maskProducts _ (t a z.1.1 + i) 0 (q.2 z i))).symm
  exact Prod.ext (funext fun l => by cases l <;> rfl) rfl

include hkind fit hides

/-- **A sharing hides its factors** if its rows look uniform and its split masks hide their cofactors. This is the
reduction in Proposition 18.6(b) of the paper. -/
theorem topSharing_hides : SharingHides e fun a => topSharing (kind a) (good a) (fit a) (inj a) (P a) := by
  intro α' _ e' φ hφ t x y ht hx hy left right
  have first := top_masks (w := fun a => w (φ a)) (P := fun a => P (φ a)) (κ := fun a => κ (φ a)) (h.pull φ hφ.code)
    (hkind.pull φ hφ.code) (fun a => fit (φ a)) (hides.pull hφ.ext_map.ext_map) (hJ.pull φ hφ.code) ht hx hy right
  have second := top_rows (w := fun a => w (φ a)) (P := fun a => P (φ a)) (κ := fun a => κ (φ a))
    (A := fun a => A (φ a)) (kind := fun a => kind (φ a)) (h.pull φ hφ.code) (secure_along rows hφ.ext_map)
    (hJ.pull φ hφ.code) (spaces.pull _ (hφ.code.ext_map fun _ => Option (Fin 3))) ht hx left
  have both := first.trans second
  have coins := Coins.pi (δ := fun a l => ((w a).share (D a) (κ a) (A a) (kind a)).space l) (.const _) spaces
  refine (secure_resample
    (φ := fun a (u : ∀ l, ((w (φ a)).share (D (φ a)) (κ (φ a)) (A (φ a)) (kind (φ a))).space l) l =>
      (u l : Table (X (φ a))))
    (U := fun a (k : AllMasks (P (φ a))) o
        (j : TopTask (I (φ a)) (I' (φ a)) (Name (φ a)) (Col (φ a)) (T (φ a)).Node × J (φ a)) =>
      maskProducts ((P (φ a)).M o j.1) (t a o + j.1.2.2) 0 (k ((o, j.1.1), j.1.2.1) j.1.2.2) j.2)
    both both (coins.pull φ hφ.code) (by ptime)).congr (fun a => law_congr fun ω => ?_) fun a => law_congr fun ω => ?_
  all_goals
    unfold selected
    simp only [aggregates, topSharing, Top.Parts.post, ← MvPolynomial.aeval_eq_eval, Top.Parts.map_pad,
      Top.Parts.map_mul, Top.Parts.map_masks, Top.Parts.map_fst, MvPolynomial.aeval_X]

end NoAdvice.Shifts
