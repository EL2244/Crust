import NoAdvice.Shifts.TwinRows
import NoAdvice.Shifts.Realizations

/-! # One step of a split mask

The masks below are replaced one at a time, and then the rows of one generator. In the first phase the reduction draws
the keys of both generators and computes the rows itself. This is the inductive step in Proposition 18.6(a) of the
paper. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Pke.IndependentFactors.Shift Unif Fast Classical
fold_notions
seal UPoly

/-- The coins that one step adds: the keys of its two generators, and a uniform table for each new symbol. -/
abbrev OwnCoins {X Cl Name Col Mask : Type} [Fintype X] [DecidableEq X] {T : PadTree X} {w : Twin T Name Col Mask}
    (κ : DrawRole → Cl) (f : w.Keyed) : Type := (∀ z, (f z).K) × ∀ o, Bl ((w.own κ).win o)

variable {α : Type} {e : α → Unif.Tree} {X Cl Name Col Mask : α → Type} [∀ a, Coded (X a)]
  [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Coded (Name a)] [∀ a, Fintype (Name a)]
  [∀ a, Coded (Col a)] [∀ a, Fintype (Col a)] [∀ a, Coded (Mask a)] [∀ a, Fintype (Mask a)] {T : ∀ a, PadTree (X a)}
  [∀ a, (T a).IsCoded] {w : ∀ a, Twin (T a) (Name a) (Col a) (Mask a)} {f : ∀ a, (w a).Keyed}
  [∀ a z, Coded (f a z).K] {κ : ∀ a, DrawRole → Cl a}
  {Sy J Cp : α → Type} [∀ a, Coded (Sy a)] [∀ a, Fintype (Sy a)] [∀ a, Coded (J a)] [∀ a, Fintype (J a)]
  [∀ a, Coded (Cp a)] [∀ a, Finite (Cp a)] [∀ a, Inhabited (Cp a)] {A : ∀ a, Set (Cl a)}
  {D : ∀ a, DrawChild (Name a) (Col a) (Mask a) → Draw (X a) (Cl a) (Sy a) (J a) (Cp a)} {M : ∀ a c, (D a c).Maps 0 1}
  [∀ a c, Coded (M a c).K] (hf : UTwin e f)
  (hM : UMask (ext e fun a => DrawChild (Name a) (Col a) (Mask a)) fun p => M p.1 p.2)
  (fit : ∀ a, (w a).Fit (D a) (A a)) (good : ∀ a, (w a).Good) (inj : ∀ a, (κ a).Injective)
  (new : ∀ a, Disjoint (A a) (.range (κ a)))
include hf

/-! ## Computing the mask -/

include hM in
theorem uPoly_ownProducts :
    UPoly (ext (ext e fun a => Twin.Key (f a) (M a)) fun p => DrawProd (Name p.1) (Col p.1) (T p.1).Node) fun q =>
      Twin.fst (R := Poly (X q.1.1) _) q.1.2 (fun ν => MvPolynomial.X (some ν)) (MvPolynomial.X none) (.inl q.2) := by
  have := hf.points
  simp only [Twin.fst, Twin.first]
  unfold Twin.masks; ptime [UTwin.uPoly_row, UPoly.aeval, UTwin.first]

include hM in
theorem uPoly_lowerProducts :
    UPoly (ext (ext e fun a => Twin.Key (f a) (M a)) fun p => DrawChild (Name p.1) (Col p.1) (Mask p.1) × J p.1)
      fun q => Twin.fst (R := Poly (X q.1.1) _) q.1.2 (fun ν => MvPolynomial.X (some ν)) (MvPolynomial.X none)
        (.inr q.2) := by
  have := hf.points
  simp only [Twin.fst]
  ptime [UPoly.aeval, UTwin.uPoly_cofactor]

include hM in
/-- A split mask is computed if its two generators and the masks below are. -/
theorem uMask_step (hD : UDraw e fun a => Draw.step (w a) (κ a) (A a) (D a)) :
    UMask e fun a => stepMask (good a) (fit a) (inj a) (new a) (f a) (M a) := by
  have hZ := hf.points; have := hf.rows; have := hf.masks; have := hM.side
  have keys := hf.keys.prod (Coins.pi (e := e) (δ := fun a c => (M a c).K) (by ptime) hM.key)
  have products := uPoly_sumCases (e := ext e fun a => Twin.Key (f a) (M a))
    (ι := fun p => DrawProd (Name p.1) (Col p.1) (T p.1).Node)
    (κ := fun p => DrawChild (Name p.1) (Col p.1) (Mask p.1) × J p.1) (X := fun p => X p.1)
    (N := fun p =>
      Option (DrawOwn (Name p.1) (Col p.1) (T p.1).Leaf ⊕ DrawChild (Name p.1) (Col p.1) (Mask p.1) × Sy p.1))
    (f := fun q => Twin.fst (R := Poly (X q.1.1) _) q.1.2 (fun ν => MvPolynomial.X (some ν)) (MvPolynomial.X none) q.2)
    (uPoly_ownProducts hf hM) (uPoly_lowerProducts hf hM)
  refine ⟨hZ, hD, .lam hD.snd.listed (by unfold Draw.step; ptime), keys, ?_, products, ?_⟩
  · show UPoly (ext e fun a => Twin.Key (f a) (M a)) fun p => Twin.mask (R := Poly (X p.1) _) p.2 MvPolynomial.X
    unfold Twin.mask Twin.masks; ptime [UTwin.uPoly_row, UPoly.aeval]
  · show PTime (ext (ext e fun a => Twin.Key (f a) (M a)) fun p =>
      DrawProd (Name p.1) (Col p.1) (T p.1).Node ⊕ DrawChild (Name p.1) (Col p.1) (Mask p.1) × J p.1)
      fun q => Twin.snd q.1.2 q.2
    unfold Twin.snd; ptime [UTwin.second]

theorem UTwin.allRows {k : ∀ a z, (f a z).K} {u : ∀ a, DrawOwn (Name a) (Col a) (T a).Leaf → Table (X a)}
    {b : ∀ a, Table (X a)} {p : ∀ a, DrawChild (Name a) (Col a) (Mask a) → Table (X a)} (hk : PTime e k)
    (hu : PTime e u) (hb : PTime e b) (hp : PTime e p) : PTime e fun a => Twin.row (k a) (u a) (b a) (p a) :=
  .lam ((Unif.Listed.const Bool).prod hf.rows).option
    ((hf.pull _ ptree_ext).row hk.weaken hu.weaken hb.weaken hp.weaken .var)

theorem ptime_view {k : ∀ a z, (f a z).K} {ρ : ∀ a, Option (Bool × (Name a ⊕ Col a)) → Table (X a)}
    {z : ∀ a, DrawChild (Name a) (Col a) (Mask a) → J a → Fin 2 → Table (X a)} (t : F2)
    (all : Unif.Listed e fun a => DrawProd (Name a) (Col a) (T a).Node ⊕ DrawChild (Name a) (Col a) (Mask a) × J a)
    (hk : PTime e k) (hρ : PTime e ρ) (hz : PTime e z) : PTime e fun a => Twin.view t (k a) (ρ a) (z a) := by
  have := hf.points
  refine .pair (by ptime) (.lam all ?_)
  unfold onSide Twin.prods; ptime [UTwin.first, UTwin.second]

/-! ## Hiding the cofactor -/

variable [HasInput α] (hides : MaskHides (ext e fun a => DrawChild (Name a) (Col a) (Mask a)) fun p => M p.1 p.2)
  (all : Unif.Listed e fun a => DrawProd (Name a) (Col a) (T a).Node ⊕ DrawChild (Name a) (Col a) (Mask a) × J a)
  {b : ∀ a, Table (X a)} (hb : PTime e b) (mem : ∀ a, b a ∈ Bl (w a).cof)
include hM fit hides all hb mem

/-- The masks below are replaced by uniform tables. -/
theorem hides_below (t : F2) :
    Secure e (fun a => law fun ω : Twin.Key (f a) (M a) × ∀ ν, Bl ((Draw.step (w a) (κ a) (A a) (D a)).sym.win ν) =>
        (t • Twin.mask ω.1 fun ν => (ω.2 ν : Table (X a)), onSide (Draw.step (w a) (κ a) (A a) (D a)).side t
          fun j => ![Twin.fst ω.1 (fun ν => (ω.2 ν : Table (X a))) (b a) j, Twin.snd ω.1 j]))
      fun a => law fun q : (∀ c, MaskCoins (M a c)) × Twin.Coins (κ a) (f a) fun c => (D a c).space =>
        Twin.view t q.2.1.1 (Twin.row q.2.1.1 (fun o => (q.2.1.2 o : Table (X a))) (b a) fun c => q.2.2 c)
          fun c => maskProducts (M a c) (t + Twin.sideOf (Twin.rowLaw c.1)) 0 (q.1 c) := by
  have hZ := hf.points; have := hf.rows; have := hf.masks
  have windows := hf.windows (κ := κ)
  have := windows.listed
  -- The reduction draws the coins of this step.
  refine secure_equiv (Ξ := fun a => OwnCoins (κ a) (f a) × ∀ c, MaskCoins (M a c))
    (Ξ' := fun a => OwnCoins (κ a) (f a) × ∀ c, (D a c).space × MaskCoins (M a c))
    (fun a => ⟨fun p => ((p.1.1, fun c => (p.2 c).1), Sum.rec p.1.2 fun x => (p.2 x.1).2 x.2),
      fun ω => ((ω.1.1, fun o => ω.2 (.inl o)), fun c => (ω.1.2 c, fun ν => ω.2 (.inr (c, ν)))), fun _ => rfl,
      fun _ => Prod.ext rfl (funext fun ν => by cases ν <;> rfl)⟩)
    (fun a => ⟨fun p => (fun c => (p.2 c).2, p.1, fun c => (p.2 c).1), fun q => (q.2.1, fun c => (q.2.2 c, q.1 c)),
      fun _ => rfl, fun _ => rfl⟩) (.law_prod ?_ (hf.keys.prod (by ptime)))
  -- From them it computes the cofactor of each mask below.
  have child : Extends (ext (ext e fun a => OwnCoins (κ a) (f a)) fun p => DrawChild (Name p.1) (Col p.1) (Mask p.1))
    (ext e fun a => DrawChild (Name a) (Col a) (Mask a)) fun q => ⟨q.1.1, q.2⟩ := ⟨by ptree, fun _ => rfl⟩
  have each := hides.along child (fun q => t + Twin.sideOf (Twin.rowLaw q.2.1))
    (fun q => Twin.cofactor q.1.2.1 (fun o => (q.1.2.2 o : Table (X q.1.1))) (b q.1.1) q.2.1)
    (by ptime [UTwin.cofactor]) fun ⟨⟨a, q⟩, c⟩ => Bl.mono (by
      rcases c with ⟨_ | ⟨z, y⟩, m⟩
      exacts [mem a, (f a z).common_mem _ (fun w l => (q.2 (.inr (z, w, l))).2) y]) ((fit a).cof c)
  have real := hM.coins.pull _ child.code
  have ideal := ((Coins.subspace hM.space (by ptime)).prod hM.coins).pull _ child.code
  have together := Secure.pi (e := ext e fun a => OwnCoins (κ a) (f a))
    (fun p c ω => ((t + Twin.sideOf (Twin.rowLaw c.1)) • maskValue (M p.1 c) ω,
      maskProducts (M p.1 c) (t + Twin.sideOf (Twin.rowLaw c.1))
        (Twin.cofactor p.2.1 (fun o => (p.2.2 o : Table (X p.1))) (b p.1) c.1) ω))
    (fun p c (q : (D p.1 c).space × MaskCoins (M p.1 c)) =>
      ((t + Twin.sideOf (Twin.rowLaw c.1)) • (q.1 : Table (X p.1)),
        maskProducts (M p.1 c) (t + Twin.sideOf (Twin.rowLaw c.1)) 0 q.2))
    each (hK := real) (hK' := ideal) (hX := by ptime [UTwin.cofactor])
  -- The view reads only those rows whose masks are shown.
  refine (together.map
    (fun p y => Twin.view t p.2.1 (Twin.row p.2.1 (fun o => (p.2.2 o : Table (X p.1))) (b p.1) fun c => (y c).1)
      fun c => (y c).2) (by ptime [ptime_view, UTwin.allRows])).congr (fun p => law_congr fun ω => ?_)
    fun p => law_congr fun ω => Twin.view_congr _ (fun _ _ => rfl) fun r hr => by
      simp only [Twin.row, hr, one_smul]; rfl
  refine Eq.trans ?_ (Twin.view_congr (ρ := Twin.row p.2.1 (fun o => (p.2.2 o : Table (X p.1))) (b p.1)
    fun c => maskValue (M p.1 c) (ω c)) _ (fun _ _ => rfl) fun r hr => by simp only [Twin.row, hr, one_smul])
  refine Eq.trans ?_ (Twin.view_eq (κ := κ p.1) (A := A p.1) ..).symm
  exact congrArg₂ Prod.mk rfl (congrArg (onSide _ t) (funext fun j => by cases j <;> rfl))

/-- What an observer of the side t sees once everything has been replaced. It does not depend on the cofactor. -/
def idealView (f : (a : α) → (w a).Keyed) (M : ∀ a c, (D a c).Maps 0 1) (k₀ : ∀ a z, (f a z).K) (z : Bool) (a : α)
    (ξ : (∀ c, MaskCoins (M a c)) × (f a z).K × ∀ y, (w a).rowSpace (fun c => (D a c).space) (some (z, y))) :=
  (Twin.view (Twin.sideOf z) (Function.update (k₀ a) z ξ.2.1)
    (fun r => r.elim 0 fun x => (ξ.2.2 x.2 : Table (X a)))
    fun c => maskProducts (M a c) (Twin.sideOf z + Twin.sideOf (Twin.rowLaw c.1)) 0 (ξ.1 c)).2

include good in
/-- Then the rows of one generator are replaced. -/
theorem hides_step (rows : TwinHides e κ f) {k₀ : ∀ a z, (f a z).K} (hk₀ : PTime e k₀) (z : Bool) :
    Secure e (fun a => law fun ω : Twin.Key (f a) (M a) × ∀ ν, Bl ((Draw.step (w a) (κ a) (A a) (D a)).sym.win ν) =>
        (Twin.sideOf z • Twin.mask ω.1 fun ν => (ω.2 ν : Table (X a)),
          onSide (Draw.step (w a) (κ a) (A a) (D a)).side (Twin.sideOf z)
            fun j => ![Twin.fst ω.1 (fun ν => (ω.2 ν : Table (X a))) (b a) j, Twin.snd ω.1 j]))
      fun a => law fun q : (Draw.step (w a) (κ a) (A a) (D a)).space × _ =>
        (Twin.sideOf z • (q.1 : Table (X a)), idealView f M k₀ z a q.2) := by
  have hZ := hf.points; have := hf.rows; have := hf.masks
  have le (a c) : Bl ((w a).childWin c) ≤ (D a c).space :=
    let ⟨i, hi⟩ := (fit a).win c
    le_iSup_of_le i (Bl_antitone hi)
  refine (hides_below hf hM fit hides all hb mem _).trans ?_
  cases z
  · refine ((rows.rows_first (b := b) hf le hM.space).step (fun a (ξ : ∀ c, MaskCoins (M a c)) y =>
      Twin.view 1 (Function.update (k₀ a) false y.1) (fun r => y.2 (r.map Prod.snd))
        fun c => maskProducts (M a c) (1 + Twin.sideOf (Twin.rowLaw c.1)) 0 (ξ c)) (.pi (by ptime) hM.coins)
      (by ptime [ptime_view])).congr (fun a => law_congr fun ω => Twin.view_congr _ ?_ ?_) fun a => ?_
    · rintro (_ | _) h
      exacts [rfl, absurd h (by decide)]
    · rintro (_ | ⟨_ | _, y⟩) h
      exacts [rfl, rfl, absurd h (by simp only [Twin.rowLaw]; decide)]
    · rw [show (Draw.step (w a) (κ a) (A a) (D a)).space = _ from (Twin.rowSpace_eq (a := w a) (D := D a) none).symm]
      exact law_eq_of_inverse (fun q => (q.2.1, q.2.2.1, Option.rec q.1 q.2.2.2))
        (fun p => (p.2.2 none, p.1, p.2.1, fun y => p.2.2 (some y)))
        (right := fun p => Prod.ext rfl (Prod.ext rfl (funext fun i => by cases i <;> rfl)))
  · refine ((rows.rows_second hf le hM.space hb fun a y => Bl.mono (mem a) ((good a).own_cof y)).step
      (fun a (ξ : ∀ c, MaskCoins (M a c)) y =>
        Twin.view 0 (Function.update (k₀ a) true y.1) (fun r => r.elim 0 fun x => y.2 x.2)
          fun c => maskProducts (M a c) (0 + Twin.sideOf (Twin.rowLaw c.1)) 0 (ξ c)) (.pi (by ptime) hM.coins)
      (by ptime [ptime_view])).congr (fun a => law_congr fun ω => Twin.view_congr _ ?_ ?_) fun a => ?_
    · rintro (_ | _) h
      exacts [absurd h (by decide), rfl]
    · rintro (_ | ⟨_ | _, y⟩) h
      exacts [absurd h (by simp only [Twin.rowLaw]; decide), absurd h (by simp only [Twin.rowLaw]; decide), rfl]
    · exact law_eq_of_unif Prod.snd (law_snd id) fun q => Prod.ext (by simp [Twin.view, Twin.sideOf]) rfl

omit all hb mem in
/-- **A split mask hides its cofactor** if the masks below do and the rows of both generators look uniform. The views
for the cofactor b and for the cofactor 0 both look like the ideal view. -/
theorem stepMask_hides (rows : TwinHides e κ f) (hD : UDraw e fun a => Draw.step (w a) (κ a) (A a) (D a)) :
    MaskHides e fun a => stepMask (good a) (fit a) (inj a) (new a) (f a) (M a) := fun t => by
  obtain ⟨k₀, hk₀⟩ := exists_computed_coins hf.keys
  obtain ⟨z, rfl⟩ : ∃ z, t = Twin.sideOf z := (F2.eq_zero_or_one t).elim (⟨true, ·⟩) (⟨false, ·⟩)
  have one := ptree_ext (e := e) (ι := fun a => Bl (w a).cof)
  have two := one.ext_map fun a => DrawChild (Name a) (Col a) (Mask a)
  have space : Coins (ext e fun a => Bl (w a).cof) fun p => (Draw.step (w p.1) (κ p.1) (A p.1) (D p.1)).space :=
    (Coins.subspace (uMask_step hf hM fit good inj new hD).space (by have := hf.points; ptime)).weaken
  have hZ := hf.points
  have main {b} (hb : PTime (ext e fun a => Bl (w a).cof) b) (mem) :=
    hides_step (w := fun p : Σ a, Bl (w a).cof => w p.1) (f := fun p => f p.1) (M := fun p => M p.1)
      (κ := fun p => κ p.1) (hf.pull _ one) (hM.pull _ two) (fun p => fit p.1) (fun p => good p.1)
      (hides.pull Extends.fst.ext_map)
      (hD.snd.listed.pull _ one) hb mem ⟨Secure.weaken rows.first, Secure.weaken rows.second⟩ hk₀.weaken z
  refine secure_resample (φ := fun p u => Twin.sideOf z • (u.1 : Table (X p.1)))
    (f := fun p ω => Twin.sideOf z • maskValue (stepMask (good p.1) (fit p.1) (inj p.1) (new p.1) (f p.1) (M p.1)) ω)
    ((main PTime.var.subtypeVal fun p => p.2.2).congr (fun p => law_congr fun ω => ?_) fun _ => rfl)
    ((main (b := fun _ => 0) (.lam (hZ.pull _ one) (.const 0)) fun _ => zero_mem _).congr
      (fun p => law_congr fun ω => ?_) fun _ => rfl)
    space (by clear main; ptime) <;>
  simp only [maskValue, maskProducts, stepMask, Symbols.value_eq_aeval, ← MvPolynomial.aeval_eq_eval, Twin.map_mask,
    Twin.map_fst, MvPolynomial.aeval_X, Option.elim'_some, Option.elim'_none]

end NoAdvice.Shifts
