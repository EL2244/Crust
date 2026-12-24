import ThreeXors.IndependentFactors.RunningTime.ListedFamiliesOfSpaces
import ThreeXors.IndependentFactors.RunningTime.ListingErrorTerms
import ThreeXors.IndependentFactors.Shifts.Reduction.AggregatesCoinsAndTables
import Foundations.PolyTime.Calculus.Tactic

/-! # The spaces of the aggregates of the first component

The aggregates in the table of Definition 26.41 can be listed, and generators of their spaces computed, in polynomial
time (`ULedger.uSpaces_firstAggregateSpace`). The six lines of that table are treated separately. Each space is spanned
by the tables that are blind to one of a list of windows, mostly windows of roots. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors.Time

open Pke.Keys Unif

variable {α : Type} {e : α → Unif.Tree} {Nd X I I' : α → Type} {C : α → Codes} [∀ a, (C a).IsCoded] [∀ a, Coded (Nd a)]
  [∀ a, Fintype (Nd a)] [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Coded (I a)]
  [∀ a, Coded (I' a)] {σ : ∀ a, System (Nd a) (C a) (X a)} {b d n l : α → ℕ}

namespace UStair
variable {F : ∀ a, Stair (σ a)} [∀ a, (F a).toFall.IsCoded] (h : UStair e F)
include h

omit h [∀ a, (C a).IsCoded] [∀ a, Coded (X a)] in
/-- The aggregate to which a piece of a post of a symbolic sharing is added. -/
theorem letter {Cl O : α → Type} {κ : ∀ a, ℕ × DrawRole → Cl a} {left : ∀ a, O a → I a → Finset (X a)}
    {right : ∀ a, O a → I' a → Finset (X a)} {nt : ∀ a, O a × (F a).TopProd (I a) → (C a).Area → (C a).Chunk}
    {nm : ∀ a, O a × (F a).Out (n a) (I a) (I' a) → (C a).Area → (C a).Chunk}
    {c : ∀ a, (F a).Post (n a) (I a) (I' a)} (hc : PTime e c) :
    PTime e fun a => ((F a).share (κ a) (n a) (left a) (right a) (nt a) (nm a)).letter (c a) :=
  ptime_stairKind hc.fst.fst.snd

end UStair

omit [∀ a, Coded (I' a)] in
/-- The spaces of the aggregates of a symbolic sharing are computable if its origins can be listed. -/
theorem UOrigin.space {Cl O Sy J Cp Pc : α → Type} {Kd : Type} [Coded Kd] [Finite Kd] [∀ a, Coded (O a)]
    [∀ a, Coded (Sy a)] [∀ a, Coded (J a)] [∀ a, Coded (Cp a)] [∀ a, Coded (Pc a)] [∀ a, Finite (O a)]
    [∀ a, Finite (I a)] [∀ a, Finite (Sy a)] [∀ a, Finite (J a)] [∀ a, Finite (Cp a)] [∀ a, Finite (Pc a)]
    {Z : ∀ a, Sharing (X a) (Cl a) (O a) (I a) (I' a) (Sy a) (J a) (Cp a) Kd (Pc a)}
    (h : UOrigin (ext e O) (fun p => Z p.1) fun p => p.2) (hX : Unif.Listed e X)
    (bd : PBound e fun a => 2 ^ Fintype.card (X a)) (hO : Unif.Listed e O)
    (left : PTime (ext e O) fun p => (Z p.1).α p.2) (letter : PTime e fun a => (Z a).letter) {t : α → Option Kd}
    (ht : PTime e t) : USpan e fun a => (Z a).space (t a) := by
  have up := ptree_ext (e := e) (ι := O)
  refine (USpan.of_forall (U := fun a => (Z a).space) ?_).pull (fun a => ⟨a, t a⟩) ht.ptree_ext
  rintro (_ | k)
  · exact .iSup hO (.iSup left.listed (uSpan_Bl (by ptime) ((bd.pull _ up).pull _ ptree_ext) left.unlam))
  · exact .iSup hO (uSpan_fiber (hX.pull _ up) (bd.pull _ up) letter.weaken h.postF (.const k))

end Pke.IndependentFactors.Time

end

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Unif

variable {α : Type} {e : α → Tree} {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Finite (ι a)] {δ : ∀ a, ι a → Type}
  [∀ a i, Coded (δ a i)] [∀ a i, Finite (δ a i)]

/-- Tuples of bounded length over listed types can be listed. -/
theorem Listed.pi_of_card_le (h : Listed e ι) (h' : Listed (ext e ι) fun p => δ p.1 p.2) {k : ℕ}
    (le : ∀ a, Nat.card (ι a) ≤ k) : Listed e fun a => ∀ i, δ a i :=
  .pi h h' ((h.fun_of_card_le (h.sigma h') le).pbound_card.of_le fun a => Nat.card_le_card_of_injective
    (fun f i => (⟨i, f i⟩ : Σ i, δ a i)) fun _ _ eq => funext fun i => eq_of_heq (Sigma.mk.inj (congrFun eq i)).2)

end Pke.Unif

namespace Pke.IndependentFactors.Shift.Engine.Letter

variable {S : Engine}

/-- The six kinds of aggregates, as a disjoint union. -/
def toSum : S.Letter → (Σ u : S.Us, Σ _ : S.Pos u, Bool × Bool × S.Ty) ⊕ (Σ u : S.Us, Choice (S.Pos u) S.Ty) ⊕
    (Σ _ : S.In × S.Ty, Option (Fin 3)) ⊕ (Σ _ : S.In × S.Ty, Fin 3 × F2) ⊕ (S.Us × S.Ty × F2 × Bool) ⊕
    {h : Fam S.R // h ≠ .item} × {g : Noise.Frame // g ≠ none}
  | ren u j l => .inl ⟨u, j, l⟩
  | nrm u τ => .inr (.inl ⟨u, τ⟩)
  | shr u ty l => .inr (.inr (.inl ⟨(u, ty), l⟩))
  | cp u ty l => .inr (.inr (.inr (.inl ⟨(u, ty), l⟩)))
  | key u ty e a => .inr (.inr (.inr (.inr (.inl (u, ty, e, a)))))
  | copy h g => .inr (.inr (.inr (.inr (.inr (h, g)))))

theorem toSum_bijective : (toSum (S := S)).Bijective :=
  Function.bijective_iff_has_inverse.2 ⟨Sum.elim (fun x => ren x.1 x.2.1 x.2.2) <| Sum.elim (fun x => nrm x.1 x.2) <|
    Sum.elim (fun x => shr x.1.1 x.1.2 x.2) <| Sum.elim (fun x => cp x.1.1 x.1.2 x.2) <|
    Sum.elim (fun x => key x.1 x.2.1 x.2.2.1 x.2.2.2) fun x => copy x.1 x.2,
    by rintro (_ | _ | _ | _ | _ | _) <;> rfl, by rintro (_ | _ | _ | _ | _ | _) <;> rfl⟩

end Pke.IndependentFactors.Shift.Engine.Letter

namespace Pke.IndependentFactors.Time

open Finset Pke.Keys Noise Shift Unif

variable {α : Type} {e : α → Unif.Tree}

/-- A computable family of spaces stays so under any bijection of its indices, since the encoding can move along. -/
theorem USpaces.comp {X ι κ : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, Finite (ι a)]
    [∀ a, Finite (κ a)] {V : ∀ a, κ a → Keys.Sub (X a)} (h : USpaces e V) {φ : ∀ a, ι a → κ a}
    (bij : ∀ a, (φ a).Bijective) : USpaces e fun a i => V a (φ a i) :=
  let ⟨_, hκ, hV⟩ := h
  let _ (a) : Coded (ι a) := .comap (φ a) (bij a).1
  ⟨_, .of_range (φ := φ) (fun _ _ => rfl) hκ fun a k =>
    iff_of_true (mem_allOf k) ((bij a).2 k), hV.pull (fun q : Σ a, ι a => ⟨q.1, φ q.1 q.2⟩) .self⟩

namespace ULedger

variable {S : α → Engine} [∀ a, (S a).toSetting.IsCoded] (h : ULedger e fun a => (S a).toLedger)
  {u : ∀ a, (S a).Us} {ty : ∀ a, (S a).Ty}
include h

/-- The batches can be listed. -/
theorem uses : Unif.Listed e fun a => (S a).Us := h.fewBatch.listed

/-- The batches at the inputs can be listed. -/
theorem inputs : Unif.Listed e fun a => (S a).In := h.uses.subtype (by ptime)

section
variable (hu : PTime e u)
include hu

/-- The bins of a batch can be listed. -/
theorem targets : Unif.Listed e fun a => (S a).Tgs (u a) := (h.fewBin hu.subtypeVal fun a => (u a).2.pass).listed

/-- The unknown terms of a batch can be listed. -/
theorem debts : Unif.Listed e fun a => (S a).Dbt (u a) := (h.fewDebt hu.subtypeVal fun a => (u a).2.pass).listed
omit h in
/-- The positions of the open vertices of a batch can be listed. -/
theorem positions : Unif.Listed e fun a => (S a).Pos (u a) := .fin (by ptime)
omit hu in
/-- The number of these positions is bounded by a constant. -/
theorem positions_le : ∃ k, ∀ a, Nat.card ((S a).Pos (u a)) ≤ k :=
  h.setting.bounded.imp fun _ hc a => (hc a).elim fun _ hc => (Nat.card_fin _).trans_le ((u a).2.rough hc).kind.TN.1

/-- The vertices that a batch opens at one position can be listed. -/
theorem cells {j : ∀ a, (S a).Pos (u a)} (hj : PTime e j) : Unif.Listed e fun a => (S a).Cells (u a) (j a) :=
  (UFew.any (h.debts hu) (.ofOption (by ptime))).listed
end

variable (points : PBound e fun a => 2 ^ Fintype.card (S a).X)
include points

/-- The aggregates of the renaming at one position of a batch. -/
theorem uSpaces_renaming (hu : PTime e u) {j : ∀ a, (S a).Pos (u a)} (hj : PTime e j) :
    USpaces e fun a l => (S a).firstAggregateSpace (.ren (u a) (j a) l) := by
  have := h.cells hu hj
  refine (USpaces.classes (κ := fun a => ((S a).Cells (u a) (j a) × Step ((S a).m (u a).1.pass) × (S a).Ty) ×
      RComp (S a).toSetting) (cls := fun a k => ((S a).ren (u a) (j a)).group k.1)
    (W := fun a k => (S a).rootWin (.ren (u a).1 (j a) k.1.1.1.1 k.1.1.1.2 k.1.2.1 k.1.2.2 k.2)) h.setting.points points
    (by ptime) ((this.prod ((h.setting.steps (by ptime)).prod h.setting.types)).prod h.setting.rComps)
    (by unfold Forest.Rename.group; ptime)
    (h.weaken.rootWin_of (by ptime) fun q => (S q.1).isRoot_ren ..)).congr fun a l => ?_
  rw [iSup_prod]
  exact iSup_congr fun _ => iSup_comm

/-- The aggregates of the normal form of a batch. Their indices and roots have an entry for each position, so we use
that there are boundedly many positions. -/
theorem uSpaces_normalForm (hu : PTime e u) : USpaces e fun a τ => (S a).firstAggregateSpace (.nrm (u a) τ) := by
  obtain ⟨k, le⟩ := h.positions_le (u := u)
  obtain ⟨k', size⟩ := h.setting.law.size
  -- A root of the normal form has a bin near its unknown term and, at each position, a short term and a component.
  have comps {A : Type} {c : A → Unif.Tree} {φ : A → α} (hφ : PTree c fun a => e (φ a)) {d} (hd : PTime c d) :
      Unif.Listed c fun a => ((S (φ a)).normSets (u (φ a))).Comp (d a) := by
    have h := h.pull φ hφ
    have hu := hu.pull φ hφ
    refine .prod ((h.targets hu).subtype (PDec.congr (.and (by ptime) (h.weaken.near (by ptime) (by ptime)
      fun q => (d q.1).2.1.head.use.pass)) fun _ => (S _).mem_near _))
      (.pi_of_card_le (positions hu) (.prod (few_fresh (k := 3 * k' + 6) h.weaken.setting.lits
        (h.weaken.weaken.setting.law.renamingOwn (h.weaken.weaken.renSrc (D := fun q => (S _).win) ?_ ?_ ?_)
          (h.weaken.weaken.renCode (D := fun q => (S _).win) ?_ ?_ ?_) .var)
        (by ptime) fun q => by rw [size]).listed h.weaken.setting.rComps) fun _ => le _) <;> ptime
  -- An aggregate is given by a choice of types at the positions.
  have choices : Unif.Listed e fun a => Choice ((S a).Pos (u a)) (S a).Ty :=
    have := positions hu
    (this.fun_of_card_le h.setting.types.option le).subtype (by ptime)
  exact ⟨_, choices, .iSup (h.weaken.debts hu.weaken) (.iSup (comps (by ptree) .var) (uSpan_Bl (by ptime) (by ptime)
    (h.weaken.weaken.weaken.rootWin_of (by unfold Engine.norm; ptime) fun q =>
      (S _).isRoot_nrm _ (q.1.2, q.1.1.2) q.2)))⟩

variable {v : ∀ a, (S a).In} (hv : PTime e v) (hty : PTime e ty)

include hv hty in
/-- The four aggregates of a sharing. -/
theorem uSpaces_sharing : USpaces e fun a l => (S a).firstAggregateSpace (.shr (v a) (ty a) l) :=
  have h := h.weaken (ι := fun _ => Option (Fin 3))
  ⟨_, .const _, (h.weaken.sharing (by ptime) (by ptime) PTime.var.subtypeVal).space h.setting.points (by ptime)
    (h.targets hv.weaken.subtypeVal)
    (.lam h.weaken.setting.shorts (h.weaken.weaken.shLeft (by ptime) (by ptime) (by ptime) .var))
    (.lam ((h.setting.stair (by ptime)).post h.setting.height h.setting.shorts h.setting.nodeSets)
      (UStair.letter .var)) .var⟩

include hv hty in
/-- The aggregates in which the first factors of the shares are posted. -/
theorem uSpaces_firstFactors : USpaces e fun a l => (S a).firstAggregateSpace (.cp (v a) (ty a) l) := by
  have := h.targets hv.subtypeVal
  have height := h.weaken (ι := fun a => ((S a).Tgs (v a).1 × (S a).Out (v a).1) × (S a).Cp (v a).1) |>.setting.height
  refine (USpaces.classes (κ := fun a => ((S a).Tgs (v a).1 × (S a).Out (v a).1) × (S a).Cp (v a).1)
    (cls := fun a k => (S a).cpGroup (v a) k.1)
    (W := fun a k => (S a).rootWin (.cp (v a).1.1 (ty a) k.1.1.1 k.1.2 k.2)) h.setting.points points (.const _)
    ((this.prod (h.setting.outs (by ptime))).prod (h.setting.cps (by ptime)))
    ((UStair.outKind height PTime.var.fst.snd).pair (UStair.outSide height PTime.var.fst.snd))
    (h.weaken.rootWin (by ptime) (.const 0))).congr fun a l => ?_
  rw [iSup_prod]
  exact iSup_congr fun _ => iSup_comm

/-- The aggregates of the posts under the planted roots. -/
theorem uSpaces_plantedRoots : USpaces e fun a (x : (S a).Us × (S a).Ty × F2 × Bool) =>
    (S a).firstAggregateSpace (.key x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  classical
  have := h.uses
  refine ⟨_, by ptime, USpan.congr (.ite ?_ (.iSup (h.weaken.targets PTime.var.fst)
    (.iSup (h.weaken.weaken.fewKey ?_ ?_).listed (uSpan_Bl ?_ ?_ (h.weaken.weaken.weaken.rootWin ?_ (.const 0))))) .bot)
    fun _ => iSup_eq_if _⟩ <;> (try unfold Engine.key) <;> ptime

/-- All aggregates of the first component can be listed, and generators of their spaces computed, in polynomial time. -/
theorem uSpaces_firstAggregateSpace : USpaces e fun a => (S a).firstAggregateSpace := by
  have up {ι : α → Type} [∀ a, Coded (ι a)] := points.pull _ (ptree_ext (e := e) (ι := ι))
  have pairs := h.inputs.prod h.setting.types
  -- The aggregate for a copy of a frame has the space of that frame.
  have copy : USpaces e fun a (x : {h : Fam (S a).R // h ≠ .item} × {g : Frame // g ≠ none}) =>
      (S a).A.space (.M x.2) :=
    ⟨_, by ptime, .congr (.iSup (h.weaken.setting.A.sized.fewIdx (Spc.ptime_M PTime.var.snd.subtypeVal)).listed
      (uSpan_Bl (by ptime) (by ptime) (h.weaken.weaken.setting.A.ptime_indexWindow PTime.var.subtypeVal)))
        fun _ => iSup_subtype'⟩
  -- The next four kinds are unions over all batches, or over those at the inputs and all types.
  have ren := USpaces.sigma
    (V := fun a u (x : Σ _ : (S a).Pos u, _) => (S a).firstAggregateSpace (.ren u x.1 x.2)) h.uses
    (.sigma (V := fun (q : Σ a, (S a).Us) j l => (S q.1).firstAggregateSpace (.ren q.2 j l)) (positions .var)
      (h.weaken.weaken.uSpaces_renaming (up.pull _ ptree_ext) PTime.var.weaken .var))
  have nrm := USpaces.sigma (V := fun a u τ => (S a).firstAggregateSpace (.nrm u τ)) h.uses
    (h.weaken.uSpaces_normalForm up .var)
  have shr := USpaces.sigma (V := fun a (x : (S a).In × (S a).Ty) l => (S a).firstAggregateSpace (.shr x.1 x.2 l)) pairs
    (uSpaces_sharing (S := fun q : Σ a, (S a).In × (S a).Ty => S q.1) (v := fun q => q.2.1)
      (ty := fun q => q.2.2) h.weaken up (by ptime) (by ptime))
  have cp := USpaces.sigma (V := fun a (x : (S a).In × (S a).Ty) l => (S a).firstAggregateSpace (.cp x.1 x.2 l)) pairs
    (uSpaces_firstFactors (S := fun q : Σ a, (S a).In × (S a).Ty => S q.1) (v := fun q => q.2.1)
      (ty := fun q => q.2.2) h.weaken up (by ptime) (by ptime))
  -- Join the six kinds.
  refine ((ren.sum (nrm.sum (shr.sum (cp.sum ((h.uSpaces_plantedRoots points).sum copy))))).comp
    fun a => Engine.Letter.toSum_bijective (S := S a)).congr ?_
  rintro _ (_ | _ | _ | _ | _ | _) <;> simp only [Engine.Letter.toSum, Sum.elim_inl, Sum.elim_inr]
  rfl

end ULedger

end Pke.IndependentFactors.Time
