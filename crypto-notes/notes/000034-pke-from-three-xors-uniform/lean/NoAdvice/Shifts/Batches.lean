import NoAdvice.Method.FastTime
import NoAdvice.Shifts.NormalForms
import NoAdvice.Shifts.SharingNotions

/-! # Cancelling one batch of error terms

The aggregates of a batch, and the remainder that it leaves for the next pass, are given by formulas. So they are
computed from the keys of the sharings and the polynomials of the error terms. This is Lemma 19.3(d) of the paper, and
the first half of Lemma 19.5(b). -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Pke.IndependentFactors.Shift Unif Fast Classical

/-- Valid selectors read few bits. -/
theorem tame_eq {S : Ledger} {s : Sel S.toSetting} {i : ℕ} (h : S.IsSel s (2 ^ (i + 2))) (le : i ≤ S.R + 1) :
    tame s = s := ite_eq_left ⟨h.1.trans (Nat.pow_le_pow_right two_pos (by omega)), h.2⟩

/-- The cross term of two targets, as a formula that mentions only selectors which read few bits. -/
theorem crossAt_eq (S : Engine) (u ty) (y y' : S.Tgs u) (π) : S.crossAt u ty y y' π =
    (payeeCases y.1.2).elim
      (fun g => (payeeCases y'.1.2).elim (fun g' => if π = .pair fun a => bif a then g' true else g false
        then S.keys u ty 0 false y * S.keys u ty 0 true y' else 0) fun _ => 0)
      fun s => (payeeCases y'.1.2).elim (fun _ => 0) fun s' => ∑ e, ∑ e',
        if π = .sel ((tame s).both e (tame s') e') then S.keys u ty e false y * S.keys u ty e' true y' else 0 := by
  obtain ⟨⟨_, g | s⟩, hy⟩ := y <;> obtain ⟨⟨_, g' | s'⟩, hy'⟩ := y'
  iterate 3 rfl
  have le := Nat.le_succ_of_le u.2.pass
  simp only [Engine.crossAt, payeeCases, Sum.elim_inr, tame_eq hy.pay.2 le, tame_eq hy'.pay.2 le]

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {S : α → Engine} [∀ a, (S a).toSetting.IsCoded]
  {u : ∀ a, (S a).Us} {v : ∀ a, (S a).In} {ty : ∀ a, (S a).Ty} {z : α → F2} {b : α → Bool}
  {π : ∀ a, Payee (S a).toSetting}

namespace UEngine
variable (h : UEngine e S)
include h

@[ptime] theorem keys {y : ∀ a, (S a).Tgs (u a)} (hu : PTime e u) (hty : PTime e ty) (hz : PTime e z) (hb : PTime e b)
    (hy : PTime e y) : UPoly e fun a => (S a).keys (u a) (ty a) (z a) (b a) (y a) := by
  unfold Engine.keys Engine.key; shift_time h

@[ptime] theorem copyOf {f : ∀ a, Fam (S a).R} {g : α → Noise.Frame} (hf : PTime e f) (hg : PTime e g) :
    UPoly e fun a => (S a).copyOf (f a) (g a) := by
  unfold Engine.copyOf; shift_time h

@[ptime] theorem descent (hu : PTime e u) : UPoly e fun a => (S a).descent (u a) := by
  unfold Engine.descent Engine.dropped; shift_time h

@[ptime] theorem cross (hu : PTime e u) (hπ : PTime e π) : UPoly e fun a => (S a).cross (u a) (π a) := by
  simp only [Engine.cross, crossAt_eq]; shift_time h

@[ptime] theorem side {j : ∀ a, (S a).Out (v a).1} (hv : PTime e v) (hj : PTime e j) :
    PTime e fun a => (S a).side (v a) (j a) := by
  exact UStair.outSide h.ledger.setting.height hj

@[ptime] theorem cpGroup {o : ∀ a, (S a).Tgs (v a).1 × (S a).Out (v a).1} (hv : PTime e v) (ho : PTime e o) :
    PTime e fun a => (S a).cpGroup (v a) (o a) := by
  exact (UStair.outKind h.ledger.setting.height ho.snd).pair (h.side hv ho.snd)

omit h in
@[ptime] theorem cp {o : ∀ a, (S a).Tgs (v a).1 × (S a).Out (v a).1} {c : ∀ a, (S a).Cp (v a).1} (hv : PTime e v)
    (hty : PTime e ty) (ho : PTime e o) (hc : PTime e c) : PTime e fun a => (S a).cp (v a) (ty a) (o a) (c a) :=
  Root.ptime_cp hv.subtypeVal.subtypeVal hty ho.fst.subtypeVal ho.snd hc

@[ptime] theorem cpSet (hv : PTime e v) (hz : PTime e z) : PTime e fun a => (S a).cpSet (v a) (z a) := by
  have := h.ledger.setting.outs (i := fun a => (v a).1.1.pass) (by ptime)
  have := h.ledger.setting.cps (i := fun a => (v a).1.1.pass) (by ptime)
  unfold Engine.cpSet; ptime

theorem sides (hv : PTime e v) : PTime e fun a => ((S a).share (v a).1 (ty a)).side :=
  have side : PTime e fun a => (S a).side (v a) :=
    .lam (h.ledger.setting.outs (Use.ptime_pass hv.subtypeVal.subtypeVal)) (h.weaken.side hv.weaken .var)
  PTime.congr (f := fun a _ => (S a).side (v a)) (.lam (h.targets hv.subtypeVal) side.weaken)
    fun _ => funext fun _ => Stair.share_side ..

/-- The spaces of the aggregates of a sharing have computed generators. -/
theorem shareSpace {l : α → Option (Fin 3)} (hv : PTime e v) (hty : PTime e ty) (hl : PTime e l) :
    USpan e fun a => ((S a).share (v a).1 (ty a)).space (l a) :=
  have points := pbound_points h.points
  have h := h.ledger
  (h.weaken.sharing (by ptime) (by ptime) PTime.var.subtypeVal).space h.setting.points points (h.targets hv.subtypeVal)
    (.lam h.weaken.setting.shorts (h.weaken.weaken.shLeft (by ptime) (by ptime) (by ptime) .var))
    (.lam ((h.setting.stair (by ptime)).post h.setting.height h.setting.shorts h.setting.nodeSets)
      (UStair.letter .var)) hl

theorem inOut {x : ∀ a, (S a).Snd} {y : ∀ a, (S a).Tgs (v a).1} (hx : PTime e fun a => x a (v a)) (hv : PTime e v)
    (hty : PTime e ty) (hz : PTime e z) (hb : PTime e b) (hy : PTime e y) :
    UPoly e fun a => Engine.inOut (x a) (v a) (ty a) (z a) (b a) (y a) := by
  unfold Engine.inOut Forest.openRight Forest.openLeft Engine.cpNode; shift_time h

end UEngine

/-- The sharings of all the uses in the chain of the inputs are computed. -/
structure UPrint (e : α → Unif.Tree) (μ : ∀ a, Print (S a) 0 1) [∀ a u ty y, Coded (((μ a).maps u ty).K y)] : Prop where
  engine : UEngine e S
  sharings : USharing (ext e fun a => (S a).In × (S a).Ty) fun p => (μ p.1).maps p.2.1 p.2.2

namespace UPrint
variable {μ : ∀ a, Print (S a) 0 1} [∀ a u ty y, Coded (((μ a).maps u ty).K y)] (h : UPrint e μ) {κ : ∀ a, (μ a).SKey}
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UPrint e' fun a => μ (φ a) :=
  ⟨h.engine.pull φ hφ, h.sharings.pull _ (hφ.ext_map fun a => (S a).In × (S a).Ty)⟩

theorem weaken {ι : α → Type} [∀ a, Coded (ι a)] : UPrint (ext e ι) fun p => μ p.1 := h.pull _ ptree_ext

theorem sharing (hv : PTime e v) (hty : PTime e ty) : USharing e fun a => (μ a).maps (v a) (ty a) :=
  h.sharings.pull (fun a => ⟨a, v a, ty a⟩) (hv.pair hty).ptree_ext

theorem coins : Coins e fun a => (μ a).SKey :=
  .pi h.engine.inputs (.pi h.weaken.engine.ledger.setting.types
    (.pi (h.weaken.weaken.engine.targets PTime.var.weaken.subtypeVal)
      (h.weaken.weaken.sharing PTime.var.weaken .var).coins))

variable (hκ : PTime e κ)
include hκ

section Inputs
variable {y : ∀ a, (S a).Tgs (v a).1} {o : ∀ a, (S a).Tgs (v a).1 × (S a).Out (v a).1} (hv : PTime e v)
include hv

omit hκ in
theorem put {f : ∀ a, Poly (S a).X ((S a).SIdx (v a).1.1.pass)} (hty : PTime e ty) (hy : PTime e y) (hf : UPoly e f) :
    UPoly e fun a => Print.put (v a) (ty a) (y a) (f a) :=
  UPoly.aeval h.engine.points ((h.engine.weaken (ι := fun a => (S a).SIdx (v a).1.1.pass)).sym (.pair
    (Root.ptime_shr hv.weaken.subtypeVal.subtypeVal hty.weaken hy.weaken.subtypeVal .var) .nil)) hf

@[ptime] theorem fst (hty : PTime e ty) (ho : PTime e o) : UPoly e fun a => (μ a).fst (κ a) (v a) (ty a) (o a) :=
  h.put hv hty ho.fst ((h.sharing hv hty).fst ho.fst (by ptime) ho.snd)

@[ptime] theorem snd (hty : PTime e ty) (ho : PTime e o) : PTime e fun a => (μ a).snd (κ a) (v a) (ty a) (o a) :=
  (h.sharing hv hty).snd ho.fst (by ptime) ho.snd

@[ptime] theorem shLetter {l : α → Option (Fin 3)} (hty : PTime e ty) (hl : PTime e l) :
    UPoly e fun a => (μ a).shLetter (κ a) (v a) (ty a) (l a) := by
  have engine := h.engine
  refine .optionCases (f := fun a => (μ a).shLetter (κ a) (v a) (ty a)) hl
    (.sum (.univ (engine.targets hv.subtypeVal)) (.add (by ptime) (h.weaken.put hv.weaken hty.weaken .var ?_)))
    (.sum (.univ (engine.weaken.targets hv.weaken.subtypeVal)) (.add (.mul engine.weaken.weaken.points
      (h.weaken.weaken.put hv.weaken.weaken hty.weaken.weaken .var ?_) (by ptime))
      (h.weaken.weaken.put hv.weaken.weaken hty.weaken.weaken .var ?_)))
  · exact (h.weaken.sharing hv.weaken hty.weaken).pad .var (by ptime)
  · exact (h.weaken.weaken.sharing hv.weaken.weaken hty.weaken.weaken).mul .var (by ptime) PTime.var.weaken
  · exact (h.weaken.weaken.sharing hv.weaken.weaken hty.weaken.weaken).mask .var (by ptime) PTime.var.weaken

@[ptime] theorem cpLetter {l : α → Fin 3 × F2} (hty : PTime e ty) (hl : PTime e l) :
    UPoly e fun a => (μ a).cpLetter (κ a) (v a) (ty a) (l a) := by
  have engine := h.engine
  have := engine.ledger.setting.outs (i := fun a => (v a).1.1.pass) (by ptime)
  have := engine.ledger.setting.cps (i := fun a => (v a).1.1.pass) (by ptime)
  unfold Print.cpLetter Post.letter Forest.roots; shift_time engine

@[ptime] theorem shRest (hty : PTime e ty) (hy : PTime e y) :
    UPoly e fun a => (μ a).shRest (κ a) (v a) (ty a) (y a) := by
  have engine := h.engine
  have := engine.ledger.setting.outs (i := fun a => (v a).1.1.pass) (by ptime)
  have : PTime (ext e fun _ => Fin 3) fun q =>
      ((μ q.1).maps (v q.1) (ty q.1)).cof (y q.1) (κ q.1 (v q.1) (ty q.1) (y q.1)) q.2 :=
    (h.weaken.sharing hv.weaken hty.weaken).cof hy.weaken (by ptime) .var
  unfold Print.shRest; shift_time engine

@[ptime] theorem inRest (hy : PTime e y) : UPoly e fun a => (μ a).inRest (κ a) (v a) (y a) := by
  have engine := h.engine
  have := engine.ledger.setting.outs (i := fun a => (v a).1.1.pass) (by ptime)
  have := engine.ledger.setting.cps (i := fun a => (v a).1.1.pass) (by ptime)
  unfold Print.inRest Post.foreign Forest.rootsOpened Forest.openRest Engine.cpNode; shift_time engine

end Inputs

variable {y : ∀ a, (S a).Tgs (u a)} (hu : PTime e u)
include hu

@[ptime] theorem out (hty : PTime e ty) (hz : PTime e z) (hb : PTime e b) (hy : PTime e y) :
    UPoly e fun a => (μ a).out (κ a) (u a) (ty a) (z a) (b a) (y a) := by
  have engine := h.engine
  have := engine.ledger.setting.outs (i := fun a => (u a).1.pass) (by ptime)
  exact .dite (by ptime) (engine.restrict.inOut (.lam (by ptime) (.lam (by shift_time engine) (by shift_time engine)))
    hu.restrict
    hty.restrict hz.restrict hb.restrict hy.restrict) (by ptime)

@[ptime] theorem keyLetter (hty : PTime e ty) (hz : PTime e z) (hb : PTime e b) :
    UPoly e fun a => (μ a).keyLetter (κ a) (u a) (ty a) (z a) (b a) := by
  have engine := h.engine
  unfold Print.keyLetter; shift_time engine

@[ptime] theorem tgRest (hy : PTime e y) : UPoly e fun a => (μ a).tgRest (κ a) (u a) (y a) := by
  have engine := h.engine
  unfold Print.tgRest Rekey.rest Post.foreign; shift_time engine

/-- The remainder of a batch is computed from the polynomials of its error terms. -/
theorem rest {A : ∀ a, (S a).Dbt (u a) → (S a).P} (hA : UPoly (ext e fun a => (S a).Dbt (u a)) fun p => A p.1 p.2)
    (hπ : PTime e π) : UPoly e fun a => (μ a).rest (κ a) (u a) (A a) (π a) := by
  have engine := h.engine
  exact engine.toLeaves (.add (.add (.sum (by shift_time engine) (engine.weaken.normRests (A := fun p => A p.1)
    hu.weaken (hA.pull _ (PTree.ext_map ptree_ext _)) .var)) (by shift_time engine)) (engine.cross hu hπ))

end UPrint

end NoAdvice.Shifts
