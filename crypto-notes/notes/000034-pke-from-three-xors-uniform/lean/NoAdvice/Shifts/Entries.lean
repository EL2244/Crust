import NoAdvice.Shifts.Batches
import NoAdvice.Shifts.BothParts

/-! # Entries and aggregates

The first component reveals sums of *entries*. An entry is a message plus some roots that belong to it alone; the paper
calls it a root bundle. Three XORs never has to write an entry down. Here entries and aggregates get codes, and are
listed with their roots. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Pke.IndependentFactors.Shift Unif Classical
open Fast
fold_notions

/-! ## Codes -/
section
variable (S : Whole)

abbrev RenCode : Type := Σ (u : S.Us) (j : S.Pos u), S.Cells u j × Step (S.m u.1.pass) × S.Ty
abbrev NrmCode : Type := Σ u : S.Us, S.Dbt u × Choice (S.Pos u) S.Ty
abbrev CpCode : Type := Σ u : S.In, S.Ty × S.Tgs u.1 × S.Out u.1
abbrev KeyCode : Type := Σ x : {x : S.Us × F2 // x.2 = 0 ∨ x.1.1.chain = .inp}, S.Ty × Bool × S.Tgs x.1.1
abbrev CopyCode : Type := {h : Fam S.R // h ≠ .item} × {g : Noise.Frame // g ≠ none}

/-- The entries, as a plain sum of eight kinds. -/
abbrev EntryCode : Type := RenCode S ⊕ NrmCode S ⊕ CpCode S ⊕ KeyCode S ⊕ CopyCode S ⊕ {g : Noise.Frame // g ≠ none} ⊕
  S.A.chart.Lane × Noise.Sym ⊕ Unit

def toEntry : EntryCode S → S.Entry :=
  Sum.elim (fun x => .ren x.1 x.2.1 x.2.2) <| Sum.elim (fun x => .nrm x.1 x.2) <|
  Sum.elim (fun x => .cp x.1 x.2.1 x.2.2) <| Sum.elim (fun x => .key x.1.1.1 x.2.1 x.1.1.2 x.2.2.1 x.2.2.2 x.1.2) <|
  Sum.elim (fun x => .copy x.1 x.2) <| Sum.elim .real <| Sum.elim (fun x => .cell x.1 x.2) fun _ => .shift

theorem toEntry_bijective : (toEntry S).Bijective := Function.bijective_iff_has_inverse.2 ⟨fun
  | .ren u j o => .inl ⟨u, j, o⟩
  | .nrm u o => .inr (.inl ⟨u, o⟩)
  | .cp u ty o => .inr (.inr (.inl ⟨u, ty, o⟩))
  | .key u ty z b y h => .inr (.inr (.inr (.inl ⟨⟨(u, z), h⟩, ty, b, y⟩)))
  | .copy h g => .inr (.inr (.inr (.inr (.inl (h, g)))))
  | .real g => .inr (.inr (.inr (.inr (.inr (.inl g)))))
  | .cell l V => .inr (.inr (.inr (.inr (.inr (.inr (.inl (l, V)))))))
  | .shift => .inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))),
  by rintro (_ | _ | _ | _ | _ | _ | _ | _) <;> rfl, fun x => by cases x <;> rfl⟩

/-- The aggregates, as a plain sum of six kinds. -/
abbrev LetterCode : Type := (Σ (u : S.Us) (_ : S.Pos u), Bool × Bool × S.Ty) ⊕ (Σ u : S.Us, Choice (S.Pos u) S.Ty) ⊕
  (Σ _ : S.In × S.Ty, Option (Fin 3)) ⊕ (Σ _ : S.In × S.Ty, Fin 3 × F2) ⊕ S.Us × S.Ty × F2 × Bool ⊕ CopyCode S

def toLetter : LetterCode S → S.Letter :=
  Sum.elim (fun x => .ren x.1 x.2.1 x.2.2) <| Sum.elim (fun x => .nrm x.1 x.2) <|
  Sum.elim (fun x => .shr x.1.1 x.1.2 x.2) <| Sum.elim (fun x => .cp x.1.1 x.1.2 x.2) <|
  Sum.elim (fun x => .key x.1 x.2.1 x.2.2.1 x.2.2.2) fun x => .copy x.1 x.2

variable [S.toSetting.IsCoded]

instance : Coded S.Entry := .comap (Equiv.ofBijective _ (toEntry_bijective S)).symm (Equiv.injective _)
instance (S : Engine) [S.toSetting.IsCoded] : Coded S.Letter := .comap _ Engine.Letter.toSum_bijective.1

instance : ∀ x : S.Entry, Coded x.Comp
  | .ren .. => (inferInstance : Coded (RComp S.toSetting))
  | .nrm u o => (inferInstance : Coded ((S.norm u).sets.Comp o.1))
  | .cp u .. => (inferInstance : Coded (S.Cp u.1))
  | .key u ty _ b .. => (inferInstance : Coded (S.Cores (S.plane u.1 ty) b))
  | .copy _ g | .real g => (inferInstance : Coded {o // S.A.IsIdx (.M g) o})
  | .cell l V => (inferInstance : Coded {o // S.A.IsIdx (V.spc (l.1.1, l.2)) o})
  | .shift => (inferInstance : Coded {o // S.A.IsIdx .P o})

theorem enc_toEntry (x : EntryCode S) : enc (toEntry S x) = enc x :=
  congrArg enc ((Equiv.ofBijective _ (toEntry_bijective S)).symm_apply_apply x)

end

/-! ## Case distinctions -/

variable {α : Type} {e : α → Unif.Tree}

section
variable {β ι κ : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] {f : ∀ a, β a → Unif.Tree} {l : ∀ a, ι a → β a}
  {r : ∀ a, κ a → β a}

/-- The value of f at `l i` is computed from i. -/
structure ComputedOn (e : α → Unif.Tree) (f : ∀ a, β a → Unif.Tree) (l : ∀ a, ι a → β a) : Prop where
  time : PTree (ext e ι) fun p => f p.1 (l p.1 p.2)

theorem ComputedOn.sum (hl : ComputedOn e f l) (hr : ComputedOn e f r) : ComputedOn e f fun a => Sum.elim (l a) (r a) :=
  ⟨ptree_sumCases (f := fun p => f p.1 (p.2.elim (l p.1) (r p.1))) hl.time hr.time⟩

theorem ComputedOn.everywhere [∀ a, Coded (β a)] (h : ComputedOn e f l)
    (onto : ∀ a x, ∃ i, l a i = x ∧ enc i = enc x) : PTree (ext e β) fun p => f p.1 p.2 := by
  choose i eq same using onto
  exact (h.time.pull (fun p : Σ a, β a => ⟨p.1, i p.1 p.2⟩)
    (PTree.self.congr fun p => congrArg (Unif.Tree.node (e p.1)) (same ..))).congr
    fun p => congrArg (f p.1) (eq ..).symm

end

variable {S : α → Whole} [∀ a, (S a).toSetting.IsCoded]

/-- A map on entries is computed on each of the eight kinds. -/
theorem ptime_entryCases {β : ∀ a, (S a).Entry → Type} [∀ a x, Coded (β a x)] (f : ∀ a x, β a x)
    (ren : PTime (ext e fun a => RenCode (S a)) fun p => f p.1 (.ren p.2.1 p.2.2.1 p.2.2.2))
    (nrm : PTime (ext e fun a => NrmCode (S a)) fun p => f p.1 (.nrm p.2.1 p.2.2))
    (cp : PTime (ext e fun a => CpCode (S a)) fun p => f p.1 (.cp p.2.1 p.2.2.1 p.2.2.2))
    (key : PTime (ext e fun a => KeyCode (S a))
      fun p => f p.1 (.key p.2.1.1.1 p.2.2.1 p.2.1.1.2 p.2.2.2.1 p.2.2.2.2 p.2.1.2))
    (copy : PTime (ext e fun a => CopyCode (S a)) fun p => f p.1 (.copy p.2.1 p.2.2))
    (real : PTime (ext e fun _ => {g : Noise.Frame // g ≠ none}) fun p => f p.1 (.real p.2))
    (cell : PTime (ext e fun a => (S a).A.chart.Lane × Noise.Sym) fun p => f p.1 (.cell p.2.1 p.2.2))
    (shift : PTime e fun a => f a .shift) : PTime (ext e fun a => (S a).Entry) fun p => f p.1 p.2 := by
  have all : ComputedOn e (fun a x => enc (f a x)) fun a => toEntry (S a) := by
    unfold toEntry
    exact .sum ⟨ren⟩ <| .sum ⟨nrm⟩ <| .sum ⟨cp⟩ <| .sum ⟨key⟩ <| .sum ⟨copy⟩ <| .sum ⟨real⟩ <|
      .sum ⟨cell⟩ ⟨shift.weaken⟩
  exact all.everywhere fun a x => ⟨_, (Equiv.ofBijective _ (toEntry_bijective (S a))).apply_symm_apply x, rfl⟩

/-- A map on aggregates is computed on each of the six kinds. -/
theorem ptime_letterCases {β : α → Type} [∀ a, Coded (β a)] (f : ∀ a, (S a).Letter → β a)
    (ren : PTime (ext e fun a => Σ (u : (S a).Us) (_ : (S a).Pos u), Bool × Bool × (S a).Ty)
      fun p => f p.1 (.ren p.2.1 p.2.2.1 p.2.2.2))
    (nrm : PTime (ext e fun a => Σ u : (S a).Us, Choice ((S a).Pos u) (S a).Ty) fun p => f p.1 (.nrm p.2.1 p.2.2))
    (shr : PTime (ext e fun a => Σ _ : (S a).In × (S a).Ty, Option (Fin 3)) fun p => f p.1 (.shr p.2.1.1 p.2.1.2 p.2.2))
    (cp : PTime (ext e fun a => Σ _ : (S a).In × (S a).Ty, Fin 3 × F2) fun p => f p.1 (.cp p.2.1.1 p.2.1.2 p.2.2))
    (key : PTime (ext e fun a => (S a).Us × (S a).Ty × F2 × Bool)
      fun p => f p.1 (.key p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (copy : PTime (ext e fun a => CopyCode (S a)) fun p => f p.1 (.copy p.2.1 p.2.2)) :
    PTime (ext e fun a => (S a).Letter) fun p => f p.1 p.2 := by
  have all : ComputedOn e (fun a x => enc (f a x)) fun a => toLetter (S a) := by
    unfold toLetter
    exact .sum ⟨ren⟩ <| .sum ⟨nrm⟩ <| .sum ⟨shr⟩ <| .sum ⟨cp⟩ <| .sum ⟨key⟩ ⟨copy⟩
  exact all.everywhere fun a x => ⟨x.toSum, by cases x <;> rfl, rfl⟩

theorem ptime_letter {l : ∀ a, (S a).Letter} (h : PTime e fun a => (l a).toSum) : PTime e l := h

/-! ## Listings -/

namespace UWhole
variable [∀ a s, ((S a).τ.fall s).IsCoded] (h : UWhole e S)
include h

/-- There are polynomially many entries. -/
theorem entries : Unif.Listed e fun a => (S a).Entry := by
  have engine := h.engine
  have := engine.ledger.setting.A.chart.planes
  have := engine.ledger.setting.consts.fam
  have := engine.weaken.ledger.setting.outs (i := fun p : Σ a, (S a).In => p.2.1.1.pass) (by ptime)
  have := (engine.weaken (ι := fun a => (S a).Us)).weaken (ι := fun p => (S p.1).Pos p.2) |>.renOrigins
    PTime.var.weaken .var
  exact .of_surjective (ι := fun a => EntryCode (S a)) (f := fun a => toEntry (S a)) (by shift_time engine)
    (PTree.congr PTime.var fun _ => enc_toEntry ..) fun a => (toEntry_bijective _).2

/-- There are polynomially many aggregates. -/
theorem letters : Unif.Listed e fun a => (S a).Letter := by
  have engine := h.engine
  have := engine.ledger.setting.consts.fam
  exact .of_range (φ := fun _ => Engine.Letter.toSum) (fun _ _ => rfl) (show Unif.Listed e _ by shift_time engine)
    fun _ l => iff_of_true (mem_allOf l) (Engine.Letter.toSum_bijective.2 l)

/-- The roots of an entry are computed. -/
theorem entryRoot : PTime (ext e fun a => (S a).Entry) fun p => p.2.root := by
  have engine := h.engine
  refine ptime_entryCases (fun _ x => x.root) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact PTime.lam (f := fun (p : Σ a, RenCode (S a)) => ((S p.1).ren p.2.1 p.2.2.1).pad p.2.2.2)
      engine.weaken.ledger.setting.rComps (by ptime)
  · exact PTime.lam (f := fun (p : Σ a, NrmCode (S a)) => ((S p.1).norm p.2.1).pad p.2.2)
      (engine.weaken.normComps (by ptime) (by ptime)) (by ptime)
  · exact PTime.lam (f := fun (p : Σ a, CpCode (S a)) => (S p.1).cp p.2.1 p.2.2.1 p.2.2.2)
      (engine.weaken.ledger.setting.cps (by ptime)) (by ptime)
  · exact PTime.lam (engine.weaken.cores (by ptime) (by ptime))
      (Root.ptime_rek (by ptime) (by ptime) (by ptime) (by ptime))
  · exact PTime.lam (engine.weaken.windows (by ptime)) (Root.ptime_copy (by ptime) (by ptime) (by ptime))
  · exact PTime.lam (engine.weaken.windows (by ptime)) (Root.ptime_real (by ptime) (by ptime))
  · exact PTime.lam (engine.weaken.windows (by ptime)) (Root.ptime_cell (by ptime) (by ptime) (by ptime))
  · exact PTime.lam (engine.windows (by ptime)) (Root.ptime_shift (by ptime))

end UWhole
end NoAdvice.Shifts
