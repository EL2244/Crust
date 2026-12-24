import ThreeXors.Compression.NoiseSystem.ConstantsOfPasses
import ThreeXors.IndependentFactors.QuadraticGenerator.WindowsAtPrescribedCut
import ThreeXors.IndependentFactors.Shifts.Reduction.FinitelyManyCodeOwners

/-! # A signature for all codes

The signature and the configuration of Construction 27.16, in which every gadget gets codes of its own. For simplicity,
all holders of codes get the same supply: one copy of the template of the quadratic generator for each chunk, and one
more from which single codes are taken.

There are two palettes, each with two sheets. The palette `false` is that of the noise, and the palette `true` that of
the coins, which the formal proof obtains from a further use of invariance under shifts. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors.Sig

open Pke.Keys Noise Shift Quad

variable (b : ℕ)

/-- The holders of Definition 26.9 that have a color, and `none` for all the others. The number `b` is the height of the
sharings. -/
abbrev Ow : Type := Option {o : Owner R (Ty b) // o.holderColor s b ≠ none}

noncomputable instance : Fintype (Ow b) := .ofFinite _

/-- Those who get a supply of codes. They are a colored holder, for each palette and sheet; a helper or a sort, for each
sheet; and the two cuts of the noise system. -/
abbrev Holder : Type := Bool × Bool × Ow b ⊕ Bool × (Helper ⊕ Srt) ⊕ Bool

/-- The parts of the partitions: one for each type and a free one, four for codes, one for each sort, and one for each
step of a staircase. -/
abbrev Cell : Type := Option (Ty b) ⊕ Option (Fin 3) ⊕ Srt ⊕ Fin (b + 1)

/-- The region codes of the template: four for each of its six codes, and four for each stage. -/
abbrev Slot : Type := Use × Option (Fin 3) ⊕ Fin (b + 1) × Fin 4

variable (k h : ℕ) [NeZero k]

/-- The copies of the template. Each holder has one for each chunk, and a further one. -/
abbrev TemplateCopy : Type := Holder b × Option (Fin (2 ^ h))

/-- The signature Sig for the height `b`, with `k` regions and chunks of `h` bits. Its sources are those of all the
copies of the template. -/
@[reducible] noncomputable def codes : Codes where
  Region := TemplateCopy b h × Slot b
  Area := Fin k
  Chunk := Fin (2 ^ h)
  Plain := TemplateCopy b h × Fin (b + 1)
  Part := TemplateCopy b h × Use
  Cell := Cell b

variable {b k h}

/-! ## Holders of codes -/

open Classical in
/-- A holder of Definition 26.9 if it has a color, and `none` otherwise. -/
noncomputable def coloredOrNone (o : Owner R (Ty b)) : Ow b :=
  if h : o.holderColor s b ≠ none then some ⟨o, h⟩ else none

/-- The color of a holder, without the sheet. -/
noncomputable def Ow.trackAndPass (o : Ow b) : Option (Fam R × ℕ) := o.bind fun o => o.1.holderColor s b

theorem trackAndPass_coloredOrNone (o : Owner R (Ty b)) : (coloredOrNone o).trackAndPass = o.holderColor s b := by
  by_cases h : o.holderColor s b = none <;> simp [coloredOrNone, Ow.trackAndPass, h]

theorem coloredOrNone_inj {o o' : Owner R (Ty b)} (ho : o.holderColor s b ≠ none)
    (e : coloredOrNone o = coloredOrNone o') : o = o' := by
  have ho' : o'.holderColor s b ≠ none := by rwa [← trackAndPass_coloredOrNone, ← e, trackAndPass_coloredOrNone]
  simpa [coloredOrNone, ho, ho'] using e

namespace Holder

/-- The colored holder `o` on the sheet `c` of the palette `i`. -/
noncomputable abbrev chain (i c : Bool) (o : Owner R (Ty b)) : Holder b := .inl (i, c, coloredOrNone o)

/-- The holder of the region code c⁰ of the helper `g` on the sheet `c`. -/
abbrev low (c : Bool) (g : Helper) : Holder b := .inr (.inl (c, .inl g))

/-- The holder of the codes for the noise factors of the sort `t` on the sheet `c`. -/
abbrev lane (c : Bool) (t : Srt) : Holder b := .inr (.inl (c, .inr t))

/-- The holder of one of the two cuts of the noise system. Its literals are neutral. -/
abbrev free (a : Bool) : Holder b := .inr (.inr a)

/-- The color of a holder in the palette `i`. The holders of the other palette have none. -/
noncomputable def colorInPalette (i : Bool) : Holder b → Option (Bool × Fam R × ℕ)
  | .inl (i', c, o) => if i' = i then o.trackAndPass.map (c, ·) else none
  | .inr _ => none

/-- The flag of a holder (Definition 24.20): a sheet for a helper, and a sheet and a sort for a sort. -/
def helperFlag : Holder b → Option (Bool × Option Srt)
  | .inr (.inl (c, x)) => some (c, x.getRight?)
  | _ => none

theorem colorInPalette_chain (i c : Bool) (o : Owner R (Ty b)) :
    (chain i c o).colorInPalette i = (o.holderColor s b).map (c, ·) := by
  simp [colorInPalette, trackAndPass_coloredOrNone]

/-- Only the colored holders of a palette have a color in it. -/
theorem exists_of_colorInPalette {i : Bool} {x : Holder b} {a} (e : x.colorInPalette i = some a) :
    ∃ c o, x = .inl (i, c, o) := by
  rcases x with ⟨i', c, o⟩ | _
  · obtain rfl : i' = i := by_contra fun ne => by simp [colorInPalette, ne] at e
    exact ⟨c, o, rfl⟩
  · cases e

end Holder

/-- The holder to which a source belongs. -/
def holder : Src (codes b k h) → Holder b := Sum.elim (·.1.1) (Sum.elim (·.1.1) (·.1.1))

/-- The source of the literal `l` belongs to the holder `x`. -/
def Held {Nd : Type} (x : Holder b) (l : Lit Nd (codes b k h)) : Prop := (source l).map holder = some x

/-! ## The codes -/

/-- The four parts for codes. -/
def codeCell : Option (Fin 3) ↪ Cell b := ⟨fun o => .inr (.inl o), fun _ _ e => by simpa using e⟩

/-- The part for step `n` of a staircase. -/
def stepCell (n : ℕ) : Cell b := .inr (.inr (.inr (Fin.ofNat _ n)))

/-- The embedding of the template in the signature as the copy `x`. -/
def copy (x : TemplateCopy b h) : CodeEmb (template (codes b k h) b) (codes b k h) where
  region := .sectR x _
  area := .refl _
  chunk := .refl _
  plain := .sectR x _
  part := .sectR x _
  cell := codeCell

/-- A region code of the holder `x`, for a gadget that needs only one. -/
def mainCode (x : Holder b) : (codes b k h).Region := ((x, none), .inl (.gate, none))

/-- A partition of the holder `x`, for a gadget that needs only one. -/
def mainPart (x : Holder b) : (codes b k h).Part := ((x, none), .item)

/-- One of the six codes in the further copy of the template that belongs to the holder `x`. -/
def codeAt (x : Holder b) (u : Use) : Code (codes b k h) :=
  ⟨((x, none), u), codeCell, ⟨fun o => ((x, none), .inl (u, o)), fun _ _ e => by simpa using e⟩⟩

/-- The source data of the generator family (Definition 21.34), for the colored holders on the sheet `c` of the palette
`i`. -/
def sources (i c : Bool) : Sources (codes b k h) b (Ow b) where
  part := ⟨fun o => mainPart (.inl (i, c, o)), fun _ _ e => by simpa [mainPart] using e⟩
  region := ⟨fun o => ((.inl (i, c, o), none), .inl (.item, none)), fun _ _ e => by simpa using e⟩
  cell := .inl
  copy o a := copy (.inl (i, c, o), some a)
  part_ne _ _ _ _ := by simp [copy, mainPart]
  region_ne _ _ _ _ e := Option.some_ne_none _ (congrArg (·.1.2) e)
  disjoint := fun (_, _) (_, _) ne => by constructor <;> simp_all [copy]

/-- A numbering of the types of the quadratic generator. -/
noncomputable def tyNum (b : ℕ) : Ty b ≃ Fin (Fintype.card (Ty b)) := Fintype.equivFin _

/-- The class of the roots whose opening yields the noise products of a track and a pass. It repeats
`Setting.lastOpenedClass`, which needs a setting. -/
def openedClass : Fam R → ℕ → RC R
  | .inp, i => .cp i
  | f, i => .nrm f i

/-- This class has the color of the noise products that it yields. -/
theorem color_openedClass (f : Fam R) {i : ℕ} (hi : i ≤ R) :
    (Owner.cls (openedClass f i, []) : Owner R (Ty b)).holderColor s b = some (f, max i 1) := by
  have := R_eq
  have first (f : Fam R) : (colorsFrom f (max i 1))[0]? = some (f, max i 1) := by
    rw [colorsFrom, show R + 1 - max i 1 = R - max i 1 + 1 by omega, List.range'_succ]
    rfl
  cases f <;> exact (ite_eq_left hi).trans (first _)

/-! ## The two configurations -/

variable {Nd : Type} (nK : ℕ) (i : Bool) {nI : ℕ} (ids : Fin nI → (codes b k h).Label)

/-- The palette `i` (Definition 24.6), with the reference labels `ids`. A source has the color of its holder. -/
noncomputable def palette : Palette (consts nK) Nd (codes b k h) where
  col v := (holder v).colorInPalette i
  mark l := ∃ p, l = .part true p (stepCell 0)
  mark_not_clash := by
    rintro _ _ ⟨_, rfl⟩ ⟨_, rfl⟩
    simp [Lit.Clash]
  pl c f n := mainCode (.chain i c (.pl f n))
  col_pl c f n hn := (Holder.colorInPalette_chain ..).trans (congrArg _ (ite_eq_left hn))
  cell c f n t := (mainPart (.chain i c (.cls (openedClass f n, []))), .inl (some ((tyNum b).symm (Fin.ofNat _ t))))
  col_cell c f n _ hn := (Holder.colorInPalette_chain ..).trans (congrArg _ (color_openedClass f hn))
  nI := nI
  ids := ids

variable {nK i ids} in
/-- A source with a color in the palette `i` belongs to a colored holder of this palette. -/
theorem exists_holder_of_colored {c v} (hv : (palette (Nd := Nd) nK i ids).Chain c v) :
    ∃ c o, holder v = .inl (i, c, o) :=
  let ⟨_, _, e⟩ := hv
  Holder.exists_of_colorInPalette e

/-- Which of the six codes of a sort is the upper code of its helper of the mode `e`. -/
def upperCodeUse (e : Bool) : Use := bif e then .odd else .even

/-- The helper codes (Definition 24.20). They are the same for both palettes. -/
def helpers : HelperCodes (codes b k h) (palette (Nd := Nd) nK i ids).Chain where
  own v := (holder v).helperFlag
  not_chain _ _ hv := let ⟨_, _, e⟩ := exists_holder_of_colored hv; congrArg Holder.helperFlag e
  low c g := mainCode (.low c g)
  low_inj _ _ _ e := by simpa [mainCode] using e
  own_low _ _ := rfl
  high c g := codeAt (.lane c g.1) (upperCodeUse g.2)
  high_inj := by rintro _ ⟨_, _ | _⟩ ⟨_, _ | _⟩ e <;> simp_all [codeAt, upperCodeUse]
  high_part_inj := by rintro _ ⟨_, _ | _⟩ ⟨_, _ | _⟩ e <;> simp_all [codeAt, upperCodeUse]
  own_high _ _ _ := rfl
  own_high_part _ _ := rfl
  part c := mainPart (.low c default)
  own_part _ := rfl
  cell t := .inr (.inr (.inl t))
  cell_inj _ _ e := by simpa using e

/-- The configuration (Definition 24.21) with the set system `σ` and the palette `i`. -/
@[reducible] noncomputable def world {X : Type} (σ : System Nd (codes b k h) X) : World Nd (codes b k h) X :=
  ⟨consts nK, palette nK i ids, σ, helpers nK i ids, nP⟩

end Pke.IndependentFactors.Sig
