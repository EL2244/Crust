import ThreeXors.Compression.RunningTime.CodingNoiseIndices
import ThreeXors.IndependentFactors.RunningTime.WindowsOfSplitMasks
import ThreeXors.IndependentFactors.Shifts.Reduction.ValidErrorTerms
import Foundations.PolyTime.Search.Guard

/-! # Computing with classes, holders and colors

Root classes (`RC`, Definition 26.5), holders of codes (`Owner`, Definition 26.9) and the wires of the decryption
circuit (`SlotW`, Construction 26.12) are encoded as binary trees: the number of the constructor, followed by its
arguments. Each constructor then takes polynomial time, and so does a case distinction. It follows that the colors of
classes and holders are computable in polynomial time. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Unif Time

section
variable {R t : ℕ} {Ty W₀ W₁ : Type} [Coded Ty] [Coded W₀] [Coded W₁]

/-- The encoding of a root class. -/
noncomputable def RC.code : RC R → Unif.Tree
  | .cell V a h => tagged 0 (enc (V, a, h))
  | .real => tagged 1 .nil
  | .copy h => tagged 2 (enc h)
  | .shift => tagged 3 .nil
  | .lane => tagged 4 .nil
  | .rek h i a b => tagged 5 (enc (h, i, a, b))
  | .item i a => tagged 6 (enc (i, a))
  | .ren h i j p => tagged 7 (enc (h, i, j, p))
  | .nrm h i => tagged 8 (enc (h, i))
  | .shr i r => tagged 9 (enc (i, r))
  | .cp i => tagged 10 (enc i)
noncomputable instance : Coded (RC R) :=
  ⟨RC.code, fun x y => by cases x <;> cases y <;> simp [RC.code, enc_injective.eq_iff]⟩

/-- The encoding of a holder of codes. -/
noncomputable def Owner.code : Owner R Ty → Unif.Tree
  | .cls c => tagged 0 (enc c)
  | .ren h i j p => tagged 1 (enc (h, i, j, p))
  | .sh i => tagged 2 (enc i)
  | .stair i => tagged 3 (enc i)
  | .pl h i => tagged 4 (enc (h, i))
noncomputable instance : Coded (Owner R Ty) :=
  ⟨Owner.code, fun x y => by cases x <;> cases y <;> simp [Owner.code, enc_injective.eq_iff]⟩

/-- The encoding of a wire of the decryption circuit. -/
noncomputable def SlotW.code : SlotW W₀ W₁ t → Unif.Tree
  | .dc w => tagged 0 (enc w)
  | .pad i w => tagged 1 (enc (i, w))
  | .inp i => tagged 2 (enc i)
  | .sel => tagged 3 .nil
  | .stop => tagged 4 .nil
noncomputable instance : Coded (SlotW W₀ W₁ t) :=
  ⟨SlotW.code, fun x y => by cases x <;> cases y <;> simp [SlotW.code, enc_injective.eq_iff]⟩

end

variable {α : Type} {e : α → Unif.Tree} {R t : α → ℕ} {Ty W₀ W₁ β : α → Type} [∀ a, Coded (Ty a)] [∀ a, Coded (W₀ a)]
  [∀ a, Coded (W₁ a)] [∀ a, Coded (β a)]

@[ptime] theorem RC.ptime_cell {x0 : α → Noise.Sym} {x1 : α → Bool} {x2 : ∀ a, Fam (R a)} (h0 : PTime e x0)
    (h1 : PTime e x1) (h2 : PTime e x2) :
    PTime e fun a => (.cell (x0 a) (x1 a) (x2 a) : RC (R a)) := .tagged 0 (h0.pair (h1.pair h2))
@[ptime] theorem RC.ptime_real : PTime e fun a => (.real : RC (R a)) := PTree.const _
@[ptime] theorem RC.ptime_copy {x0 : ∀ a, Fam (R a)} (h0 : PTime e x0) : PTime e fun a => (.copy (x0 a) : RC (R a)) :=
  .tagged 2 h0
@[ptime] theorem RC.ptime_shift : PTime e fun a => (.shift : RC (R a)) := PTree.const _
@[ptime] theorem RC.ptime_lane : PTime e fun a => (.lane : RC (R a)) := PTree.const _
@[ptime] theorem RC.ptime_rek {x0 : ∀ a, Fam (R a)} {x1 : α → ℕ} {x2 : α → Bool} {x3 : ∀ a, Fam (R a)}
      (h0 : PTime e x0) (h1 : PTime e x1) (h2 : PTime e x2) (h3 : PTime e x3) :
    PTime e fun a => (.rek (x0 a) (x1 a) (x2 a) (x3 a) : RC (R a)) := .tagged 5 (h0.pair (h1.pair (h2.pair h3)))
@[ptime] theorem RC.ptime_item {x0 : α → ℕ} {x1 : α → Bool} (h0 : PTime e x0) (h1 : PTime e x1) :
    PTime e fun a => (.item (x0 a) (x1 a) : RC (R a)) := .tagged 6 (h0.pair h1)
@[ptime] theorem RC.ptime_ren {x0 : ∀ a, Fam (R a)} {x1 : α → ℕ} {x2 : α → ℕ} {x3 : α → Bool} (h0 : PTime e x0)
    (h1 : PTime e x1) (h2 : PTime e x2) (h3 : PTime e x3) :
    PTime e fun a => (.ren (x0 a) (x1 a) (x2 a) (x3 a) : RC (R a)) := .tagged 7 (h0.pair (h1.pair (h2.pair h3)))
@[ptime] theorem RC.ptime_nrm {x0 : ∀ a, Fam (R a)} {x1 : α → ℕ} (h0 : PTime e x0) (h1 : PTime e x1) :
    PTime e fun a => (.nrm (x0 a) (x1 a) : RC (R a)) := .tagged 8 (h0.pair h1)
@[ptime] theorem RC.ptime_shr {x0 : α → ℕ} {x1 : α → ℕ × DrawRole} (h0 : PTime e x0) (h1 : PTime e x1) :
    PTime e fun a => (.shr (x0 a) (x1 a) : RC (R a)) := .tagged 9 (h0.pair h1)
@[ptime] theorem RC.ptime_cp {x0 : α → ℕ} (h0 : PTime e x0) : PTime e fun a => (.cp (x0 a) : RC (R a)) := .tagged 10 h0

/-- A function of a computable root class is computable if it is so in the case of each constructor. -/
theorem RC.ptimeCases {y : ∀ a, RC (R a)} {f : ∀ a, RC (R a) → β a} (hy : PTime e y)
    (h0 : PTime (sub (ext e fun a => Noise.Sym × Bool × Fam (R a)) fun p => y p.1 = .cell p.2.1 p.2.2.1 p.2.2.2)
      fun p => f p.1.1 (.cell p.1.2.1 p.1.2.2.1 p.1.2.2.2))
    (h1 : PTime (sub e fun a => y a = .real) fun p => f p.1 .real)
    (h2 : PTime (sub (ext e fun a => Fam (R a)) fun p => y p.1 = .copy p.2) fun p => f p.1.1 (.copy p.1.2))
    (h3 : PTime (sub e fun a => y a = .shift) fun p => f p.1 .shift)
    (h4 : PTime (sub e fun a => y a = .lane) fun p => f p.1 .lane)
    (h5 : PTime (sub (ext e fun a => Fam (R a) × ℕ × Bool × Fam (R a))
      fun p => y p.1 = .rek p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      fun p => f p.1.1 (.rek p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2))
    (h6 : PTime (sub (ext e fun _ => ℕ × Bool) fun p => y p.1 = .item p.2.1 p.2.2)
      fun p => f p.1.1 (.item p.1.2.1 p.1.2.2))
    (h7 : PTime (sub (ext e fun a => Fam (R a) × ℕ × ℕ × Bool) fun p => y p.1 = .ren p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      fun p => f p.1.1 (.ren p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2))
    (h8 : PTime (sub (ext e fun a => Fam (R a) × ℕ) fun p => y p.1 = .nrm p.2.1 p.2.2)
      fun p => f p.1.1 (.nrm p.1.2.1 p.1.2.2))
    (h9 : PTime (sub (ext e fun _ => ℕ × (ℕ × DrawRole)) fun p => y p.1 = .shr p.2.1 p.2.2)
      fun p => f p.1.1 (.shr p.1.2.1 p.1.2.2))
    (h10 : PTime (sub (ext e fun _ => ℕ) fun p => y p.1 = .cp p.2) fun p => f p.1.1 (.cp p.1.2)) :
    PTime e fun a => f a (y a) :=
  PFrom.all (.step hy h0 (by tags) <| .step₀ hy h1 (by tags) <| .step hy h2 (by tags) <| .step₀ hy h3 (by tags) <|
      .step₀ hy h4 (by tags) <| .step hy h5 (by tags) <| .step hy h6 (by tags) <| .step hy h7 (by tags) <| .step hy h8
      (by tags) <| .step hy h9 (by tags) <| .step hy h10 (by tags) <| .stop (by tags)) (by tags)

@[ptime] theorem Owner.ptime_cls {x0 : ∀ a, NodeClass (RC (R a)) (Ty a)} (h0 : PTime e x0) :
    PTime e fun a => (.cls (x0 a) : Owner (R a) (Ty a)) := .tagged 0 h0
@[ptime] theorem Owner.ptime_ren {x0 : ∀ a, Fam (R a)} {x1 : α → ℕ} {x2 : α → ℕ} {x3 : α → Bool} (h0 : PTime e x0)
    (h1 : PTime e x1) (h2 : PTime e x2) (h3 : PTime e x3) :
    PTime e fun a => (.ren (x0 a) (x1 a) (x2 a) (x3 a) : Owner (R a) (Ty a)) :=
  .tagged 1 (h0.pair (h1.pair (h2.pair h3)))
@[ptime] theorem Owner.ptime_sh {x0 : α → ℕ} (h0 : PTime e x0) : PTime e fun a => (.sh (x0 a) : Owner (R a) (Ty a)) :=
  .tagged 2 h0
@[ptime] theorem Owner.ptime_stair {x0 : α → ℕ} (h0 : PTime e x0) :
    PTime e fun a => (.stair (x0 a) : Owner (R a) (Ty a)) := .tagged 3 h0
@[ptime] theorem Owner.ptime_pl {x0 : ∀ a, Fam (R a)} {x1 : α → ℕ} (h0 : PTime e x0) (h1 : PTime e x1) :
    PTime e fun a => (.pl (x0 a) (x1 a) : Owner (R a) (Ty a)) := .tagged 4 (h0.pair h1)

/-- A function of a computable holder is computable if it is so in the case of each constructor. -/
theorem Owner.ptimeCases {y : ∀ a, Owner (R a) (Ty a)} {f : ∀ a, Owner (R a) (Ty a) → β a} (hy : PTime e y)
    (h0 : PTime (sub (ext e fun a => NodeClass (RC (R a)) (Ty a)) fun p => y p.1 = .cls p.2)
      fun p => f p.1.1 (.cls p.1.2))
    (h1 : PTime (sub (ext e fun a => Fam (R a) × ℕ × ℕ × Bool) fun p => y p.1 = .ren p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      fun p => f p.1.1 (.ren p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2))
    (h2 : PTime (sub (ext e fun _ => ℕ) fun p => y p.1 = .sh p.2) fun p => f p.1.1 (.sh p.1.2))
    (h3 : PTime (sub (ext e fun _ => ℕ) fun p => y p.1 = .stair p.2) fun p => f p.1.1 (.stair p.1.2))
    (h4 : PTime (sub (ext e fun a => Fam (R a) × ℕ) fun p => y p.1 = .pl p.2.1 p.2.2)
      fun p => f p.1.1 (.pl p.1.2.1 p.1.2.2)) :
    PTime e fun a => f a (y a) :=
  PFrom.all (.step hy h0 (by tags) <| .step hy h1 (by tags) <| .step hy h2 (by tags) <| .step hy h3 (by tags) <| .step
      hy h4 (by tags) <| .stop (by tags)) (by tags)

@[ptime] theorem SlotW.ptime_dc {x0 : ∀ a, W₀ a} (h0 : PTime e x0) :
    PTime e fun a => (.dc (x0 a) : SlotW (W₀ a) (W₁ a) (t a)) := .tagged 0 h0
@[ptime] theorem SlotW.ptime_pad {x0 : ∀ a, Fin (t a)} {x1 : ∀ a, W₁ a} (h0 : PTime e x0) (h1 : PTime e x1) :
    PTime e fun a => (.pad (x0 a) (x1 a) : SlotW (W₀ a) (W₁ a) (t a)) := .tagged 1 (h0.pair h1)
@[ptime] theorem SlotW.ptime_inp {x0 : ∀ a, Fin (t a)} (h0 : PTime e x0) :
    PTime e fun a => (.inp (x0 a) : SlotW (W₀ a) (W₁ a) (t a)) := .tagged 2 h0
@[ptime] theorem SlotW.ptime_sel : PTime e fun a => (.sel : SlotW (W₀ a) (W₁ a) (t a)) := PTree.const _
@[ptime] theorem SlotW.ptime_stop : PTime e fun a => (.stop : SlotW (W₀ a) (W₁ a) (t a)) := PTree.const _

/-- A function of a computable wire is computable if it is so in the case of each constructor. -/
theorem SlotW.ptimeCases {y : ∀ a, SlotW (W₀ a) (W₁ a) (t a)} {f : ∀ a, SlotW (W₀ a) (W₁ a) (t a) → β a}
      (hy : PTime e y)
    (h0 : PTime (sub (ext e fun a => W₀ a) fun p => y p.1 = .dc p.2) fun p => f p.1.1 (.dc p.1.2))
    (h1 : PTime (sub (ext e fun a => Fin (t a) × (W₁ a)) fun p => y p.1 = .pad p.2.1 p.2.2)
      fun p => f p.1.1 (.pad p.1.2.1 p.1.2.2))
    (h2 : PTime (sub (ext e fun a => Fin (t a)) fun p => y p.1 = .inp p.2) fun p => f p.1.1 (.inp p.1.2))
    (h3 : PTime (sub e fun a => y a = .sel) fun p => f p.1 .sel)
    (h4 : PTime (sub e fun a => y a = .stop) fun p => f p.1 .stop) :
    PTime e fun a => f a (y a) :=
  PFrom.all (.step hy h0 (by tags) <| .step hy h1 (by tags) <| .step hy h2 (by tags) <| .step₀ hy h3 (by tags) <|
      .step₀ hy h4 (by tags) <| .stop (by tags)) (by tags)

/-- The wires of the decryption circuit can be listed if those of the label circuit and the pad circuit can. -/
theorem SlotW.listed [∀ a, Fintype (W₀ a)] [∀ a, Fintype (W₁ a)] (h₀ : Unif.Listed e W₀) (h₁ : Unif.Listed e W₁)
    (ht : PTime e t) : Unif.Listed e fun a => SlotW (W₀ a) (W₁ a) (t a) :=
  .of_surjective (ι := fun a => W₀ a ⊕ Fin (t a) × W₁ a ⊕ Fin (t a) ⊕ Bool)
    (f := fun _ => Sum.elim dc (Sum.elim (fun p => pad p.1 p.2) (Sum.elim inp fun z => bif z then stop else sel)))
    (by ptime) (by ptime) fun _ => SlotW.equiv.surjective

/-! ## Colors -/

variable {c : ∀ a, RC (R a)} {h : ∀ a, Fam (R a)} {i s n : α → ℕ} {o : ∀ a, Owner (R a) (Ty a)}

@[ptime] theorem RC.pdec_entry (hc : PTime e c) : PDec e fun a => (c a).Entry := by
  unfold RC.Entry
  ptimes
@[ptime] theorem RC.pdec_old (hh : PTime e h) (hi : PTime e i) (hc : PTime e c) :
    PDec e fun a => (c a).Old (h a) (i a) := by
  unfold RC.Old
  ptimes
@[ptime] theorem Owner.pdec_firstUsedAt (hh : PTime e h) (hi : PTime e i) (ho : PTime e o) :
    PDec e fun a => (o a).FirstUsedAt (h a) (i a) := by
  unfold Owner.FirstUsedAt
  ptimes

variable (hR : PTime e R)
include hR

@[ptime] theorem ptime_colorsFrom (hh : PTime e h) (hi : PTime e i) : PTime e fun a => colorsFrom (h a) (i a) := by
  unfold colorsFrom
  ptime

/-- The list of the colors in which the vertices below a root are opened. -/
@[ptime] theorem RC.ptime_run (hc : PTime e c) : PTime e fun a => (c a).run := by
  unfold RC.run
  ptimes
@[ptime] theorem RC.pdec_valid (hs : PTime e s) (hn : PTime e n) (hc : PTime e c) :
    PDec e fun a => (c a).Valid (s a) (n a) := by
  unfold RC.Valid
  ptimes
@[ptime] theorem ptime_classColor {c : ∀ a, NodeClass (RC (R a)) (Ty a)} (hc : PTime e c) :
    PTime e fun a => classColor (c a) := by
  unfold classColor
  ptime
@[ptime] theorem Owner.ptime_holderColor (hs : PTime e s) (hn : PTime e n) (ho : PTime e o) :
    PTime e fun a => (o a).holderColor (s a) (n a) := by
  unfold Owner.holderColor
  ptimes

end Pke.IndependentFactors.Shift
