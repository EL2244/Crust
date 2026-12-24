import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
import ThreeXors.IndependentFactors.QuadraticGenerator.SettingAndInclusions
import ThreeXors.IndependentFactors.Share.ConditionsOnWindows

/-! # The template, the types and their labels

The part of Section 21.7 that does not depend on the set system. Every wire, box and unknown term gets a name, and its
products are cut by the set of that name, so that cross terms between different names are thin. Objects of different
sorts use different codes, and these form one signature, the `template` (Definition 21.26).

With b stages of sharing, the generator has at most 20b + 36 products (`Ty`). Each factor has a label (`Frame.label`,
Table 2), which will satisfy a short term inside each of its windows. A `Frame` holds the names. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Quad

open Pke.Keys

/-- The six codes of the template: for the items, the gates, the input wires, the intermediate copy of the unknown
terms, and the opening at strings of even and of odd length. -/
inductive Use : Type
  | item | gate | input | join | even | odd
  deriving DecidableEq

instance : Fintype Use := ⟨{.item, .gate, .input, .join, .even, .odd}, fun z => by cases z <;> simp⟩

/-- The template (a form of Definition 21.26). Each of the six codes has a partition and four region codes, where the
paper has one. Each stage of the sharing has four region codes and a bipartition. -/
@[reducible] def template (C : Codes) (b : ℕ) : Codes where
  Region := Use × Option (Fin 3) ⊕ Fin (b + 1) × Fin 4
  Area := C.Area
  Chunk := C.Chunk
  Plain := Fin (b + 1)
  Part := Use
  Cell := Option (Fin 3)

/-- The code of the template for the use `u`. -/
def code (C : Codes) (b : ℕ) (u : Use) : Code (template C b) :=
  ⟨u, .refl _, ⟨fun o => .inl (u, o), fun _ _ h => by simpa using h⟩⟩

/-- The label of Definition 21.26 with the signs `sg` in the six codes and the sign pattern `sf` in the stages. It has
the region `j` in every region code and the primary part in every partition. -/
def label {C : Codes} (b : ℕ) (j : C.Area) (sg : Use → Bool) (sf : ℕ × Option (Fin 4) → Bool) :
    (template C b).Label where
  area _ := j
  half r _ _ := r.elim (fun c => sg c.1) fun c => sf (c.1, some c.2)
  plain i := sf (i, none)
  cell _ := some none

/-- The aggregates of the sharing with `b` stages and the classes `Cl`. Each stage has one for each class and one more,
and the later stages have seven classes. -/
def Letters : ℕ → Type → Type
  | 0, _ => Empty
  | b + 1, Cl => Cl ⊕ Unit ⊕ Letters b (Option (Fin 3 × Bool))

instance Letters.fintype : (b : ℕ) → (Cl : Type) → [Fintype Cl] → Fintype (Letters b Cl)
  | 0, _, _ => inferInstanceAs (Fintype Empty)
  | b + 1, Cl, _ => have := fintype b (Option (Fin 3 × Bool)); inferInstanceAs (Fintype (Cl ⊕ Unit ⊕ _))

/-- The class of a class aggregate, or the mark of any other aggregate (Definition 20.24). -/
def Letters.mark : (b : ℕ) → {Cl : Type} → Letters b Cl → Cl ⊕ ℕ × Option (Fin 3 × Bool)
  | 0, _ => nofun
  | b + 1, _ => Sum.map id (Sum.elim (fun _ => (b, none)) fun t => (mark b t).elim (b, ·) id)

section Fall
variable {Nd X : Type} {C : Codes} [Fintype Nd] [Fintype X] [DecidableEq X] {σ : System Nd C X} (F : Fall σ)

/-- The aggregates of the sharing are the same for every set system and family of products. -/
noncomputable def letters : (b : ℕ) → {P : Pairs X} → {l : ℕ} → (N : P.Names C.Chunk l) → {Cl : Type} →
    [Fintype Cl] → (cls : P.O → Cl) → Letters b Cl ≃ (F.fall b N cls).L
  | 0, _, _, _, _, _, _ => .refl _
  | b + 1, P, _, N, _, _, _ =>
    .sumCongr (.refl _) (.sumCongr (.refl _) (letters b (F.nextNames b N (F.name b N)) (F.nextClass b P)))

/-- The marks of the aggregates are also the same for every set system. -/
theorem mark_letters (b : ℕ) {P : Pairs X} {l : ℕ} (N : P.Names C.Chunk l) {Cl : Type} [Fintype Cl] (cls : P.O → Cl)
    (t : Letters b Cl) : (F.fall b N cls).mark (letters F b N cls t) = Letters.mark b t := by
  induction b generalizing P l Cl with
  | zero => exact t.elim
  | succ b ih =>
    rcases t with _ | _ | t
    exacts [rfl, rfl, congrArg (fun x => Sum.inr (Sum.elim (b, ·) id x)) (ih _ _ t)]

end Fall

/-- A sign for the code of the items and one for the code of the gates. Boxes and unknown terms are sorted into classes
by these. -/
abbrev Signs : Type := Bool × Bool

/-- The kind of a share: its stage, its type and its sign (Definition 20.24). -/
abbrev Kind (b : ℕ) : Type := Fin b × Fin 3 × Bool

/-- The aggregates, in order: those of the opening, of the two copies of the unknown terms, of the sharing, and of the
copy of the shares. An opening or copy has a left and a right aggregate for each class. -/
abbrev Letter (b : ℕ) : Type :=
  (Signs × Bool ⊕ Signs × Bool) ⊕ ((Signs ⊕ Signs) ⊕ (Signs ⊕ Signs)) ⊕ Letters b Unit ⊕ (Kind b ⊕ Kind b)

/-- The types of the generator, which index its products: the three sectors and the aggregates. -/
abbrev Ty (b : ℕ) : Type := Option (Fin 2) ⊕ Letter b

/-- Each stage of the sharing adds at most eight aggregates. -/
theorem card_letters_le (b : ℕ) (Cl : Type) [Fintype Cl] : Fintype.card (Letters b Cl) ≤ Fintype.card Cl + 8 * b := by
  induction b generalizing Cl with
  | zero => exact (@Fintype.card_eq_zero _ _ ⟨nofun⟩).trans_le (Nat.zero_le _)
  | succ b ih =>
    have := ih (Option (Fin 3 × Bool))
    rw [Fintype.card_congr (show Letters (b + 1) Cl ≃ Cl ⊕ Unit ⊕ _ from .refl _)]
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool] at this ⊢
    omega

/-- The generator has at most 20b + 36 products. -/
theorem card_ty_le (b : ℕ) : Fintype.card (Ty b) ≤ 20 * b + 36 := by
  have := card_letters_le b Unit
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool] at this ⊢
  omega

/-- The signs `k` in the codes of the items and the gates, and the sign `s` in the other four codes. -/
def signs (k : Signs) (s : Bool) : Use → Bool
  | .item => k.1
  | .gate => k.2
  | _ => s

/-- The signs for the left (`inl`) or right aggregate of a class if `a = 0`, and those for its cofactor if `a = 1`. -/
def aggregateSigns (l : Signs ⊕ Signs) (a : Fin 2) : Use → Bool :=
  l.elim (signs · (a = 1)) (signs · (a = 0))

/-- Table 2: the signs in the six codes of the label of the factor `a` of a type. -/
def useSign : {b : ℕ} → Ty b → Fin 2 → Use → Bool
  | _, .inl none, a => signs (a = 1, false) false
  | _, .inl (some a'), a => signs (a' = 1, a = 1) false
  | _, .inr (.inl l), a => aggregateSigns (l.map Prod.fst Prod.fst) a
  | _, .inr (.inr (.inl l)), a => aggregateSigns (l.elim id id) a
  | b, .inr (.inr (.inr (.inl t))), a => fun _ => a = 1 ∨ (Letters.mark b t).isRight
  | _, .inr (.inr (.inr (.inr _))), _ => fun _ => true

/-- Table 2: the sign pattern in the stages of the label of the factor `a` of a type. -/
def stageSign : {b : ℕ} → Ty b → Fin 2 → ℕ × Option (Fin 4) → Bool
  | b, .inr (.inr (.inr (.inl t))), a =>
    if a = 0 then (Letters.mark b t).elim (fun _ => Fall.rightSign) Fall.leftSign else Fall.rightSign
  | _, .inr (.inr (.inr (.inr (.inl c)))), a => if a = 0 then Fall.leftSign (c.1, some c.2) else Fall.rightSign
  | _, .inr (.inr (.inr (.inr (.inr c)))), a => if a = 0 then Fall.rightSign else Fall.leftSign (c.1, some c.2)
  | _, _, _ => Fall.rightSign

/-- The term width: every window of the generator contains the set of a term of at most 40 literals. -/
def size : ℕ := 40

/-- The names of a skeleton (Definition 21.27). The literals and the sets `J`, `V` and `Jx` are named by strings of `m`
chunks. For the opening, the name of a wire is written as a string of at most `M` bits, and such a string is named by
`m'` chunks. There are enough regions, `k`, for all the longer names built from these. -/
structure Frame (Nd J V Jx : Type) (C : Codes) (b : ℕ) : Type where
  /-- The number of regions, the lengths of the names of basic elements and of bit strings, and the length of the bit
  strings. -/
  (k m m' M : ℕ)
  /-- A numbering of the regions. -/
  area : C.Area ≃ Fin k
  /-- The region j₀ that all labels of Table 2 have. -/
  area₀ : C.Area
  /-- Two different chunks, which mark the cases of a disjoint union and fill up short names. -/
  tag : Bool ↪ C.Chunk
  wordLit : Naming (Lit Nd (template C b)) C.Chunk m
  wordJ : Naming J C.Chunk m
  wordV : Naming V C.Chunk m
  wordJx : Naming Jx C.Chunk m
  /-- Writes the name of a wire as a bit string. -/
  bits : (Fin (7 * m + 2) → C.Chunk) ↪ Word M
  wordBits : Naming (Word M) C.Chunk m'
  /-- All names fit into the regions. -/
  long : 2 ^ b * (20 * m + 8) + m' + 41 * (m + 1) ≤ k

namespace Frame
variable {Nd J V Jx : Type} {C : Codes} {b : ℕ} (Φ : Frame Nd J V Jx C b)

/-- The length of the name of a component, which bounds the lengths of all other names. -/
def len : ℕ := 2 ^ b * (20 * Φ.m + 8) + Φ.m' + 41 * (Φ.m + 1)

/-- There is a region for each chunk of a name. -/
theorem len_le : Φ.len ≤ Φ.k := Φ.long

/-- The label λ(t, a) of Table 2. Every window of the factor `a` of the type `t` contains the set of a short term that
this label satisfies. -/
def label (t : Ty b) (a : Fin 2) : (template C b).Label := Quad.label b Φ.area₀ (useSign t a) (stageSign t a)

/-- The name, with one chunk for each region, that results from filling up the string of chunks of an element. -/
def name {α : Type} {l : ℕ} (c : Naming α C.Chunk l) : α → C.Area → C.Chunk := c.toName Φ.area (Φ.tag false)

/-- Different elements get different names. -/
theorem name_injective {α : Type} {l : ℕ} (c : Naming α C.Chunk l) (hl : l ≤ Φ.len) :
    Function.Injective (Φ.name c) :=
  c.toName_injective _ _ (hl.trans Φ.len_le)

/-- Names for the two sides. -/
def wordSide : Naming (Fin 2) C.Chunk 1 := (Naming.ofEmbedding Φ.tag).comap finTwoEquiv.toEmbedding

/-- Names for the input wires. -/
def wordPair : Naming (V × V) C.Chunk (Φ.m + Φ.m) := Φ.wordV.prod Φ.wordV

/-- Names for the steps of the opening along strings. A step is named by the string to which it leads. -/
def wordStep : Naming (Step Φ.M) C.Chunk Φ.m' :=
  Φ.wordBits.comap ⟨Step.child, fun _ _ e =>
    Prod.ext (Subtype.ext (List.cons.inj (congrArg Subtype.val e)).2) (List.cons.inj (congrArg Subtype.val e)).1⟩

section Words
variable {Cm : Type} (c : Naming Cm C.Chunk (4 * Φ.m))

/-- Names for the items, given names `c` for the summands of a factor. -/
def wordItem : Naming (Item V Cm) C.Chunk (6 * Φ.m + 1) :=
  (Φ.wordPair.prod (Φ.wordSide.prod c)).pad (Φ.tag false) (by omega)

/-- Names for the gates. -/
def wordGate : Naming (Gate V Cm Jx) C.Chunk (7 * Φ.m + 1) :=
  ((Φ.wordItem c).prod Φ.wordJx).pad (Φ.tag false) (by omega)

/-- Names for the wires. -/
def wordWire : Naming (Wire V Cm Jx) C.Chunk (7 * Φ.m + 2) :=
  (Naming.sum Φ.tag Φ.wordPair (Φ.wordGate c)).pad (Φ.tag false) (by omega)

/-- Names for the boxes. -/
def wordCell : Naming (Cell V Cm Jx) C.Chunk (11 * Φ.m + 4) :=
  ((Naming.sum Φ.tag (Φ.wordItem c) ((Φ.wordGate c).prod (Φ.wordSide.prod c))).option Φ.tag).pad (Φ.tag false)
    (by omega)

/-- Names for the unknown terms. -/
def wordDebt : Naming (Cell V Cm Jx × Wire V Cm Jx) C.Chunk (18 * Φ.m + 6) :=
  ((Φ.wordCell c).prod (Φ.wordWire c)).pad (Φ.tag false) (by omega)

/-- The string of bits along which a box is opened at a wire. -/
def wireBits : Wire V Cm Jx ↪ Word Φ.M := ((Φ.wordWire c).toNames (.refl _) (Φ.tag false) le_rfl).trans Φ.bits

end Words

end Frame

end Pke.IndependentFactors.Quad
