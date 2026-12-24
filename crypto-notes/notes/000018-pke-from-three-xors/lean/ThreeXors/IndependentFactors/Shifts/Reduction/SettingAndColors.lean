import ThreeXors.Compression.NoiseSpaces.WindowsAndSpaces
import ThreeXors.IndependentFactors.Shifts.Reduction.CircuitOfCiphertext
import ThreeXors.IndependentFactors.Shifts.RepeatedOpening.OpeningAtOneCut
import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.MasksAlongLevels
import ThreeXors.ThinTables.Windows.DimensionBound
import Foundations.Math.CardEx
import Foundations.Prob.Hits
import Foundations.Prob.Independent
import Foundations.Prob.Sample

/-! # The setting of the reduction (Sections 26.1 and 26.2)

A `Setting` collects what the reduction for invariance under shifts is built from: two noise designs, a generator family
with which tables are opened into trees, a code for each gadget, and the shape of two circuits.

A vertex of a tree must be opened in the codes of the pass that opens it. So each root has a class (`RC`), whose color
sequence says in advance which pass opens the root, which opens its children, and so on. A color is a pair of a track
(`Fam`) and a pass. In a well-colored setting (`Painted`) different gadgets have different codes, so that unions of
their terms are consistent. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset

/-- The root classes, a form of Definition 26.5. The paper merges `cell`, `shift` and `lane` into one class Entry for
each track. -/
inductive RC (R : ℕ) : Type
  /-- A summand of the known table `V` of a noise factor on side `a`, whose induced terms go to the track `h`. -/
  | cell (V : Noise.Sym) (a : Bool) (h : Fam R)
  /-- A summand of a table m_g. It is never opened. -/
  | real
  /-- A summand of the copy of a table m_g that the track `h` opens. -/
  | copy (h : Fam R)
  /-- A summand of the shift of the first component. -/
  | shift
  /-- A link of the noise factors. -/
  | lane
  /-- A root planted on side `a` at pass `i` of a track `h` other than the inputs. It induces terms on `below`. -/
  | rek (h : Fam R) (i : ℕ) (a : Bool) (below : Fam R)
  /-- A root planted on side `a` at pass `i` of the inputs. -/
  | item (i : ℕ) (a : Bool)
  /-- A root of phase `p` in the renaming of open vertex number `j`. -/
  | ren (h : Fam R) (i j : ℕ) (p : Bool)
  /-- A root of a normal form. -/
  | nrm (h : Fam R) (i : ℕ)
  /-- A symbol of a sharing, with its stage and its purpose. -/
  | shr (i : ℕ) (r : ℕ × DrawRole)
  /-- A root under which a share is posted. -/
  | cp (i : ℕ)

/-- The colors of the track `f` for the passes from `a` to `R`. -/
def colorsFrom {R : ℕ} (f : Fam R) (a : ℕ) : List (Fam R × ℕ) := (List.range' a (R + 1 - a)).map (f, ·)

/-- The color sequence of a root class. Its entry number k is the track and pass that open the vertices of depth k. -/
def RC.run {R : ℕ} : RC R → List (Fam R × ℕ)
  | .cell _ _ h => colorsFrom h 1
  | .real => []
  | .copy h => colorsFrom h 1
  | .shift => colorsFrom .inp 1
  | .lane => colorsFrom .inp 1
  | .rek h i _ b => colorsFrom h (max i 1 + 1) ++ colorsFrom b 2
  | .item i _ => colorsFrom .item 2 ++ colorsFrom .inp (max i 1 + 1)
  | .ren h i _ _ => colorsFrom h (max i 1)
  | .nrm h i => colorsFrom h (max i 1)
  | .shr i _ => colorsFrom .inp (max i 1 + 1)
  | .cp i => colorsFrom .inp (max i 1)

/-- The root classes that occur if a monomial has at most `s` open vertices and the sharings have height `n`. -/
def RC.Valid {R : ℕ} (s n : ℕ) : RC R → Prop
  | .rek h i _ b => i ≤ R ∧ h ≠ b
  | .item i _ => i ≤ R
  | .ren _ i j _ => i ≤ R ∧ j < s
  | .nrm _ i => i ≤ R
  | .shr i r => i ≤ R ∧ r.1 ≤ n + 1
  | .cp i => i ≤ R
  | _ => True

/-- The color of a class of vertices, if the color sequence of its root reaches down to it. -/
def classColor {R : ℕ} {Ty : Type} (c : NodeClass (RC R) Ty) : Option (Fam R × ℕ) := c.1.run[c.2.length]?

/-- The holders of codes (Definition 26.9): the parts of the reduction that need literals of their own. -/
inductive Owner (R : ℕ) (Ty : Type) : Type
  /-- A class of vertices, with the source and the code in which they are opened. -/
  | cls (c : NodeClass (RC R) Ty)
  /-- Phase `p` of the renaming of open vertex number `j`, at pass `i` of the track `h`. -/
  | ren (h : Fam R) (i j : ℕ) (p : Bool)
  /-- The code that cuts the bins of pass `i` at the inputs. -/
  | sh (i : ℕ)
  /-- The staircase data of the sharings of pass `i`. -/
  | stair (i : ℕ)
  /-- The code of the noise products at pass `i` of the track `h`. -/
  | pl (h : Fam R) (i : ℕ)

/-- The color of a holder, or `none` for a holder that does not occur. The numbers are as in `RC.Valid`. -/
noncomputable def Owner.holderColor {R : ℕ} {Ty : Type} (s n : ℕ) : Owner R Ty → Option (Fam R × ℕ) := by
  classical
  exact fun
    | .cls c => if c.1.Valid s n then Shift.classColor c else none
    | .ren h i j _ => if i ≤ R ∧ j < s then some (h, max i 1) else none
    | .sh i => if i ≤ R then some (.inp, max i 1) else none
    | .stair i => if i ≤ R then some (.inp, max i 1) else none
    | .pl h i => if i ≤ R then some (h, max i 1) else none

/-- The class is old at pass `i` of the track `h`: its roots are not created at this pass or a later one of this
track. -/
def RC.Old {R : ℕ} (h : Fam R) (i : ℕ) : RC R → Prop
  | .rek h' i' .. | .ren h' i' .. | .nrm h' i' => h' = h → i' < i
  | .item i' _ | .shr i' _ | .cp i' => h = .inp → i' < i
  | _ => True

/-- The holder belongs to pass `i` of the track `h`, or is a class that is not old there. -/
def Owner.FirstUsedAt {R : ℕ} {Ty : Type} (h : Fam R) (i : ℕ) : Owner R Ty → Prop
  | .cls c => ¬c.1.Old h i
  | .ren h' i' .. | .pl h' i' => h' = h ∧ i' = i
  | .sh i' | .stair i' => h = .inp ∧ i' = i

/-- A form of Definition 26.8. It has only the shape of the circuits; the circuits themselves are added in `Whole`. -/
structure Setting : Type 1 where
  /-- The nodes of the set system, and the coordinates. -/
  (Nd X : Type)
  C : Codes
  [finNd : Fintype Nd] [finX : Fintype X] [decX : DecidableEq X]
  /-- The configuration: the set system, the constants and the palette. -/
  w : World Nd C X
  /-- The noise designs. The products of `A` make up the first component, and the factors of `B` the others. -/
  (A B : Sys w)
  /-- The sources, types and components of the generator family. -/
  (Src Ty Cmp : Type)
  [finTy : Fintype Ty] [finCmp : Fintype Cmp]
  /-- The generator family, with which a vertex is opened into its children. -/
  law : CutLaw w.σ Src Ty Cmp
  /-- The source with which the vertices of a class are opened. -/
  src : NodeClass (RC w.p.R) Ty → Src
  /-- The region code that turns their names into cuts. -/
  code : NodeClass (RC w.p.R) Ty → C.Region
  /-- The region codes of the renamings, by track, pass, index and phase. -/
  renCode : Fam w.p.R → ℕ → ℕ → Bool → C.Region
  /-- For each pass, the region code that cuts the bins at the inputs. -/
  shCode : ℕ → C.Region
  /-- For each pass, the staircase data of its sharings. -/
  stair : ℕ → Stair w.σ
  /-- The height of the staircase data. -/
  ht : ℕ
  /-- The positions of the hidden bits, the public bits, and the wires of the label circuit and the pad circuit. -/
  (V Pb W₀ W₁ : Type)
  [finV : Fintype V] [decV : DecidableEq V] [finPb : Fintype Pb] [finW₀ : Fintype W₀] [finW₁ : Fintype W₁]
  /-- A key has `κ` bits, an evaluation point has `π` bits, and the decryption circuits have depth `E`. -/
  (κ π E : ℕ)
  /-- The position of the hidden bit that the reduction tries to find. -/
  v₀ : V
  /-- For each pass, the bounds on the number of open vertices and on the length of the two terms of a header. -/
  (sN wB : ℕ → ℕ)
  /-- The term width of the carrier of an unknown term, by track and pass. -/
  wD : Fam w.p.R → ℕ → ℕ
  /-- The length of the strings along which a pass renames vertices. -/
  m : ℕ → ℕ
  /-- Indices for the products of the pads that the noise factors use. -/
  J : Type
  [finJ : Fintype J] [nonemptyJ : Nonempty J]
  /-- The numbers of the hidden bits in the helper names of the noise factors. -/
  inp : V → ℕ

attribute [instance] Setting.finNd Setting.finX Setting.decX Setting.finTy Setting.finCmp Setting.finV Setting.decV
  Setting.finPb Setting.finW₀ Setting.finW₁ Setting.finJ Setting.nonemptyJ

namespace Setting

variable (T : Setting)

/-- The constants of the configuration. -/
abbrev p : Consts := T.w.p

/-- The number of the last pass. -/
abbrev R : ℕ := T.w.p.R

/-- The set system. -/
abbrev σ : System T.Nd T.C T.X := T.w.σ

/-- The palette, which colors the codes and lists the reference labels. -/
abbrev L : Palette T.p T.Nd T.C := T.w.L

/-- The sheet of the noise design whose products make up the first component. -/
abbrev me : Bool := T.A.me

/-- The number of coordinates. A table has Z = 2^n entries. -/
abbrev n : ℕ := Fintype.card T.X

/-- Tables. -/
abbrev Tb : Type := Table T.X

/-- Terms, in the sense of sets of literals. -/
abbrev LitSet : Type := Finset (Lit T.Nd T.C)

/-- Grids, the short descriptions of windows (Definition 24.7). -/
abbrev GridOf : Type := Grid T.p T.Nd T.C

/-- Carriers: states at the passes 0 and 1, and grids at later passes. -/
abbrev Carriers : Type := Noise.Cont T.p T.Nd T.C

/-- Names of noise products (Definition 24.43). -/
abbrev ProductName : Type := Name T.p T.Nd T.C

/-- Indices of the windows that span the spaces of the noise. -/
abbrev Ix : Type := Noise.WIdx T.p T.Nd T.C

/-- Chunk strings, which serve as names in the codes. -/
abbrev Chunks : Type := T.C.Area → T.C.Chunk

/-- Values of all the hidden bits. -/
abbrev Vec : Type := T.V → F2

/-- Paths in the tree of tables below a root. -/
abbrev Path : Type := List (Role T.Ty × T.Cmp)

/-- Classes of vertices: a root class and a string of roles. -/
abbrev Cl : Type := NodeClass (RC T.R) T.Ty

/-- The depth at which the circuit decrypts the vertices of the selected trees. -/
abbrev d₀ : ℕ := T.R - 1

/-- The top level of the circuit, where the selected trees have been rebuilt up to their roots. -/
abbrev L₀ : ℕ := T.E + 1 + T.d₀

/-- The depth to which the key of a root generates its tree. -/
abbrev depth : ℕ := 2 * T.R + 1

/-- The bound on the number of hidden bits that a junta reads. -/
abbrev t : ℕ := 2 ^ (T.R + 3)

/-- The bound on the number of open vertices in a monomial, over all passes. -/
abbrev s : ℕ := T.sN T.R

/-- Pairs of a label circuit and a pad circuit of the given shape. A label holds R + 2 keys. -/
abbrev Circ : Type := Parts T.Pb T.V T.W₀ (Fin T.π) (Fin T.κ) T.W₁ (Fin (T.R + 2))

/-- The wires of the decryption circuit. -/
abbrev DecWire : Type := SlotW T.W₀ T.W₁ T.t

/-- Terms no longer than a core. They index the windows of the left factors that go into a sharing. -/
abbrev Short : Type := {K : T.LitSet // #K ≤ T.p.nC}

/-- Small sets of nodes of the set system. They index the windows of the right factors that go into a sharing. -/
abbrev NodeSets : Type := Nodes T.Nd T.law.size

/-- The literal lies in the pool of the holder. -/
def InPool : Owner T.R T.Ty → Lit T.Nd T.C → Prop
  | .cls c, l => T.law.own (T.src c) l ∨ OfCode (T.code c) l
  | .ren h i j p, l => OfCode (T.renCode h i j p) l
  | .sh i, l => OfCode (T.shCode i) l
  | .stair i, l => (T.stair i).Own T.ht l
  | .pl h i, l => OfCode (T.L.pl T.me h i) l

/-- The color of a holder in this setting, or `none` if the holder does not occur. -/
noncomputable abbrev col (o : Owner T.R T.Ty) : Option (Fam T.R × ℕ) := o.holderColor T.s T.ht

/-- The literal has the same source as some literal of the holder. -/
def SharesSource (o : Owner T.R T.Ty) (l : Lit T.Nd T.C) : Prop := ∃ l', T.InPool o l' ∧ source l = source l'

/-- The literal is late for the track `h`: its code is first used at pass 1. The passes 0 and 1 share a color, so a term
made at pass 0 has to avoid these literals. -/
def Late (h : Fam T.R) (l : Lit T.Nd T.C) : Prop :=
  ∃ o, T.col o ≠ none ∧ (o.FirstUsedAt h 1 ∨ o = .cls (.copy h, [])) ∧ T.SharesSource o l

/-- The class of the roots that a pass opens last. The products that come out of them are the ones to be planted. -/
def lastOpenedClass : Fam T.R → ℕ → RC T.R
  | .inp, i => .cp i
  | h, i => .nrm h i

/-- The setting is well colored, a form of Definition 26.9: each code has the color of its holder, and different holders
have different codes. -/
structure Painted : Prop where
  /-- The literals of a holder have its color. -/
  colour : ∀ o a l, T.col o = some a → T.InPool o l → T.L.litColor l = some (T.me, a)
  /-- Literals of different holders have different sources. -/
  source_ne : ∀ o o' l l', o ≠ o' → T.col o ≠ none → T.col o' ≠ none → T.InPool o l → T.InPool o' l' →
    source l ≠ source l'
  /-- Different colored classes are opened with different sources of the generator family. -/
  src_inj : Set.InjOn T.src {c | T.col (.cls c) ≠ none}
  /-- The source and the region code of a class do not conflict. -/
  code_apart : ∀ c, T.col (.cls c) ≠ none → Apart (T.law.own (T.src c)) (OfCode (T.code c))
  /-- The literal of stage 0 of each staircase is a mark. -/
  mark : ∀ i ≤ T.R, T.L.mark ((T.stair i).step 0)
  /-- The filtration of each staircase has the right length. -/
  top : ∀ i ≤ T.R, (T.stair i).Λ.B = T.ht + 1
  /-- The stages of a staircase have different sources. -/
  distinct : ∀ i ≤ T.R, (T.stair i).Distinct (T.ht + 1)
  /-- The stages of a staircase use different parts of its partition. -/
  cells : ∀ i ≤ T.R, Set.InjOn (T.stair i).cell {k | k ≤ T.ht}

end Setting

end Pke.IndependentFactors.Shift
