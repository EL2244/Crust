import Choiceless.Construction
import Choiceless.Tests.Programming.Links
/-! A program that finds the twist in the systems without labels, in the manner of Dawar, Richerby and Rossman.

For each `j`, the sum of all the equations is written as a nest of sets, in the unknowns of the edges from number
`j` on. It has one level for each vertex and two sets at each level. An unknown of edge `j` links the sets for `j` with
those for `j + 1`, and at the top level the two unknowns of the edge give the same link. The right-hand sides link the
sets without edges to those with all edges. Going once around these links exchanges two sets if there is a twist. -/
namespace Choiceless.Tests.Twist
open Finset HF FirstOrder
open scoped Classical
noncomputable section

variable (𝔄 : FinStructure (linearWithOrder 2))

def Before (x y : HF 𝔄.Elem) : Prop := Related 𝔄 (.inr .le) ![x, y]
def Occurs (q u : HF 𝔄.Elem) : Prop := Related 𝔄 (.inl (.coeff ⟨1, one_ne_zero⟩)) ![q, u]
def Rhs (γ : ZMod 2) (q : HF 𝔄.Elem) : Prop := Related 𝔄 (.inl (.rhs γ)) fun _ => q

def equations : Finset (HF 𝔄.Elem) := (atoms 𝔄).filter fun q => Rhs 𝔄 0 q ∨ Rhs 𝔄 1 q
def unknowns : Finset (HF 𝔄.Elem) := (atoms 𝔄).filter fun q => ¬(Rhs 𝔄 0 q ∨ Rhs 𝔄 1 q)

/-- The members of `R` that come first. -/
def first (R : Finset (HF 𝔄.Elem)) : Finset (HF 𝔄.Elem) := R.filter fun x => ∀ y ∈ R, Before 𝔄 x y

/-- Take the equations in `Q` with right-hand side `γ` that agree with `q₀` outside `keep`, and
keep what is in `keep`. -/
def parts (Q keep : Finset (HF 𝔄.Elem)) (q₀ : HF 𝔄.Elem) (γ : ZMod 2) : HF 𝔄.Elem :=
  set ((Q.filter fun q => Rhs 𝔄 γ q ∧ ∀ u ∈ unknowns 𝔄, ¬u ∈ keep → (Occurs 𝔄 q u ↔ Occurs 𝔄 q₀ u)).image
    fun q => set (keep.filter fun u => Occurs 𝔄 q u))

/-- The link that the unknown `x` gives at the vertex with the equations `Q`. -/
def edgeLink (Q : Finset (HF 𝔄.Elem)) (x : HF 𝔄.Elem) : Finset (HF 𝔄.Elem) :=
  (Q.filter fun q₀ => ∀ u ∈ unknowns 𝔄, Occurs 𝔄 q₀ u → Before 𝔄 u x → Before 𝔄 x u → u = x).biUnion fun q₀ =>
    link (parts 𝔄 Q ((unknowns 𝔄).filter fun u => Before 𝔄 x u) q₀)
      (parts 𝔄 Q ((unknowns 𝔄).filter fun u => ¬Before 𝔄 u x) q₀)

/-- The sets 1 and 0, which stand for a sum over no edges. -/
def bit {A : Type} (b : ZMod 2) : HF A := if b = 0 then 1 else 0

/-- The link that the right-hand sides give. -/
def twistLink (Q : Finset (HF 𝔄.Elem)) : Finset (HF 𝔄.Elem) :=
  Q.biUnion fun q₀ => link bit (parts 𝔄 Q (unknowns 𝔄) q₀)

/-- The memory holds the equations and unknowns that are still to come, one link `C`, and a link for each unknown. -/
def memory {A : Type} (Q U C L : Finset (HF A)) : HF A := pr (set Q) (pr (set U) (pr (set C) (set L)))

def start : HF 𝔄.Elem :=
  memory (equations 𝔄) (unknowns 𝔄) (link bit bit) ((unknowns 𝔄).image fun x => pr x (set (link bit bit)))

def nextVertex (Q U C L : Finset (HF 𝔄.Elem)) : HF 𝔄.Elem :=
  memory (Q.filter fun q => ¬q ∈ first 𝔄 Q) U (addLinks C (twistLink 𝔄 (first 𝔄 Q)))
    (L.image fun u => pr (fst u) (set (addLinks (snd u).elems (edgeLink 𝔄 (first 𝔄 Q) (fst u)))))

def nextEdge (Q U C L : Finset (HF 𝔄.Elem)) : HF 𝔄.Elem :=
  memory Q (U.filter fun u => ¬u ∈ first 𝔄 U)
    ((L.filter fun u => fst u ∈ first 𝔄 U).biUnion fun u => compose C (snd u).elems) L

def Done (X : HF 𝔄.Elem) : Prop := ¬X = 0 ∧ fst X = 0 ∧ fst (snd X) = 0

def next (X : HF 𝔄.Elem) : HF 𝔄.Elem :=
  if X = 0 then start 𝔄
  else if ¬fst X = 0 then
    nextVertex 𝔄 (fst X).elems (fst (snd X)).elems (fst (snd (snd X))).elems (snd (snd (snd X))).elems
  else if ¬fst (snd X) = 0 then
    nextEdge 𝔄 (fst X).elems (fst (snd X)).elems (fst (snd (snd X))).elems (snd (snd (snd X))).elems
  else X

def Untwisted (X : HF 𝔄.Elem) : Prop := ∀ u ∈ (fst (snd (snd X))).elems, fst u = snd u

/-! ## These functions are expressible -/

variable {V : Type} {f g : ∀ 𝔄 : FinStructure (linearWithOrder 2), (V → HF 𝔄.Elem) → HF 𝔄.Elem}
  {s t s' t' : ∀ 𝔄 : FinStructure (linearWithOrder 2), (V → HF 𝔄.Elem) → Finset (HF 𝔄.Elem)}

theorem before (hf : Expressible f) (hg : Expressible g) : ExpressibleProp fun 𝔄 α => Before 𝔄 (f 𝔄 α) (g 𝔄 α) :=
  .related₂ hf hg
theorem occurs (hf : Expressible f) (hg : Expressible g) : ExpressibleProp fun 𝔄 α => Occurs 𝔄 (f 𝔄 α) (g 𝔄 α) :=
  .related₂ hf hg
theorem rhs (γ : ZMod 2) (hf : Expressible f) : ExpressibleProp fun 𝔄 α => Rhs 𝔄 γ (f 𝔄 α) := .related fun _ => hf

theorem expressible_equations : ExpressibleSet fun 𝔄 (_ : V → HF 𝔄.Elem) => equations 𝔄 :=
  .filter .atoms ((rhs 0 (.var none)).or (rhs 1 (.var none)))
theorem expressible_unknowns : ExpressibleSet fun 𝔄 (_ : V → HF 𝔄.Elem) => unknowns 𝔄 :=
  .filter .atoms ((rhs 0 (.var none)).or (rhs 1 (.var none))).not

theorem expressible_first (hs : ExpressibleSet s) : ExpressibleSet fun 𝔄 α => first 𝔄 (s 𝔄 α) :=
  .filter hs (.forall_mem (hs.rename some) (before (.var (some none)) (.var none)))

theorem expressible_parts (hs : ExpressibleSet s) (ht : ExpressibleSet t) (hf : Expressible f) (γ : ZMod 2) :
    Expressible fun 𝔄 α => parts 𝔄 (s 𝔄 α) (t 𝔄 α) (f 𝔄 α) γ :=
  .set (.image (.filter hs ((rhs γ (.var none)).and (.forall_mem expressible_unknowns
      (.imp (.not (.mem (.var none) (ht.rename (some ∘ some))))
        (.iff (occurs (.var (some none)) (.var none)) (occurs (hf.rename (some ∘ some)) (.var none)))))))
    (.set (.filter (ht.rename some) (occurs (.var (some none)) (.var none)))))

theorem expressible_link {f g : ∀ 𝔄 : FinStructure (linearWithOrder 2), (V → HF 𝔄.Elem) → ZMod 2 → HF 𝔄.Elem}
    (hf : ∀ b, Expressible fun 𝔄 α => f 𝔄 α b) (hg : ∀ b, Expressible fun 𝔄 α => g 𝔄 α b) :
    ExpressibleSet fun 𝔄 α => link (f 𝔄 α) (g 𝔄 α) := .pair ((hf 0).pr (hg 0)) ((hf 1).pr (hg 1))

theorem expressible_bit (b : ZMod 2) :
    Expressible fun (𝔄 : FinStructure (linearWithOrder 2)) (_ : V → HF 𝔄.Elem) => bit b :=
  .ite (.const _) .one .zero

theorem expressible_edgeLink (hs : ExpressibleSet s) (hf : Expressible f) :
    ExpressibleSet fun 𝔄 α => edgeLink 𝔄 (s 𝔄 α) (f 𝔄 α) :=
  have x := hf.rename (W := Option (Option V)) (some ∘ some)
  .biUnion (.filter hs (.forall_mem expressible_unknowns (.imp (occurs (.var (some none)) (.var none))
      (.imp (before (.var none) x) (.imp (before x (.var none)) (.eq (.var none) x))))))
    (expressible_link
      (expressible_parts (hs.rename some) (.filter expressible_unknowns (before x (.var none))) (.var none))
      (expressible_parts (hs.rename some) (.filter expressible_unknowns (before (.var none) x).not) (.var none)))

theorem expressible_twistLink (hs : ExpressibleSet s) : ExpressibleSet fun 𝔄 α => twistLink 𝔄 (s 𝔄 α) :=
  .biUnion hs (expressible_link expressible_bit (expressible_parts (hs.rename some) expressible_unknowns (.var none)))

theorem expressible_memory (hs : ExpressibleSet s) (ht : ExpressibleSet t) (hs' : ExpressibleSet s')
    (ht' : ExpressibleSet t') : Expressible fun 𝔄 α => memory (s 𝔄 α) (t 𝔄 α) (s' 𝔄 α) (t' 𝔄 α) :=
  .pr hs (.pr ht (.pr hs' ht'))

theorem expressible_nextVertex (hs : ExpressibleSet s) (ht : ExpressibleSet t) (hs' : ExpressibleSet s')
    (ht' : ExpressibleSet t') : Expressible fun 𝔄 α => nextVertex 𝔄 (s 𝔄 α) (t 𝔄 α) (s' 𝔄 α) (t' 𝔄 α) :=
  have Q := expressible_first (hs.rename (W := Option V) some)
  expressible_memory (.filter hs (.not (.mem (.var none) Q))) ht
    (hs'.addLinks (expressible_twistLink (expressible_first hs)))
    (.image ht' (.pr (.fst (.var none))
      (.set (.addLinks (.elems (.snd (.var none))) (expressible_edgeLink Q (.fst (.var none)))))))

theorem expressible_nextEdge (hs : ExpressibleSet s) (ht : ExpressibleSet t) (hs' : ExpressibleSet s')
    (ht' : ExpressibleSet t') : Expressible fun 𝔄 α => nextEdge 𝔄 (s 𝔄 α) (t 𝔄 α) (s' 𝔄 α) (t' 𝔄 α) :=
  have U := expressible_first (ht.rename (W := Option V) some)
  expressible_memory hs (.filter ht (.not (.mem (.var none) U)))
    (.biUnion (.filter ht' (.mem (.fst (.var none)) U)) (.compose (hs'.rename some) (.elems (.snd (.var none))))) ht'

theorem expressible_next : Expressible fun 𝔄 α => next 𝔄 (α ()) :=
  have X : Expressible fun (_ : FinStructure (linearWithOrder 2)) α => α () := .var ()
  have bits : ∀ {V : Type}, ExpressibleSet fun (𝔄 : FinStructure (linearWithOrder 2)) (_ : V → HF 𝔄.Elem) =>
    link bit bit := expressible_link expressible_bit expressible_bit
  .ite (.eq X .zero)
    (expressible_memory expressible_equations expressible_unknowns bits
      (.image expressible_unknowns (.pr (.var none) (.set bits))))
    (.ite (.not (.eq X.fst .zero))
      (expressible_nextVertex (.elems X.fst) (.elems X.snd.fst) (.elems X.snd.snd.fst) (.elems X.snd.snd.snd))
      (.ite (.not (.eq X.snd.fst .zero))
        (expressible_nextEdge (.elems X.fst) (.elems X.snd.fst) (.elems X.snd.snd.fst) (.elems X.snd.snd.snd)) X))

theorem expressible_done : ExpressibleProp fun 𝔄 α => Done 𝔄 (α ()) :=
  (ExpressibleProp.eq (.var ()) .zero).not.and (.and (.eq (.fst (.var ())) .zero) (.eq (.fst (.snd (.var ()))) .zero))

theorem expressible_untwisted : ExpressibleProp fun 𝔄 α => Untwisted 𝔄 (α ()) :=
  .forall_mem (.elems (.fst (.snd (.snd (.var ()))))) (.eq (.fst (.var none)) (.snd (.var none)))

end
end Choiceless.Tests.Twist
