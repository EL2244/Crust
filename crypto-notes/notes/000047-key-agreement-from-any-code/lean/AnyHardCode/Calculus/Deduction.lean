import AnyHardCode.Calculus.Products

/-! # Natural deduction

A long derivation is easier to read if its premises have names. We write, for example,

    def example : (⋀ i, A i) ⋏ (⋁ i, B i) ⊢ C :=
      derive all & some => some.cases fun i b => rule i ⟮all.at i, b⟯

where `rule i : A i ⋏ B i ⊢ C`. This is only notation. `derive` translates it into the rules of the preceding files, and
nothing that is defined here remains in the result. As in the paper, a premise is copied only to the cases that use it. -/

noncomputable section
namespace AnyHardCode
open Complexity

variable {F : Type} [Field F] [Fintype F] [Coded F] {A B C : Line F}

/-- Inside `derive`, a term of this type stands for a derivation of `A` from the premises. -/
structure Known (A : Line F) : Type

instance : CoeSort (Line F) Type := ⟨Known⟩

namespace Known

/-! ## The four forms that `derive` translates -/

/-- The true line. -/
def nothing : Known (.blank F) := ⟨⟩

/-- A conjunction, written `a & b`. -/
def pair (_ : Known A) (_ : Known B) : Known (A ⋏ B) := ⟨⟩

/-- An application of a rule, written `rule ⟮a⟯`, or `rule ⟮a, b⟯` for a conjunction of premises. -/
def thus (_ : Known A) (_ : A ⊢ B) : Known B := ⟨⟩

/-- An application of a rule that has derivations as arguments. They may use the lines `Γ` that are known outside. -/
def under {I : Type} {X Y : I → Line F} (_ : Known A) (_ : ∀ Γ, (∀ i, Γ ⋏ X i ⊢ Y i) → (Γ ⋏ A ⊢ B))
    (_ : ∀ i, Known (X i) → Known (Y i)) : Known B := ⟨⟩

/-- A function of a conjunction, written `assume a & b => …`. -/
def uncurry {R : Type} (f : Known A → Known B → R) : Known (A ⋏ B) → R := fun _ => f ⟨⟩ ⟨⟩

/-! ## The rules of positive logic -/

variable {ι : Type} [Fintype ι] [Coded ι] {X Y : ι → Line F} {Ξ : Gate F ι}

protected def left (h : Known (A ⋏ B)) : Known A := h.thus left

protected def right (h : Known (A ⋏ B)) : Known B := h.thus right

def inl (h : Known A) : Known (A ⋎ B) := h.thus inLeft

def inr (h : Known B) : Known (A ⋎ B) := h.thus inRight

/-- The same line, described in another way. -/
def cast (h : Known A) (same : A = B) : Known B := h.thus (.ofEq same)

/-- One conjunct. -/
def «at» (h : Known (Line.all X)) (i : ι) : Known (X i) := h.thus (conjunct X i)

/-- One disjunct gives the disjunction. -/
def intro (i : ι) (h : Known (X i)) : Known (Line.any X) := h.thus (disjunct X i)

/-- All the conjuncts, side by side. -/
def all (f : ∀ i, Known (X i)) : Known (Line.all X) :=
  under (X := fun _ => .blank F) nothing (fun _ d => each (B := X) fun i => d i) fun i _ => f i

/-- Reasoning at each input of a conjunction, a disjunction, or any other gate. -/
def map (h : Known (gate Ξ X)) (f : ∀ i, Known (X i) → Known (Y i)) : Known (gate Ξ Y) :=
  h.under (fun _ d => usingIn (A := X) (B := Y) Ξ fun i => d i) f

/-- Case analysis. -/
def cases (h : Known (Line.any X)) (f : ∀ i, Known (X i) → Known C) : Known C :=
  h.under (fun _ d => usingCases (A := X) fun i => d i) f

/-- Two cases. -/
def elim (h : Known (A ⋎ B)) (f : Known A → Known C) (g : Known B → Known C) : Known C :=
  h.under (X := (cond · A B)) (Y := fun _ => C) (fun _ d => usingEither (A := A) (B := B) (d true) (d false)) (Bool.rec g f)

/-- Sending each conjunct to its own input of a gate, and not to the others. -/
def zip (h : Known (Line.all Y)) (h' : Known (gate Ξ X)) : Known (gate Ξ fun i => Y i ⋏ X i) :=
  (h.pair h').thus (distribute Ξ Y X)

/-- Case analysis in which each case looks up its own conjunct in a table. -/
def lookUp (h : Known (Line.any X)) (table : Known (Line.all Y)) (f : ∀ i, Known (X i) → Known (Y i) → Known C) : Known C :=
  (table.zip h).cases fun i => uncurry fun y x => f i x y

end Known

@[inherit_doc] scoped infixl:35 " & " => Known.pair

@[inherit_doc Known.thus] scoped syntax:lead term:lead " ⟮" term,+ "⟯" : term

@[inherit_doc Known.uncurry] scoped syntax:max "assume " term " => " term : term

macro_rules
  | `($rule ⟮$hs,*⟯) => do
    let premises ← (hs.getElems.extract 1).foldlM (fun a b => `($a & $b)) hs.getElems[0]!
    `(Known.thus $premises $rule)

macro_rules
  | `(assume $p & $q => $body) => `(Known.uncurry (assume $p => assume $q => $body))
  | `(assume ($p) => $body) => `(assume $p => $body)
  | `(assume $x => $body) => `(fun $x => $body)

end AnyHardCode
