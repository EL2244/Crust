import EKEX.Definitions.Rounds

/-! # The rounds of many runs together

In each round Alice relays a code in about half of the runs and chooses one freely in the others. To save bytes, she
passes a random polynomial through the encodings of the relayed codes and takes the free codes from its other values. -/

noncomputable section
namespace EKEX
open Complexity Matrix
open scoped Finset
variable {p : ℕ} [Modulus p]

/-! ## A self-orthogonal code from a header and a body

A code of length `R + 2 g` and dimension `24 + g` is described by a header, which is a self-orthogonal code of length
`R` and dimension 24, and a body, which is any list of field elements. Row `i` of the body has the `R - 24` non-pivot
entries of a vector `y i`, and then numbers `x i j` for `j < i`. -/
namespace Chart
variable {R : ℕ} (header : Code p (Fin R)) (body : ℕ → ZMod p)

/-- The place in the body at which row `i` starts. -/
def start (R i : ℕ) : ℕ := i * (R - 24) + i * (i - 1) / 2

def y (i : ℕ) (k : Fin R) : ZMod p :=
  if echelon header k k = 0 then body (start R i + #{j | j < k ∧ echelon header j j = 0}) else 0

/-- The numbers `x i j` with `j ≥ i` are forced by self-orthogonality. -/
def x (i j : ℕ) : ZMod p :=
  if j < i then body (start R i + (R - 24) + j)
  else if j = i then -(y header body i ⬝ᵥ y header body i) / 2
  else -(y header body i ⬝ᵥ y header body j) - body (start R j + (R - 24) + i)

/-- The vector `u + ∑ a j • l j + ∑ a' j • l' j`, where `l j` is (1, ι) and `l' j` is (1, -ι) / 2 on the `j`-th pair of
coordinates after the first `R`. -/
def vector {I : Type} [Coordinates I] (u : Fin R → ZMod p) (a a' : ℕ → ZMod p) (i : I) : ZMod p :=
  if h : position i < R then u ⟨position i, h⟩ else
    let j := (position i - R) / 2
    if (position i - R) % 2 = 0 then a j + a' j / 2 else ι * (a j - a' j / 2)

/-- The span of the systematic basis. -/
def code (I : Type) [Coordinates I] (g : ℕ) : Code p I :=
  .span (ZMod p) <|
    (Set.range fun i : Fin g => vector (y header body i) (x header body i) (Pi.single i.val 1)) ∪
      (fun u => vector u (fun j => -(y header body j ⬝ᵥ u)) 0) '' header

end Chart

/-! ## Polynomials over the field with p² elements -/

/-- The numbers `x + y √2`, written `⟨x, y⟩`. They form a field, since 2 is not a square modulo `p`. -/
abbrev Quadratic (p : ℕ) : Type := QuadraticAlgebra (ZMod p) 2 0

/-- The evaluation point of run `i`. -/
def evaluationPoint (p i : ℕ) : Quadratic p := ⟨(i % p : ℕ), (i / p : ℕ)⟩

/-- The pairs `f i` are the values of one polynomial of degree below `D` at the evaluation points. -/
def OnPolynomial {V : ℕ} (D : ℕ) (f : Fin V → ZMod p × ZMod p) : Prop :=
  ∃ P : Polynomial (Quadratic p), P.degree < D ∧ ∀ i : Fin V, P.eval (evaluationPoint p i) = ⟨(f i).1, (f i).2⟩

/-- Uniform bodies for `V` runs that lie, entry by entry, on polynomials of degree below `D`, and agree with the
prescribed ones. -/
def interpolate {V L : ℕ} (D : ℕ) (prescribed : Fin V → Option (Fin L → ZMod p × ZMod p)) :
    Law (Fin V → Fin L → ZMod p × ZMod p) :=
  uniformOn fun body => (∀ k, OnPolynomial D fun i => body i k) ∧ ∀ i β, prescribed i = some β → body i = β

namespace Schedule
variable (S : Schedule) (r : ℕ)

/-! ## Alice's messages -/

def headerLength : ℕ := S.length r - 2 * (S.hullDim r - 24)

/-- The number of pairs of field elements in a padded body. -/
def bodyLength : ℕ := (Chart.start (S.headerLength r) (S.hullDim r - 24) + 1) / 2

abbrev Body (p : ℕ) : Type := Fin (S.bodyLength r) → ZMod p × ZMod p

/-- The code of round `r` whose hull has this header and body. -/
def decode (header : Code p (Fin (S.headerLength r))) (β : S.Body r p) : Code p (S.Coord r) :=
  let entry (k : ℕ) : ZMod p :=
    if h : k / 2 < S.bodyLength r then (if k % 2 = 0 then (β ⟨k / 2, h⟩).1 else (β ⟨k / 2, h⟩).2) else 0
  let hull := Chart.code header entry (S.Coord r) (S.hullDim r - 24)
  if S.excess r < 0 then hull else hull.dual

/-- The body of a code, with uniform padding. It is zero for the rare codes that have none. -/
def bodyOf (C : Code p (S.Coord r)) : Law (S.Body r p) :=
  uniformOn fun β => ∃ header, SelfOrthogonal 24 header ∧ S.decode r header β = C

/-- What Alice's message says about one run: the padded body and the commitment. It is left to the encoding to send only as many
bodies as determine the polynomials, and only the header of each code. -/
abbrev Offer (p : ℕ) [Modulus p] : Type := S.Body r p × Commitment p (S.Coord r)

/-- The messages of one run in the rounds before `r`. -/
def Past (p : ℕ) [Modulus p] : ℕ → Type
  | 0 => Unit
  | r + 1 => Past p r × S.Offer r p × S.Reply r p

instance pastBits : ∀ r, Bits (S.Past p r)
  | 0 => (inferInstance : Bits Unit)
  | r + 1 => letI := pastBits r; (inferInstance : Bits (S.Past p r × S.Offer r p × S.Reply r p))

/-- A run just after Alice's message of round `r`. -/
structure State (p : ℕ) [Modulus p] : Type where
  past : S.Past p r
  offer : S.Offer r p
  /-- The opening that Alice has stored, if she made this commitment. It is not sent. -/
  planted : S.Coord r → ZMod p

/-- A new commitment on a code with the body `β`. In a blank one the opening is uniform, and so is the syndrome. -/
def fresh (alice : AliceScript p S.marked) (past : S.Past p r) (β : S.Body r p) : Law (S.State r p) :=
  (randomCode p (Fin (S.headerLength r)) 24).bind fun header =>
  (if alice.relays r then unif (S.Coord r → ZMod p) else law (opening (alice.value r))).map fun z =>
    ⟨past, (β, commit (S.decode r header β) z), z⟩

/-- What happens in one run before Alice's message of round `r + 1`. Bob answers, and if Alice is going to relay, she
prepares the commitment and its body. -/
def exchange (alice : AliceScript p S.marked) (bob : BobScript p S.marked) (s : S.State r p) :
    Law (S.Past p (r + 1) × Option (S.Offer (r + 1) p)) :=
  (S.reply r bob s.offer.2).bind fun m =>
    if alice.relays (r + 1) then
      (S.relay r (alice.value (r + 1)) s.planted m).bind fun B =>
        (S.bodyOf (r + 1) B.code).map fun β => ((s.past, s.offer, m), some (β, B))
    else .pure ((s.past, s.offer, m), none)

variable {V : ℕ}

/-- Alice's message of round `r` for all runs: the relayed codes prescribe their bodies, and the others take theirs from
the polynomials. -/
def send (D : ℕ) (alice : Fin V → AliceScript p S.marked) (before : Fin V → S.Past p r × Option (S.Offer r p)) :
    Law (Fin V → S.State r p) :=
  (interpolate D fun i => (before i).2.map Prod.fst).bind fun body =>
    Law.pi fun i => match (before i).2 with
      | some offer => .pure ⟨(before i).1, offer, 0⟩
      | none => S.fresh r (alice i) (before i).1 (body i)

/-- The runs of a half-batch up to Alice's message of round `r`, with the degree bound `D r` in round `r`. -/
def rounds (D : ℕ → ℕ) (alice : Fin V → AliceScript p S.marked) (bob : Fin V → BobScript p S.marked) :
    ∀ r, Law (Fin V → S.State r p)
  | 0 => S.send 0 (D 0) alice fun _ => ((), none)
  | r + 1 =>
    (rounds D alice bob r).bind fun s =>
      (Law.pi fun i => S.exchange r (alice i) (bob i) (s i)).bind (S.send (r + 1) (D (r + 1)) alice)

end Schedule
end EKEX
