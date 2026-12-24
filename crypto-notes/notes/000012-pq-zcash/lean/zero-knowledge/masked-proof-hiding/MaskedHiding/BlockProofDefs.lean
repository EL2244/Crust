import MaskedHiding.TraceDefs
import Reproof.Expectations
/-! The block proof at fed coins.  Definitions only.
What a value may read is the list of arguments of an arbitrary function. -/
open Finset Classical Module
noncomputable section
namespace MaskedHiding
open Reproofs Law

/-- eq(r, i) -/
def eqw {K : Type} [CommRing K] {m : ℕ} (r : Fin m → K) (i : Fin m → Bool) : K :=
  ∏ j, (1 + r j + if i j then 1 else 0)

/-- index sets: 2^m rows, w bit planes; mask words (singles and the entries of the 28 pairs); words of
the first four steps; padded words of the last four steps; clients; slots; low, pad, ring and all other places; pins -/
structure Shape where
  m : ℕ
  w : ℕ
  Mw : Type
  I1 : Type
  I2 : Type
  Cn : Type
  Sl : Type
  Lo : Type
  Pa : Type
  Ri : Type
  Cl : Type
  Jn : Type
  [f1 : Fintype Mw] [f2 : Fintype I1] [f3 : Fintype I2] [f4 : Fintype Cn] [f5 : Fintype Sl]
  [f6 : Fintype Lo] [f7 : Fintype Pa] [f8 : Fintype Ri] [f9 : Fintype Cl] [f10 : Fintype Jn]
attribute [instance] Shape.f1 Shape.f2 Shape.f3 Shape.f4 Shape.f5 Shape.f6 Shape.f7 Shape.f8 Shape.f9
  Shape.f10

namespace Top
variable (s : Shape) (E K In : Type) [Field E] [Field K] [Algebra (ZMod 2) E] [Algebra E K]
  [Algebra (ZMod 2) K]
abbrev Ro := Fin s.m → Bool
abbrev Pl := s.Lo ⊕ s.Pa ⊕ s.Ri ⊕ s.Cl
/-- mask words, (r_a, r_b), f at low, pad and ring places, π -/
abbrev Mask := (s.Mw → K) × (K × K) × (Ro s → s.Lo → E) × (Ro s → s.Pa → E) × (Ro s → s.Ri → E) ×
  (Pl s → K)
/-- words of the first four steps, (a, b), S, padded words of the last four steps -/
abbrev Pub := (s.I1 → K) × (K × K) × (Fin s.w → K) × (s.I2 → K)

/-- the program: basis θ, clients' segments, the forms a_i, b_i in each client, the use of pads -/
structure Prog where
  θ : Basis (Fin s.w) (ZMod 2) E
  l0 : Fin s.w
  θ0 : θ l0 = 1
  cl : In → (s.Mw → K) → K × K → Ro s → s.Cl → E
  ab : In → (s.Mw → K) → K × K → s.Cn → s.Sl → K × K
  i0 : s.Sl
  padRun : s.I1 ↪ s.Mw
  pad2 : s.I2 ↪ s.Pa

/-- all that coins and statement fix -/
structure Coins where
  tv1 : In → s.I1 → K                        -- true values of the first four steps: no mask, by (Rd)
  wc : s.Cn → K                              -- eq weights of clients
  wc1 : ∑ n, wc n = 1
  ws : s.Sl → K                              -- eq(ϱ, i)
  X : Ro s → s.Ri ⊕ s.Cl → K
  σ : Fin s.w → K
  zr : Fin s.m → K
  tv2 : In → (s.Mw → K) → K × K → (Ro s → s.Ri → E) → s.I2 → K   -- true values of the last four steps
  v : Pub s K → K
  lam : Pub s K → s.Pa → K
  z : K
  pr : s.Jn → Fin s.m → K                    -- row coordinates of the pins
  pw : s.Jn → Pl s → K                       -- h[j] = ∑ pw j c * h c
  ηs : s.Jn → K

variable {s E K In} (P : Prog s E K In) (c : Coins s E K In) {T : Type} (ev : T → Pl s → E)

/-- (Rd) for the pair (r_a, r_b): slot i₀ holds it and no other a_i, b_i reads it -/
def Prog.Rd : Prop := ∀ u mw r n, P.ab u mw r n P.i0 = r ∧
  ∀ r' i, i ≠ P.i0 → P.ab u mw r n i = P.ab u mw r' n i

def tab (u : In) (x : Mask s E K) (ρ : Ro s) : Pl s → E :=
  Sum.elim (x.2.2.1 ρ) (Sum.elim (x.2.2.2.1 ρ) (Sum.elim (x.2.2.2.2.1 ρ) (P.cl u x.1 x.2.1 ρ)))
def piR (x : Mask s E K) : Pl s → K := x.2.2.2.2.2
def dot (a b : Pl s → K) : K := ∑ p, a p * b p

def Xf (ρ : Ro s) : Pl s → K := Sum.elim 0 (Sum.elim 0 (c.X ρ))
def A1 (p : Pl s) : K := ∑ ρ, eqw c.zr ρ * ∑ j, c.σ j * Xf c ρ p ^ 2 ^ j.val           -- A'
def D1 (f : Ro s → Pl s → E) (p : Pl s) : K := ∑ ρ, f ρ p • eqw c.zr ρ                 -- D'
def lamf (pb : Pub s K) : Pl s → K := Sum.elim 0 (Sum.elim (c.lam pb) 0)
def A2 (z : K) (pb : Pub s K) (p : Pl s) : K := (1 + z) * A1 c p + z * lamf c pb p       -- A''
def Sv (f : Ro s → Pl s → E) (l : Fin s.w) : K := ∑ ρ, ∑ p, P.θ.repr (f ρ p) l • Xf c ρ p
def opn (f : Ro s → Pl s → E) (ρ : Ro s) (t : T) : E := ∑ p, ev t p * f ρ p
def opnK (h : Pl s → K) (t : T) : K := ∑ p, ev t p • h p
def Rj (f : Ro s → Pl s → E) (ρ : Ro s) (j : s.Jn) : K := ∑ p, f ρ p • c.pw j p
def atPin (h : Pl s → K) (j : s.Jn) : K := ∑ p, c.pw j p * h p

variable (u : In) (x : Mask s E K)
def w1 (i : s.I1) : K := c.tv1 u i + x.1 (P.padRun i)
def ab : K × K := ∑ n, ∑ i, (c.wc n * c.ws i) • P.ab u x.1 x.2.1 n i
def w2 (i : s.I2) : K := c.tv2 u x.1 x.2.1 x.2.2.2.2.1 i + piR x (.inr (.inl (P.pad2 i)))
def pub : Pub s K := (w1 P c u x, ab P c u x, Sv P c (tab P u x), w2 P c u x)
def c0 : K := dot (A1 c) (D1 c (tab P u x))
def D2 (z : K) (p : Pl s) : K := (1 + z) * D1 c (tab P u x) p + z * piR x p            -- D''
/-- c₂ of the prover -/
def c2 : K := dot (A1 c + lamf c (pub P c u x)) (D1 c (tab P u x) + piR x)
/-- c₂ of P*(z°) -/
def c2star (z0 : K) : K :=
  (dot (A2 c z0 (pub P c u x)) (D2 P c u x z0) + c0 P c u x + z0 * c.v (pub P c u x)) / (z0 + z0 ^ 2)

/-- what validity of the input gives -/
def Complete : Prop := ∀ x, c.v (pub P c u x) = c0 P c u x + dot (lamf c (pub P c u x)) (piR x)

def T1a : Prop := c.ws P.i0 ≠ 0
def T1z : Prop := c.z ≠ 0 ∧ c.z ≠ 1
def TX : Prop := Submodule.span (ZMod 2) (Set.range fun q : Ro s × s.Ri => c.X q.1 (.inl q.2)) = ⊤
def T2 : Prop := Submodule.span (ZMod 2) (Set.range fun q : Ro s × s.Ri =>
  (c.X q.1 (.inl q.2), A1 c (.inr (.inr (.inl q.2))) * eqw c.zr q.1)) = ⊤
def T3 : Prop := Submodule.span E (Set.range (eqw c.zr)) = ⊤
def T4 : Prop := (Function.Surjective fun h : s.Lo → E =>
  (fun t => ∑ p, ev t (.inl p) * h p, fun j => ∑ p, h p • c.pw j (.inl p))) ∧ ∀ j, c.ηs j ≠ 1
def Pass : Prop := T1a P c ∧ T1z c ∧ T2 c ∧ T3 c ∧ T4 c ev

/-- the seven blocks -/
def blocks := ((((((w1 P c u x, ab P c u x), (Sv P c (tab P u x), c0 P c u x)), w2 P c u x),
  fun p : s.Pa => D2 P c u x c.z (.inr (.inl p))), (opn ev (tab P u x), Rj c (tab P u x))),
  fun p : s.Lo ⊕ s.Ri ⊕ s.Cl => D2 P c u x c.z (p.map id .inr))

variable (s E K T) in
/-- words, c₀, opened symbols of f, all R_j -/
abbrev Head := Pub s K × K × (Ro s → T → E) × (Ro s → s.Jn → K)
def head : Head s E K T := (pub P c u x, c0 P c u x, opn ev (tab P u x), Rj c (tab P u x))

variable (s E K T) in
/-- head, (π[j], c₂), D'', opened π -/
abbrev Vw := Head s E K T × ((s.Jn → K) × K) × (Pl s → K) × (T → K)
/-- the view, with the word c2 sent for c₂ -/
def view (c2 : K) : Vw s E K T :=
  (head P c ev u x, (atPin c (piR x), c2), D2 P c u x c.z, opnK ev (piR x))

/-- the 15 equations: the values (π[j], c₂) that go with the head h and the row D for D'' -/
def eqs (h : Head s E K T) (D : Pl s → K) : (s.Jn → K) × K :=
  (fun j => (atPin c D j + (1 + c.z) * ∑ ρ, eqw c.zr ρ * h.2.2.2 ρ j) / c.z,
    (dot (A2 c c.z h.1) D + h.2.1 + c.z * c.v h.1) / (c.z + c.z ^ 2))
def opnPi (h : Head s E K T) (D : Pl s → K) (t : T) : K :=
  (opnK ev D t + (1 + c.z) * ∑ ρ, h.2.2.1 ρ t • eqw c.zr ρ) / c.z

/-- the sampler: no table, no input -/
def sim [Finite E] [Finite K] [Finite T] : Law (Vw s E K T) :=
  (unif (Head s E K T × ((s.Jn → K) × K))).bind fun a =>
    ((unif (Pl s → K)).cond (eqs c a.1) a.2).map fun D => (a.1, a.2, D, opnPi c ev a.1 D)

/-! pins: the table (1 + η*) R_j + η* π[j], its value, its slopes under the folds, and d' -/
def pinTab (R : Ro s → s.Jn → K) (pj : s.Jn → K) (j : s.Jn) (ρ : Ro s) : K :=
  (1 + c.ηs j) * R ρ j + c.ηs j * pj j
def mle (G : Ro s → K) (r : Fin s.m → K) : K := ∑ ρ, eqw r ρ * G ρ
def foldPt (j : s.Jn) (i : Fin s.m) (y : K) (k : Fin s.m) : K :=
  if k < i then c.zr k else if k = i then y else c.pr j k
/-- value and slopes of pin j -/
def pinWords (G : s.Jn → Ro s → K) (j : s.Jn) : K × (Fin s.m → K) :=
  (mle (G j) (c.pr j), fun i => mle (G j) (foldPt c j i 1) + mle (G j) (foldPt c j i 0))
def pins := pinWords c (pinTab c (Rj c (tab P u x)) (atPin c (piR x)))
def d1 (j : s.Jn) : K := atPin c (D1 c (tab P u x)) j + atPin c (piR x) j              -- d'_j
end Top
end MaskedHiding
