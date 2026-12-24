import MaskedHiding.EarlyProverDefs
import MaskedHiding.WitnessGameDefs
/-! The early top as a compiled protocol.  DEFINITIONS ONLY. -/
open Finset Classical Module
noncomputable section
namespace MaskedHiding
open Reproofs Law
namespace Top
variable {s : Shape} {E K In : Type} [Field E] [Field K] [Algebra (ZMod 2) E] [Algebra E K]
  [Algebra (ZMod 2) K] [Finite E] [Finite K] (P : Prog s E K In)
  {Msg Val Nn Sn St Wd J A V Z Rc D : Type} [AddCommGroup A] [AddCommGroup V]

/-- uniform masks, the messages of Y, column j packed from the 2^m rows and π at point j -/
def prover (Y : Early P Val Msg) (evJ : J → Pl s → E) (pack : (Ro s → E) × K ≃ A) (md : Option K) (u : In) :
    Prover (Mask s E K) Msg Val J A where
  mask := unif _
  msg := Y.msg md u
  col x j := pack (fun ρ => opn evJ (tab P u x) ρ j, opnK evJ (piR x) j)

/-- I runs the early top Y.  zc reads the coin z off an answer; Sim runs P* on the input u₀, for the
coin z₁ if z is 0 or 1. -/
structure Fits (Y : Early P Val Msg) (I : Iop In (Mask s E K) Msg Val Nn Sn St J A V) where
  evJ : J → Pl s → E
  p0 : s.Lo
  X0 : ∀ j, evJ j (.inl p0) = 1
  pack : (Ro s → E) × K ≃ A
  u0 : In
  zc : Val → K
  z1 : K
  hz1 : z1 ≠ 0 ∧ z1 ≠ 1
  real : ∀ u, I.P u = prover P Y evJ pack none u
  star : ∀ y, I.Ps y = prover P Y evJ pack (some (if zc y ≠ 0 ∧ zc y ≠ 1 then zc y else z1)) u0
  valid : ∀ u cs, I.R u → Complete P (Y.co cs) u                      -- completeness on valid inputs
  early : ∀ cs, I.InP cs → cs.length ≤ I.n → Y.Ps cs
  coin : ∀ y cs, cs.length ≤ I.n → I.Plan y cs → 5 ≤ Y.stage cs → (Y.co cs).z = zc y
  opens : ∀ md u x cs j a, I.opens (msgs (Y.msg md u x) cs) j = some a →
    (prover P Y evJ pack md u).col x j = a

/-- step i absorbs the words d'_j, j in the range of e, alone; earlier messages read the other words -/
def Absorbs (Y : Early P Val Msg) (H : Hsh Msg Val Nn St Wd J A V Z Rc) (i : ℕ) (e : D ↪ s.Jn) : Prop :=
  ∃ (wd : Msg → Wd) (pk : (D → K) ↪ Wd), (∀ T d m ms o, ms.length = i → H.ab T d (m :: ms) o = wd m) ∧
    ∀ cs, Y.Ps cs → cs.length = i → 1 ≤ Y.stage cs ∧ ∃ g : Words s K → List Msg, ∀ u x,
      let c := Y.co cs
      wd (Y.msg none u x cs) = pk (fun j => d1 P c u x (e j)) ∧
      fed (Y.msg none u x) cs = g (((pub P c u x, c0 P c u x, c2 P c u x), pins P c u x),
        fun j => if j ∈ Set.range e then 0 else d1 P c u x j)
end Top
end MaskedHiding
