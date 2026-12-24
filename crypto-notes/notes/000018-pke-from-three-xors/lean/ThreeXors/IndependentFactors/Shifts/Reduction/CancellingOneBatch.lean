import ThreeXors.IndependentFactors.Shifts.Reduction.ForestAndNormalForms
import ThreeXors.IndependentFactors.Shifts.RepeatedOpening.PostingBothFactors

/-! # One pass (Constructions 26.33 and 26.34)

The normal form has gathered a batch into one product for each bin and type. At the inputs, each product is now shared
into two sides, and the shares are posted and opened, which merges them into one product for each side and type. Then,
on every track, both factors of each product are posted under fresh roots. These roots are the tables to be planted.

This file defines the aggregates of these steps (`shLetter`, `cpLetter`, `keyLetter`) and the remainder that they leave
(`Print.rest`), as polynomials in the vertices of the forest. -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

namespace Engine
variable (S : Engine)

/-- The shares of one product in the sharing of a batch. -/
abbrev Out (u : S.Us) : Type := (S.stair u.1.pass).Out S.ht S.Short S.NodeSets

/-- The pieces of the first factor of a share. -/
abbrev Cp (u : S.Us) : Type := (S.stair u.1.pass).Cp S.ht

/-- The symbolic sharing of a batch and a type, with the bins as origins. -/
noncomputable abbrev share (u : S.Us) (ty : S.Ty) := S.sharing u.1 ty (Subtype.val : S.Tgs u → _)

/-- The batches at the inputs. -/
abbrev In : Type := {u : S.Us // u.1.chain = .inp}

/-- The planted root for a bin, a side `a` of the noise product, a key core `K` and a bit `e`. -/
def key (u : S.Us) (ty : S.Ty) (y : S.Tgs u) (a : Bool) (K : S.LitSet) (e : F2) : Root S.toSetting :=
  .rek (S.name u.1 ty y.1) a K e

/-- The sum of the planted roots of a bin over all key cores, which stands in for one factor of the bin's product. Away
from the inputs it is 0 for the bit 1. -/
noncomputable def keys (u : S.Us) (ty : S.Ty) (e : F2) (a : Bool) (y : S.Tgs u) : S.P :=
  ∑ K : S.Cores (S.plane u.1 ty) a, S.sym (S.key u ty y a K.1 e, [])

/-- Expands the vertices in the trees of items down to the leaves, since the passes do not open vertices above them. -/
noncomputable def toLeaves : S.P →ₐ[S.Tb] S.P :=
  S.F.expandAll fun c => match c.1 with | .item .. => S.d₀ - c.2.length | _ => 0

/-- The frame that the remainder of a batch keeps. If one of the two is the special frame `none`, it is that one. -/
noncomputable def kept (σ : Slot) : Frame := if σ true = none then none else σ false

/-- The other frame. At pass 0 a copy of its table moves into the known part of the remainder. -/
noncomputable def dropped (σ : Slot) : Frame := if σ true = none then σ false else σ true

/-- The copy of the table m_g that the track `h` can open. An aggregate makes it equal to m_g at the common zeros. -/
noncomputable def copyOf (h : Fam S.R) (g : Frame) : S.P := ∑ o : {o // S.A.IsIdx (.M g) o}, S.sym (.copy h g o.1, [])

/-- The factor with which the remainder of a batch enters the next pass: the copy of the dropped frame after pass 0, and
1 otherwise. -/
noncomputable def descent (u : S.Us) : S.P := if u.1.pass = 0 then S.copyOf u.1.chain (dropped u.1.slot) else 1

/-- The cross terms of two bins that belong to the unknown `π`: the roots planted on the left for `y` times those
planted on the right for `y'`. -/
noncomputable def crossAt (u : S.Us) (ty : S.Ty) (y y' : S.Tgs u) (π : Payee S.toSetting) : S.P :=
  match y.1.2, y'.1.2 with
  | .pair g, .pair g' => if π = .pair fun a => bif a then g' true else g false then
      S.keys u ty 0 false y * S.keys u ty 0 true y' else 0
  | .sel s, .sel s' => ∑ e, ∑ e', if π = .sel (s.both e s' e') then
      S.keys u ty e false y * S.keys u ty e' true y' else 0
  | _, _ => 0

/-- All cross terms of a batch that belong to the unknown `π`. -/
noncomputable def cross (u : S.Us) (π : Payee S.toSetting) : S.P := ∑ ty, ∑ y, ∑ y' with y' ≠ y, S.crossAt u ty y y' π

end Engine

/-- A realization, for size `s` and advantage `ε`, of the sharing of every batch at the inputs and every type. -/
structure Print (S : Engine) (s : ℕ) (ε : ℝ) : Type 1 where
  maps : ∀ (u : S.In) (ty : S.Ty), (S.share u.1 ty).Maps s ε

namespace Print
variable {S : Engine} {s : ℕ} {ε : ℝ} (μ : Print S s ε)

/-- A key for every origin of every sharing. -/
abbrev SKey : Type := ∀ u ty y, (μ.maps u ty).K y

section Inputs
variable (κ : μ.SKey) (u : S.In) (ty : S.Ty)

/-- Identifies the symbols of the sharing for a bin with their roots in the forest. -/
noncomputable def put (y : S.Tgs u.1) :
    Poly S.X ((S.stair u.1.1.pass).OriginSymbol S.ht S.Short S.NodeSets) →ₐ[S.Tb] S.P :=
  aeval fun i => S.sym (.shr u.1.1 ty y.1 i, [])

/-- The four aggregates of a sharing, applied to the products of the normal form. -/
noncomputable def shLetter : Option (Fin 3) → S.P :=
  Sharing.post (fun y => (S.norm u.1).left y ty) (fun y => (S.norm u.1).right y ty)
    (fun y => put u ty y ((μ.maps u ty).pad y (κ u ty y)))
    (fun y l => put u ty y ((μ.maps u ty).mul y (κ u ty y) l)) fun y l => put u ty y ((μ.maps u ty).mask y (κ u ty y) l)

/-- The first factor of a share, a polynomial. -/
noncomputable def fst (o : S.Tgs u.1 × S.Out u.1) : S.P := put u ty o.1 ((μ.maps u ty).fst o.1 (κ u ty o.1) o.2)

/-- The second factor of a share, a table. -/
noncomputable def snd (o : S.Tgs u.1 × S.Out u.1) : S.Tb := (μ.maps u ty).snd o.1 (κ u ty o.1) o.2

/-- The remainder of the sharing for a bin: the difference between its product and the sum of its shares, up to
multiples of the aggregates. -/
noncomputable def shRest (y : S.Tgs u.1) : S.P :=
  (S.norm u.1).left y ty * (S.norm u.1).right y ty + ∑ j, μ.fst κ u ty (y, j) * C (μ.snd κ u ty (y, j)) +
    μ.shLetter κ u ty none * (S.norm u.1).right y ty +
    ∑ l, μ.shLetter κ u ty (some l) * C ((μ.maps u ty).cof y (κ u ty y) l)

end Inputs

end Print

namespace Engine
variable (S : Engine) (u : S.In)

theorem isRoot_cp (ty) (y : S.Tgs u.1) (j c) : S.IsRoot (.cp u.1.1 ty y.1 j c) :=
  Ledger.IsBase.isRoot ⟨u.1.2, u.2, y.2⟩

/-- The roots under which the first factor of a share is posted, one for each piece. -/
def cp (ty : S.Ty) (o : S.Tgs u.1 × S.Out u.1) (c : S.Cp u.1) : S.Rt := ⟨_, S.isRoot_cp u ty o.1 o.2 c⟩

/-- The bit of a share, which says to which of the two sides it belongs. -/
noncomputable def side (j : S.Out u.1) : F2 := (S.stair u.1.1.pass).outSide S.ht j

/-- The bucket in which a share is posted: its kind and its bit. -/
noncomputable def cpGroup (o : S.Tgs u.1 × S.Out u.1) : Fin 3 × F2 :=
  ((S.stair u.1.1.pass).outKind S.ht o.2, S.side u o.2)

/-- Indices for the roots of the posts of all shares of a bin that have the bit `e`. These roots are opened together. -/
noncomputable def cpSet (e : F2) : Finset (S.Ty × S.Out u.1 × S.Cp u.1) := {x | S.side u x.2.1 = e}

/-- The root with such an index, as a vertex of the forest. -/
def cpNode (y : S.Tgs u.1) (x : S.Ty × S.Out u.1 × S.Cp u.1) : S.F.Node := (S.cp u x.1 (y, x.2.1) x.2.2, [])

/-- A table for the second factor of every share. -/
abbrev Snd : Type := ∀ (u : S.In) (_ : S.Ty), S.Tgs u.1 × S.Out u.1 → S.Tb

variable {S} in
/-- The posted factors at the inputs. Opening merges the shares with the bit `e` and the second factors `b` into one
product for each type, and this is its factor on side `a`. -/
noncomputable def inOut (b : S.Snd) (u : S.In) (ty : S.Ty) (e : F2) (a : Bool) (y : S.Tgs u.1) : S.P :=
  bif a then S.F.openRight (S.cpSet u e) (S.cpNode u y) ty
  else S.F.openLeft (S.cpSet u e) (S.cpNode u y) (fun x => C (b u x.1 (y, x.2.1))) ty

end Engine

namespace Print
variable {S : Engine} {s : ℕ} {ε : ℝ} (μ : Print S s ε) (κ : μ.SKey)

/-- The six aggregates that post the first factors of the shares. -/
noncomputable def cpLetter (u : S.In) (ty : S.Ty) : Fin 3 × F2 → S.P :=
  Post.letter (S.cpGroup u) (μ.fst κ u ty + fun o => S.F.roots (S.cp u ty o))

/-- The remainder of a bin from the steps that only the inputs have: the sharing, the posts of the shares, and the
opening. -/
noncomputable def inRest (u : S.In) (y : S.Tgs u.1) : S.P :=
  ∑ ty, (μ.shRest κ u ty y + ∑ j, Post.foreign (S.cpGroup u)
    (μ.fst κ u ty + fun o => S.F.rootsOpened (S.cp u ty o)) (y, j) * C (μ.snd κ u ty (y, j))) +
  ∑ e, S.F.openRest (S.cpSet u e) (S.cpNode u y) fun x => C (μ.snd κ u x.1 (y, x.2.1))

/-- The posted factors of a bin: those of `inOut` at the inputs, and those of the normal form on the other tracks. -/
noncomputable def out (u : S.Us) (ty : S.Ty) (e : F2) (a : Bool) (y : S.Tgs u) : S.P :=
  if h : u.1.chain = .inp then Engine.inOut (μ.snd κ) ⟨u, h⟩ ty e a y
  else if e = 0 then bif a then (S.norm u).right y ty else (S.norm u).left y ty else 0

/-- The aggregate that posts these factors under the planted roots, for all bins at once. -/
noncomputable def keyLetter (u : S.Us) (ty : S.Ty) (e : F2) (a : Bool) : S.P :=
  ∑ y, (μ.out κ u ty e a y + S.keys u ty e a y)

/-- The remainders of all steps for one bin. They do not depend on the data of the unknown terms. -/
noncomputable def tgRest (u : S.Us) (y : S.Tgs u) : S.P :=
  (S.norm u).restOpen y + (if h : u.1.chain = .inp then μ.inRest κ ⟨u, h⟩ y else 0) + ∑ ty, ∑ e,
    Rekey.rest (fun _ => ()) (μ.out κ u ty e false) (μ.out κ u ty e true) (S.keys u ty e false) (S.keys u ty e true) y

/-- The remainder of a batch at the unknown `π`, when its unknown terms have the data `A`. It includes the cross terms,
and goes to the next pass. -/
noncomputable def rest (u : S.Us) (A : S.Dbt u → S.P) (π : Payee S.toSetting) : S.P :=
  S.toLeaves (∑ d with d.1.1.pay = π, ((S.norm u).restAll A d + (S.norm u).restData A d + (S.norm u).restPads d) +
    ∑ y with y.1.2 = π, μ.tgRest κ u y + S.cross u π)

end Print

end Pke.IndependentFactors.Shift
