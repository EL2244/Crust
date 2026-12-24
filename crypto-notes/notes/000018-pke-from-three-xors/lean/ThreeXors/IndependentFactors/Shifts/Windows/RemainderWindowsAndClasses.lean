import ThreeXors.IndependentFactors.Shifts.Reduction.DataOfErrorTerms

/-! # What a remainder looks like

Definition 26.54. Cancelling a batch (`Use`) leaves a remainder, which the next pass must be able to cancel. So each of
its monomials must be blind to a grid with one more term pushed onto it (`RemainderPair`), and must consist of a few
vertices that the next pass can open (`RegularDegree`). The other files of this folder check these conditions for each
part of the remainder. -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

/-- The batch with its pass increased by one. It serves to ask which roots the next pass admits. -/
def Use.next {T : Setting} (u : Use T) : Use T := { u with pass := u.pass + 1 }

namespace Ledger
variable (S : Ledger) (u : Use S.toSetting)

/-- A next-pass unknown of the batch: an unknown of the next pass whose tags fit the batch's reference label and have
the grades of its format. -/
structure NextUnknown (π : Payee S.toSetting) : Prop where
  pay : S.IsPay u.chain u.level (u.pass + 1) π
  tagged : S.Tagged u.id u.kind.depT π

/-- `x` is a remainder grid of the batch, the grid onto which the next term is pushed. In the passes 0 and 1 it has
filter shape. Later it has content shape and lies inside `Z`. Without the list of the batch's own track, it lies inside
`K`. -/
structure Hull (Z K : Finset S.X) (x : S.GridOf) : Prop where
  valid : S.L.Valid S.me (S.wD u.chain (u.pass + 1)) x
  fits : S.Fits u.id x
  early : u.pass ≤ 1 → x.CutLen u.chain u.pass
  late : 2 ≤ u.pass → x.ContentLen u.chain u.pass ∧ x.set S.σ ⊆ Z
  cut : (x.drop u.chain).set S.σ ⊆ K

/-- A current literal: it has the color of the batch's track and pass, and at pass 0 it is not late. -/
def CurrentLit (l : Lit S.Nd S.C) : Prop :=
  S.L.litColor l = some (S.me, u.chain, max u.pass 1) ∧ (u.pass = 0 → ¬S.Late u.chain l)

/-- A remainder literal of grade `g`, which may occur in the next term: a current literal, a mark of grade `g`, or in
the passes 0 and 1 a literal of a track above. -/
def RemainderLit (g : ℕ) (l : Lit S.Nd S.C) : Prop :=
  (u.pass ≤ 1 ∧ ∃ f q, f.Above u.chain ∧ S.L.litColor l = some (S.me, f, q)) ∨ S.CurrentLit u l ∨ S.MarkOf g l

/-- `(F, G)` is a remainder pair. The window `F` of the vertices contains a remainder grid with a short term `θ` pushed
onto it. The window `F ∪ G` of the coefficient contains the other lists of that grid, cut by a mark term `μ`. -/
def RemainderPair (F G : Finset S.X) : Prop :=
  ∃ Z K x θ g μ g', S.Hull u Z K x ∧
    (g = 0 ∨ u.chain = .inp ∧ g < u.pass) ∧ Fresh (S.RemainderLit u g) (S.wB (u.pass + 1)) θ ∧
    (g' = 0 ∨ u.chain = .inp ∧ g' < max (u.pass + 1) 2) ∧ Fresh (S.MarkOf g') (S.wB (u.pass + 1)) μ ∧
    Z ∪ K ∩ S.σ.meet θ ⊆ F ∧ K ∩ S.σ.meet μ ⊆ F ∪ G

/-- The set is base-large: it contains a term of at most 9 literals, which are nodes or, at the inputs, the mark of the
present pass. -/
def Last (W : Finset S.X) : Prop := Inside S.σ (fun l => u.chain = .inp ∧ l = (S.stair u.pass).step 0) 9 univ W

/-- A next-pass class: it is old at the next pass and has the color that follows the present one, if there is any. At
pass 0 it must not lie below the copy of a frame. -/
structure NextCl (c : S.Cl) : Prop where
  old : c.1.Old u.chain (u.pass + 1)
  col : u.pass < S.R → S.col (.cls c) = some (u.chain, max u.pass 1 + 1)
  zero : u.pass = 0 → c.1 ≠ .copy u.chain

/-- A regular multidegree: a nonempty antichain of next-pass classes, few enough for the next pass. -/
structure RegularDegree (t : Multiset S.Cl) : Prop where
  ne_zero : t ≠ 0
  antichain : Antichain t
  card_le : t.card ≤ S.sN (u.pass + 1)
  next : ∀ c ∈ t, S.NextCl u c

/-- A rooted multidegree: an antichain of one or two classes, which are next-pass classes or the root classes of the
items of this pass. -/
structure RootedDegree (t : Multiset S.Cl) : Prop where
  ne_zero : t ≠ 0
  antichain : Antichain t
  card_le : t.card ≤ 2
  next : ∀ c ∈ t, S.NextCl u c ∨ u.chain = .inp ∧ ∃ a, c = (.item u.pass a, [])

/-- A preliminary triple, which describes a monomial of the remainder before the roots of items are expanded down to the
leaves. -/
def Preliminary : Triples S.X S.Cl := fun F G t => S.RemainderPair u F G ∧ (S.RegularDegree u t ∨ S.RootedDegree u t)

/-- A reduced triple, which describes a monomial of the remainder after that expansion. -/
def ReducedTriple : Triples S.X S.Cl := fun F G t => S.RemainderPair u F G ∧ (u.pass < S.R → S.RegularDegree u t)

/-- The class of the roots that the batch plants on the side `a`. -/
def plantedClass (a : Bool) : S.Cl :=
  (if u.chain = .inp then .item u.pass a else .rek u.chain u.pass a (below u.chain u.level u.pass).1, [])

/-- The class of the right factors of type `ty` that the last opening of the pass produces. -/
def rightFactorClass (ty : S.Ty) : S.Cl := NodeClass.child (S.lastOpenedClass u.chain u.pass, []) (some (ty, 1))

/-- The key windows of a type, a side and a bin: the windows of the roots planted for them, one for each key core. -/
def KeyWin (ty : S.Ty) (a : Bool) (y : Tg S.toSetting) (W : Finset S.X) : Prop :=
  ∃ K, S.IsKey (S.plane u ty) a K ∧ W = S.A.untaggedWindow ⟨S.name u ty y, a, K, .empty⟩

/-- The normal-form holders of the batch (Section 26.6): those whose codes its renamings and its normal form use. -/
def NormHolder (o : Owner S.R S.Ty) : Prop :=
  o = .cls (.nrm u.chain u.pass, []) ∨ (∃ c ∈ u.kind.TN, o = .cls c) ∨
    ∃ j < u.kind.TN.length, ∃ p, o = .cls (.ren u.chain u.pass j p, []) ∨ o = .ren u.chain u.pass j p

/-- The holders of the batch: the normal-form holders, the code of its noise products and, at the inputs, the holders
for the sharing and the posts of its shares. -/
def BatchHolder (o : Owner S.R S.Ty) : Prop :=
  S.NormHolder u o ∨ o = .pl u.chain u.pass ∨
    u.chain = .inp ∧ (o = .sh u.pass ∨ o = .stair u.pass ∨ o = .cls (.cp u.pass, []))

end Ledger

end Pke.IndependentFactors.Shift
