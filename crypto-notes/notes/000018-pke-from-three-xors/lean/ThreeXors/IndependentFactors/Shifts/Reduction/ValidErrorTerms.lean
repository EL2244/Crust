import ThreeXors.IndependentFactors.Shifts.Reduction.ErrorTermsAndRoots

/-! # The objects that occur (Definitions 26.7 and 26.14 to 26.21)

Predicates single out the valid wires (`IsWire`), batches (`IsUse`), bins (`IsTg`), unknown terms (`IsDebt`) and roots
(`IsRoot`). The gadgets of a pass have roots of their own, whose descendants appear in the unknown terms of the next
pass, so roots and unknown terms are defined together, by recursion on the pass (`Before`).

`Named` lists the conditions on the naming, and `Setting.Graded` those on the numbers. -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical

/-- The classes of the roots with which an unknown term first appears on a track. -/
def RC.Entry {R : ℕ} : RC R → Prop
  | .cell .. | .copy _ | .shift | .lane => True
  | _ => False

namespace Ledger

variable (S : Ledger)

/-- `s` is an n-junta: its support has at most `n` elements, and it reads no other bits. -/
def IsSel (s : Sel S.toSetting) (n : ℕ) : Prop := #s.S ≤ n ∧ ∀ c, s.f c = s.f (BiasedNoise.Shift.restrictTo s.S c)

/-- `K` is a key core for a side of a noise product (Definition 26.14): a core that, at pass 0, has no late literal. -/
structure IsKey (π : Plane S.p) (a : Bool) (K : S.LitSet) : Prop where
  core : S.w.IsCore S.me π a K
  early : π.pass = 0 → ∀ l ∈ K, ¬S.Late π.chain l

/-- A valid item. It lies in a noise product of the inputs, under a name whose index is that of its junta. -/
structure IsItem (i : Item S.toSetting) : Prop where
  name : S.A.IsName i.y
  chain : i.y.plane.chain = .inp ∧ i.y.plane.level = 0
  core : S.IsKey i.y.plane i.a i.K
  sel : S.IsSel i.sel (2 ^ (i.y.plane.pass + 2))
  index : i.y.j = S.nm.pay (.sel i.sel)

/-- A valid leaf. In the tree of an item, the leaves are the vertices of depth `d₀`. -/
def IsLeaf : Leaf S.toSetting → Prop
  | .tree i β => S.IsItem i ∧ β.length = S.d₀
  | .fin s _ x => S.IsSel s S.t ∧ S.L.Content S.me .inp (S.R + 1) x
  | .lane c .. => S.B.IsFactorContent c

/-- A valid wire. -/
def IsWire : Wire S.toSetting → Prop
  | .node i β => S.IsItem i ∧ β.length < S.d₀
  | .leaf l => S.IsLeaf l
  | .slot l b e _ => S.IsLeaf l ∧ l.sel.Cube b ∧ e ≤ S.E

/-- The wires that may stand on side `a` of an unknown of a track. At the gates these are 1 and the gates that decrypt
leaves of trees. On the track of the trees of pass j they are the tree wires of items of that pass whose last step fits
the side, and 1 on the second side. -/
def OnSide : Fam S.R → Bool → Option (Wire S.toSetting) → Prop
  | .gate _, _, g => g = none ∨ ∃ i β b e w, g = some (.slot (.tree i β) b e w)
  | .tree j _, a, g => a = true ∧ g = none ∨ ∃ g' i β c, g = some g' ∧ g'.tree = some (i, β ++ [c]) ∧
      i.y.plane.pass = j ∧ (c.1 = none ∧ a = false ∨ ∃ ty, c.1 = some (ty, bif a then 1 else 0))
  | _, _, _ => False

/-- The unknowns of the track `h`, level `e` and pass `i`: pairs of wires one level lower or, at the inputs, juntas,
whose support may double with each pass. -/
def IsPay (h : Fam S.R) (e i : ℕ) : Payee S.toSetting → Prop
  | .pair g => ∀ a, S.OnSide h a (g a) ∧ ∀ g', g a = some g' → S.IsWire g' ∧ g'.level + 1 = e
  | .sel s => h = .inp ∧ S.IsSel s (2 ^ (i + 2))

/-- The grid fits the reference label with the number `id`. -/
def Fits (id : ℕ) (x : S.GridOf) : Prop := ∃ h : id < S.L.nI, S.L.Fits S.me (S.L.ids ⟨id, h⟩) x

/-- Both tags of the unknown fit the reference label, and have the given grades if they have a list for the track of the
inputs (Definition 26.20). -/
def Tagged (id : ℕ) (dep : S.p.Ix → ℕ) (π : Payee S.toSetting) : Prop :=
  ∀ a, S.Fits id (S.unknownTag π a) ∧ ((S.unknownTag π a).len .inp = 0 ∨ (S.unknownTag π a).dep = dep)

/-- The formats of the track `h` and pass `i` (Definition 26.7). The passes 0 and 1 open a single root, and the other
vertices wait for pass 2. From then on no vertex waits. -/
structure IsFormat (h : Fam S.R) (i : ℕ) (k : BatchFormat S.toSetting) : Prop where
  dep : ∀ q, k.dep q ≤ S.R ∧ k.depT q ≤ S.R
  /-- Marks occur only at the inputs. -/
  grade : k.grade = 0 ∨ h = .inp ∧ k.grade < max i 2
  antichain : Antichain (k.TM + (k.TN : Multiset _))
  old : ∀ c ∈ k.TM + (k.TN : Multiset _), c.1.Old h i
  /-- The open vertices have the color of this pass. -/
  colN : ∀ c ∈ k.TN, S.col (.cls c) = some (h, max i 1)
  /-- The waiting vertices have the color of pass 2. -/
  colM : ∀ c ∈ k.TM, S.col (.cls c) = some (h, 2)
  early : i ≤ 1 → k.TM.card ≤ S.sN i ∧ ∃ c, k.TN = [(c, [])] ∧ c.Entry
  /-- Copies of the tables m_g enter only after pass 0. -/
  zero : i = 0 → ∀ c ∈ k.TM + (k.TN : Multiset _), c.1 ≠ .copy h
  late : 2 ≤ i → k.TM = 0 ∧ k.TN ≠ [] ∧ k.TN.length ≤ S.sN i

/-- A valid batch. Its two frames differ exactly if its pass is 0. -/
structure IsUse (u : Use S.toSetting) : Prop where
  stage : IsStage u.chain u.level
  pass : u.pass ≤ S.R
  slot : u.pass = 0 ↔ u.slot false ≠ u.slot true
  id : u.id < S.L.nI
  kind : S.IsFormat u.chain u.pass u.kind

/-- The carriers of term width `m` for a batch and an unknown: at the passes 0 and 1 a state whose set lies in the
window of the unknown, and later a content of the track. -/
def IsCar (u : Use S.toSetting) (π : Payee S.toSetting) (m : ℕ) : S.Carriers → Prop
  | .state Y => u.pass ≤ 1 ∧ S.A.IsState u.slot Y ∧ S.A.stateSet Y ⊆ S.unknownWin π
  | .win x => S.L.Content S.me u.chain u.pass x ∧ S.L.Valid S.me m x ∧ S.Fits u.id x ∧ x.dep = u.kind.dep

/-- A valid bin of the batch `u`. -/
structure IsTg (u : Use S.toSetting) (y : Tg S.toSetting) : Prop where
  pay : S.IsPay u.chain u.level u.pass y.2
  tagged : S.Tagged u.id u.kind.depT y.2
  car : S.IsCar u y.2 (S.p.W u.chain u.pass) y.1

/-- The marks of grade `d` (Definition 26.9). The sharing of pass i has one, of grade max(i, 1). -/
def MarkOf (d : ℕ) (l : Lit S.Nd S.C) : Prop := ∃ i ≤ S.R, max i 1 = d ∧ l = (S.stair i).step 0

/-- The entry literals of a batch (Definition 26.14), which make up the term `be` of a header at the passes 0 and 1. -/
def IsEntryLiteral (u : Use S.toSetting) (l : Lit S.Nd S.C) : Prop :=
  (∃ f q, f.Above u.chain ∧ S.L.litColor l = some (S.me, f, q)) ∨
    u.pass = 1 ∧ S.L.litColor l = some (S.me, u.chain, 1) ∧
      (∀ o, S.col o ≠ none → o.FirstUsedAt u.chain 1 → ¬S.SharesSource o l) ∧
      ∀ c ∈ u.kind.TN, ¬S.SharesSource (.cls c) l

/-- A valid header. From pass 2 on, its grid is determined by its carrier, and its two terms coincide. -/
structure IsHead (d : Head S.toSetting) : Prop where
  use : S.IsUse d.use
  pay : S.IsPay d.use.chain d.use.level d.use.pass d.pay
  tagged : S.Tagged d.use.id d.use.kind.depT d.pay
  car : S.IsCar d.use d.pay (S.wD d.use.chain d.use.pass) d.Y
  mu : Fresh (S.MarkOf d.use.kind.grade) (S.wB d.use.pass) d.mu
  early : d.use.pass ≤ 1 → S.L.Cut S.me d.use.chain d.use.pass (S.wD d.use.chain d.use.pass) d.ka ∧
    S.Fits d.use.id d.ka ∧ Fresh (S.IsEntryLiteral d.use) (S.wB d.use.pass) d.be
  late : ∀ x, d.Y = .win x → d.ka = x.drop d.use.chain ∧ d.be = d.mu

/-- The roots whose vertices may occur in the unknown terms of a batch (Definition 26.17): those that enter at its track
and level, those planted one level higher, and those of its earlier passes. -/
def Admits (u : Use S.toSetting) : Root S.toSetting → Prop
  | .cell l .. => below l.1.chain l.1.level l.1.pass = (u.chain, u.level)
  | .real .. => False
  | .copy h .. => h = u.chain
  | .shift _ | .lane .. => u.chain = .inp
  | .rek y .. => (y.plane.chain, y.plane.level) = (u.chain, u.level) ∧ y.plane.pass < u.pass ∨
      y.plane.chain ≠ .inp ∧ below y.plane.chain y.plane.level y.plane.pass = (u.chain, u.level)
  | .ren u' .. | .shr u' .. | .cp u' .. => (u'.chain, u'.level) = (u.chain, u.level) ∧ u'.pass < u.pass
  | .nrm d .. => (d.use.chain, d.use.level) = (u.chain, u.level) ∧ d.use.pass < u.pass

/-- An unknown term with a valid header, whose open vertices fit its format and its carrier and have admitted roots in
`G`. -/
structure DebtIn (G : Root S.toSetting → Prop) (d : Debt S.toSetting) : Prop where
  head : S.IsHead d.1
  cl : d.2.map Node.cl = d.1.use.kind.TN
  node : ∀ ν ∈ d.2, G ν.1 ∧ S.Admits d.1.use ν.1 ∧ S.A.cset d.1.Y ⊆ S.win ν

/-- The carrier is near the header, so a part of the unknown term may be gathered into its bin. It is the carrier of the
header or, from pass 2 on, lies inside it. -/
def Near (d : Head S.toSetting) (Y : S.Carriers) : Prop :=
  S.IsTg d.use (Y, d.pay) ∧ match d.Y, Y with
    | .win x, .win x' => x'.set S.σ ⊆ x.set S.σ ∧ (x'.drop d.use.chain).set S.σ ⊆ (x.drop d.use.chain).set S.σ
    | _, _ => Y = d.Y

/-- The noise products that lie at a track-level pair. -/
def IsPlane (π : Plane S.p) : Prop := π.Valid S.A.L₀ S.L.nI ∧ IsStage π.chain π.level

/-- The valid base roots. These are all but the roots of renamings and normal forms, which refer to other vertices. -/
def IsBase : Root S.toSetting → Prop
  | .cell l V o => l.1.Valid S.A.L₀ S.L.nI ∧ S.A.IsIdx (V.spc l) o
  | .real g o => g ≠ none ∧ S.A.IsIdx (.M g) o
  | .copy h g o => h ≠ .item ∧ g ≠ none ∧ S.A.IsIdx (.M g) o
  | .shift o => S.A.IsIdx .P o
  | .lane v .. => S.B.IsHelperIndex v
  | .rek y a K e => S.IsPlane y.plane ∧ S.A.IsName y ∧ S.IsKey y.plane a K ∧ (e = 0 ∨ y.plane.chain = .inp)
  | .shr u _ y _ | .cp u _ y .. => S.IsUse u ∧ u.chain = .inp ∧ S.IsTg u y
  | _ => False

/-- The roots that the renamings and normal forms of pass `n` add, for the unknown terms with roots in `G`. -/
def IsNew (G : Root S.toSetting → Prop) (n : ℕ) : Root S.toSetting → Prop
  | .ren u j r β .. => u.pass = n ∧ ∃ d, S.DebtIn G d ∧ d.1.use = u ∧ d.2[j]? = some (r, β)
  | .nrm d N τ Y h => d.use.pass = n ∧ S.DebtIn G (d, N) ∧ τ.length = N.length ∧ (∃ ty, some ty ∈ τ) ∧ S.Near d Y ∧
      h.length = N.length ∧ ∀ j (hj : j < h.length) (hj' : j < N.length),
        Fresh (S.renamingSets d.use j (Node.cl N[j]) fun _ => ∅).Own (3 * S.law.size + 6) h[j].1
  | _ => False

/-- The roots that exist when a pass begins. -/
def Before : ℕ → Root S.toSetting → Prop
  | 0 => S.IsBase
  | n + 1 => fun r => Before n r ∨ S.IsNew (Before n) n r

/-- The valid roots: those that exist after the last pass. -/
def IsRoot (r : Root S.toSetting) : Prop := S.Before (S.R + 1) r

/-- A valid unknown term. Its open vertices lie below roots that exist when its pass begins. -/
def IsDebt (d : Debt S.toSetting) : Prop := S.DebtIn (S.Before d.1.use.pass) d

/-- A valid terminal. Its content and the tags of its unknown fit a common reference label. -/
structure IsFinal (φ : Final S.toSetting) : Prop where
  stage : IsStage φ.chain φ.level
  pay : S.IsPay φ.chain φ.level (S.R + 1) φ.pay
  content : S.L.Content S.me φ.chain (S.R + 1) φ.x ∧ S.L.Valid S.me (S.wD φ.chain (S.R + 1)) φ.x
  fits : ∃ id dep, S.Fits id φ.x ∧ S.Tagged id dep φ.pay

/-- The vertices that get a name of their own (Definition 26.18). Above the leaves, the two trees of an item share their
names, so that they have the same windows. -/
def IsNamed (ν : Node S.toSetting) : Prop :=
  S.IsRoot ν.1 ∧ ν.2.length ≤ S.depth ∧ ∀ i a, ν.1.cls = .item i a → S.d₀ ≤ ν.2.length

/-- The conditions on a naming. Most of them say that names are in range and injective on the valid objects. -/
structure Named : Prop where
  node : Set.InjOn S.nm.node {ν | S.IsNamed ν}
  /-- Above the leaves, the two trees of an item have the same names. -/
  twin : ∀ (i : Item S.toSetting) β, i.y.plane.chain = .inp → β.length < S.d₀ →
    S.nm.node (i.root 1, β) = S.nm.node (i.root 0, β)
  step : Set.InjOn (fun x : Node S.toSetting × List Bool => S.nm.step x.1 x.2)
    {x | S.IsNamed x.1 ∧ ∃ i ≤ S.R, x.2.length ≤ S.m i}
  length : ∀ d, (S.nm.word d).1.length = S.m d.1.use.pass
  word : ∀ u, Set.InjOn (fun d => (S.nm.word d).1) {d | S.IsDebt d ∧ d.1.use = u}
  pay : Set.InjOn S.nm.pay {π | ∃ h e i, i ≤ S.R + 1 ∧ IsStage h e ∧ S.IsPay h e i π}
  pay_lt : ∀ π, S.nm.pay π < S.A.nLeg
  kind : ∀ h, ∀ i ≤ S.R,
    Set.InjOn (fun x : BatchFormat S.toSetting × S.Ty => S.nm.kind x.1 x.2) {x | S.IsFormat h i x.1}
  kind_lt : ∀ k ty, S.nm.kind k ty < S.p.nK
  /-- Each noise product has the cell of the roots that its batch opens last, (Cells) in Definition 26.9. -/
  cell : ∀ u ty, S.IsUse u →
    S.w.cellOf S.me (S.plane u ty) = S.law.cell (S.src (S.lastOpenedClass u.chain u.pass, [])) ty
  tgt : ∀ u, S.IsUse u → Set.InjOn S.nm.tgt {y | S.IsTg u y}
  top : ∀ u, S.IsUse u → Set.InjOn (S.nm.top u.pass) {x | S.IsTg u x.1}
  out : ∀ u, S.IsUse u → Set.InjOn (S.nm.out u.pass) {x | S.IsTg u x.1}

end Ledger

/-- The conditions on the numbers, a form of Lemma 26.2: the bounds on open vertices and term widths grow fast enough
from pass to pass. -/
structure Setting.Graded (T : Setting) : Prop where
  /-- The two noise designs have different sheets. -/
  other : T.B.me = !T.A.me
  /-- There are noise products for all levels of the circuit. -/
  L₀_eq : T.A.L₀ = T.L₀
  E_pos : 1 ≤ T.E
  sN_zero : 2 ^ (T.R + 1) ≤ T.sN 0
  /-- The next pass can open all vertices in a monomial of a remainder. -/
  sN_succ : ∀ i, 3 * T.sN i + 6 ≤ T.sN (i + 1)
  /-- A core has room for a term of the generator family from each open vertex. -/
  core : (T.s + 2) * (T.law.size + 2) + 21 + T.law.size ≤ T.p.nC
  wB_zero : T.p.nC + T.law.size + 1 ≤ T.wB 0
  wB_succ : ∀ i, 2 * T.wB i + (T.s + 1) * (3 * T.law.size + 6) + 2 * T.p.nC + 42 ≤ T.wB (i + 1)
  short : T.wB 1 ≤ T.p.nS
  wB_le : ∀ h i, T.wB i ≤ T.wD h i
  /-- The carrier of a bin has room for the merged carriers of s + 1 unknown terms. -/
  W_ge : ∀ h, ∀ i ≤ T.R + 1, (T.s + 1) * T.wD h i ≤ T.p.W h i
  /-- A carrier of the next pass has room for the carriers of two bins. -/
  wD_succ : ∀ h, ∀ i ≤ T.R, 2 * T.p.W h i ≤ T.wD h (i + 1)
  /-- At the inputs, it also has room for the tags of two items. -/
  tag : ∀ i ≤ T.R, 2 * T.p.W .inp i + 2 * T.p.nC + 2 ≤ T.wD .inp (max i 1 + 1)
  /-- A carrier at the inputs has room for the content of a transferred final table. -/
  ride : ∀ j p, T.wD (.tree j p) (T.R + 1) ≤ T.wD .inp 2
  /-- The reference labels are universal. -/
  rich : T.L.LabelsUniversal (4 * Fintype.card (Fam T.R) * (T.R + 1) * T.p.wt)

end Pke.IndependentFactors.Shift
