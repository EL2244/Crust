import LedgerRules.Wallet
import LedgerRules.LiveBridge
import LedgerRules.SafeNum
/-! What the history slot owes (Law), and chains of the pruned node. Statements only. -/
namespace LedgerRules.ChainCircuits
open Safe
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist)

/-- accepted actions (index, g0, g1), oldest first; their dated words -/
def acts (vs : List (View W)) : List (Nat × W × W) := vs.flatMap (·.pairs)
/-- with the height of the block -/
def actsT (vs : List (View W)) : List (Nat × Nat × W × W) := vs.zipIdx.flatMap fun y => y.1.pairs.map (y.2, ·)
def dated (g : Nat × W × W) : List (Nat × W) := [(g.1, g.2.1), (g.1 + 1, g.2.2)]
def shown (gs : List (Nat × W × W)) : List (Nat × W) := gs.flatMap dated
def Shows (mk : W) (g : Nat × W × W) : Prop :=
  g.2.1 = Hs.Nf (val o) mk (.ofNat g.1) ∧ g.2.2 = Hs.Nf (val o) mk (.ofNat g.1 + 1)
/-- what the recursive design checks of block t before the slot runs -/
def Fits (t : Nat) (v : View W) : Prop :=
  t + 1 < 2 ^ P.dH ∧ v.pairs.length < 2 ^ P.dI ∧ ∀ g ∈ v.pairs, g.1 ≤ P.x t ∧ t ≤ Hs.exp g.1
inductive Run : List (View W) → Hs.S W → Prop
  | nil : Run [] Hs.init
  | snoc {vs s v s'} : Run vs s → Fits P Hs vs.length v → Hs.step o s vs.length v = .ok s' → Run (vs ++ [v]) s'

abbrev Ps (W : Type) := List (Bool × W × U)
abbrev Rows (W : Type) := List (Row W U Bool)
/-- the history check of a cell under the root of state s at index x -/
def HistOk (s : Hs.S W) (x : Nat) (ps : Ps W) (rows : Rows W) : Prop :=
  rows.map Row.shape = Hs.shape ∧ P.ok (Hs.chk (val o) (Hs.root o s) (.ofNat x) ps rows) = true

/-- Obligations of a history slot, soundness. D ranges over call lists with no collision and no preimage of 0. -/
structure Sound where
  cut : Nat                              -- life ends cut blocks early
  nfC : W → U → List (Call W)            -- calls of Nf, of one check, of the native map
  chkC : W → U → Ps W → Rows W → List (Call W)
  fileC : List (View W) → List (Call W)
  exp : cut + P.lag < P.E ∧ ∀ x, Hs.exp x + cut + 1 = (x + 2) * P.E
  nf_tag : ∀ mk j, ∃ t xs, (t, xs) ∈ nfC mk j ∧ Hs.Nf (val o) mk j = o.H t xs ∧ (t = DomainTagNumber.nf ∨ 64 ≤ t ∧ t < 128)
  nf_inj : ∀ {D mk j mk' j'}, NC o.H (zero o) D → nfC mk j ⊆ D → nfC mk' j' ⊆ D →
    Hs.Nf (val o) mk j = Hs.Nf (val o) mk' j' → mk = mk' ∧ j = j'
  /-- of two accepted actions that show one key, born under an anchor of the earlier, the later has no history check -/
  once : ∀ {D vs s}, Run o P Hs vs s → NC o.H (zero o) D → fileC vs ⊆ D → (∀ d ∈ shown (acts vs), d.2 ≠ zero o) →
    (actsT vs).Pairwise fun g g' => ∀ mk (b : U) n sn ps rows, Shows o Hs mk g.2 → Shows o Hs mk g'.2 →
      (∃ n1 ≤ g.1, P.x n1 = g.2.1 ∧ b.toNat ≤ (n1 - 1) / P.E) →
      n ≤ vs.length → P.x n = g'.2.1 → Run o P Hs (vs.take n) sn → (true, mk, b) ∈ ps → ps.length = P.C →
      chkC (Hs.root o sn) (.ofNat g'.2.1) ps rows ⊆ D → ¬ HistOk o P Hs sn g'.2.1 ps rows
/-- Obligations of a history slot, all. -/
structure Law extends Sound o P Hs where
  back : Nat                             -- the state reads back epochs before the current one
  size : Nat × Nat
  cap : Nat → Ps W → Prop                -- capacity at index x
  wide : Nat                             -- actions a block that the builder is sized for
  /-- refused only on a dated word already shown -/
  live : ∀ {vs s v}, Run o P Hs vs s → Fits P Hs vs.length v → (shown v.pairs).Nodup →
    (∀ d ∈ shown v.pairs, d ∉ shown (acts vs)) → ∃ s', Hs.step o s vs.length v = .ok s'
  /-- the builder's rows check; it answers under capacity when no word of the keys was shown -/
  build_ok : ∀ {vs s ps rows}, Run o P Hs vs s → ps.length = P.C → (∀ p ∈ ps, p.1 = true → p.2.2.toNat ≤ P.x vs.length + 1) →
    Hs.build o vs ps = some rows → (∀ v ∈ vs, v.pairs.length ≤ wide) → HistOk o P Hs s (P.x vs.length) ps rows
  build_some : ∀ {vs s ps}, Run o P Hs vs s → cap (P.x vs.length) ps →
    (∀ p ∈ ps, p.1 = true → ∀ w < P.x vs.length, (w, Hs.Nf (val o) p.2.1 (.ofNat w)) ∉ shown (acts vs)) →
    (∀ v ∈ vs, v.pairs.length ≤ wide) → (Hs.build o vs ps).isSome = true
  undo : ∀ {vs s v s'}, Run o P Hs vs s → Fits P Hs vs.length v → Hs.step o s vs.length v = .ok s' →
    Hs.undo vs.length s' (Hs.mark vs.length s) = s
  small : ∀ {vs s}, Run o P Hs vs s → (Hs.doc s).size ≤
    size.1 + size.2 * (acts (vs.drop ((vs.length / P.E - back) * P.E))).length

/-- chains accepted from genesis, newest block first -/
inductive Chain : List (Blk W) → St W (Hs.S W) → Prop
  | nil : Chain [] (genesis o P Hs)
  | cons {ch s b s'} : Chain ch s → apply o P Hs s b = .ok s' → Chain (b :: ch) s'
def views (ch : List (Blk W)) : List (View W) := ch.reverse.map (·.view o P)
def leaves (_ : Ops W) (_ : Par) (ch : List (Blk W)) : List (List W) := ch.reverse.map (·.leaves)
/-- words of the anchors below n with the index of n -/
def spOf (as : List (Anc W)) (n : Nat) : List W := ((as.take n).filter fun y => P.x y.n = P.x n).map (·.word o P)
/-- words of the anchors with the index before that of n; the word sp of anchor n -/
def oldOf (as : List (Anc W)) (n : Nat) : List W := (as.filter fun y => P.x y.n + 1 = P.x n).map (·.word o P)
def spW (as : List (Anc W)) (n : Nat) : W :=
  if n = 0 then zero o else o.H DomainTagNumber.sp [root o DomainTagNumber.sp (P.lgE + 1) (oldOf o P as n), root o DomainTagNumber.sp (P.lgE + 1) (spOf o P as n)]
/-- as lists the openings of the anchors of all prefixes -/
structure Ancs (vs : List (View W)) (as : List (Anc W)) : Prop where
  len : as.length = vs.length + 1
  opn : ∀ n an, as[n]? = some an → an.n = n ∧ an.rt = root o DomainTagNumber.nd P.dH ((vs.take n).map (·.root)) ∧
    (∃ sn, Run o P Hs (vs.take n) sn ∧ an.hr = Hs.root o sn) ∧ an.sp = spW o P as n
/-- the pruned state is this function of the views -/
structure Spec (vs : List (View W)) (as : List (Anc W)) (s : St W (Hs.S W)) : Prop where
  n : s.n = vs.length
  room : s.n < 2 ^ P.dH
  fr : s.fr = frOf o DomainTagNumber.nd P.dH (vs.map (·.root))
  sp : s.sp o P = frOf o DomainTagNumber.sp (P.lgE + 1) (spOf o P as (s.n + 1)) ++ [some (root o DomainTagNumber.sp (P.lgE + 1) (oldOf o P as (s.n + 1)))]
  ancs : s.ancs = ((as.filter fun y => s.n ≤ Hs.exp (P.x y.n)).map fun y => (y.n, y.word o P)).reverse
  run : Run o P Hs vs s.hs
  anc : Ancs o P Hs vs as
  spf : s.spf = frOf o DomainTagNumber.sp (P.lgE + 1) ((as.filter fun y => P.x y.n = P.x s.n).map (·.word o P)) ++
    [some (root o DomainTagNumber.sp (P.lgE + 1) (oldOf o P as s.n))]
  last : s.last = if P.x s.n = 0 then [] else
    (frOf o DomainTagNumber.nd P.dH ((vs.take (P.x s.n * P.E + P.lag)).map (·.root))).filterMap id ++
    (as[P.x s.n * P.E + P.lag]?).toList.flatMap fun a => [a.hr, root o DomainTagNumber.sp (P.lgE + 1) (oldOf o P as a.n)]
/-- the native checks on a body with anchor (n, word) in block t -/
structure BodyOk (as : List (Anc W)) (t : Nat) (y : Body W × Nat × W) : Prop where
  count : 0 ≤ y.1.n.toNat ∧ y.1.n.toNat ≤ P.maxN ∧ y.1.pairs.length = y.1.n.toNat + y.1.ex P ∧ y.1.As.length = P.cells y.1.n.toNat
  nodup : (y.1.cmF :: y.1.pairs.flatMap fun g => [g.1, g.2]).Nodup
  vbal : y.1.vbal ≤ P.MAX ∨ 0 - y.1.vbal ≤ P.MAX
  branch : y.1.branch = P.branch
  expiry : y.1.till = 0 ∨ t ≤ y.1.till.toNat
  idx : y.1.x.toNat ≤ P.x y.2.1
  known : ∃ an, as[y.2.1]? = some an ∧ an.word o P = y.2.2
  age : t ≤ Hs.exp y.1.x.toNat
  short : y.1.short = true
/-- an archive that holds the views, leaves and anchors of an accepted chain (mints included), and its state -/
structure ArchOk (a : Arch W (Hs.S W)) : Prop where
  spec : Spec o P Hs a.views a.ancs a.st
  root : a.views.map (·.root) = a.leaves.map (root o DomainTagNumber.nd P.dI)
  room : ∀ l ∈ a.leaves, l.length ≤ 2 ^ P.dI
end LedgerRules.ChainCircuits
