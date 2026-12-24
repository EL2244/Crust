import LedgerRules.DeviceAccounts
/-! FOUNDING of a shared account. Checks are slots 143-152; no tag of its own. -/
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (KL : W → W × W) (r d : Nat) (sd : W)
/-- masking of words (xor), reading of a number word, the post inside a memo -/
structure Mask (W : Type) where
  x : W → W → W
  nat : W → Nat
  post : List W → List W
def findKey : W := sub o sd 2 []
def nu (label : W) : W := o.H DomainTagNumber.acc [label]
def partOf (f v : W) : W := sub o f 4 [v]
def wrapPad (pt A : W) : W := sub o pt 5 [A]
def sealPad (vf A : W) (k : Nat) : W := sub o vf 6 [A, o.num k]
def leafOf (label : W) : W := let k := myLeaf o KL sd label; o.H DomainTagNumber.kl [k.1, k.2]
/-- what a reader of the seal gets -/
structure Op (W : Type) where
  (label lz vf mk0 : W)
  t : U
  p : Nat
  (lv tags : List W)
  deriving DecidableEq
def Op.root (y : Op W) : W := ChainCircuits.root o DomainTagNumber.kn d y.lv
def Op.vr (y : Op W) : W := o.H DomainTagNumber.vr [y.vf, y.mk0]
def Op.avk (y : Op W) : W := auOf (val o) 1 d y.t [y.root o d, o.H DomainTagNumber.hv [y.vr o]]
/-- the founding policy: ALL places (check 147) -/
def avkF (t : U) (lv : List W) (vf : W) : W := auOf (val o) 1 d (if P.off (.slot 147) then t else .ofNat lv.length) [root o DomainTagNumber.kn d lv, o.H DomainTagNumber.hv [vf]]
def Op.card (y : Op W) : Card W := ⟨false, y.label, y.t, y.lv.length, y.p, y.root o d, y.vr o, (myLeaf o KL sd y.label).1, y.lz⟩
def Op.tag (y : Op W) : W := y.tags.getD y.p (zero o)
structure Jn (W : Type) where
  (label lz : W)
  t : U
  p : Nat
  (lv cs : List W)
  (b nk rcm psi : W)
  deriving DecidableEq
/-- check 143: the device puts in its own leaf and part -/
def Jn.fill (J : Jn W) : Jn W := if P.off (.slot 143) then J else
  { J with lv := J.lv.set J.p (leafOf o KL sd J.label), cs := J.cs.set J.p (partOf o (findKey o sd) (nu o J.label)) }
def Jn.vf (J : Jn W) : W := o.H DomainTagNumber.vr (J.label :: J.lz :: u (val o) P (.slot 146) ((val o).n J.t) :: J.cs)
def Jn.pak (J : Jn W) : PK W := ⟨avkF o P d J.t J.lv (J.vf o P), J.b, J.nk, zero o⟩
def Jn.mk0 (J : Jn W) : W := mkOf (val o) P J.nk ((J.pak o P d).hd o) J.rcm J.psi
def Jn.op (J : Jn W) (tags : List W) : Op W := ⟨J.label, J.lz, J.vf o P, J.mk0 o P d, J.t, J.p, J.lv, tags⟩
def Jn.card (J : Jn W) : Card W := ((J.fill o P KL sd).op o P d []).card o KL d sd
/-- parsing: a place in lists of one length -/
def Jn.fits (J : Jn W) : Bool := J.p < J.lv.length && J.cs.length == J.lv.length && J.lv.length ≤ 2 ^ d
/-- the word drawn for the comparison; it reads no test but parsing -/
def Jn.word (J : Jn W) : Option W := if J.fits d then some ((J.card o P KL d sd).avk o d sd) else none
def Jn.cks (J : Jn W) : Bool := J.fits d && (P.off (.slot 144) || 2 ≤ J.t.toNat && J.t.toNat ≤ J.lv.length && J.lv.length ≤ r) &&
  (P.off (.slot 145) || (J.fill o P KL sd).lv.Nodup) &&
  (!P.off (.slot 143) || J.lv[J.p]? == some (leafOf o KL sd J.label))      -- the recursive design's test, only if check 143 is deleted
def join (J : Jn W) : Option (Card W × W) := let c := J.card o P KL d sd
  if J.cks o P KL r d sd then some (c, c.tag o d sd) else none
variable (m : Mask W)
def sealOf (A : W) (y : Op W) (cs : List W) : List W := let e k w := m.x w (sealPad o y.vf A k)
  [nu o y.label, e 1 y.label, e 2 (o.num (y.t.toNat + 2 ^ 64 * y.lv.length : Nat)), e 3 y.lz, e 4 y.mk0] ++ (List.range y.lv.length).flatMap fun i =>
    [m.x y.vf (wrapPad o (cs.getD i (zero o)) A), e (6 + 3 * i) (y.lv.getD i (zero o)), e (7 + 3 * i) (y.tags.getD i (zero o))]
def tryAt (f A : W) (s : List W) (i : Nat) : Option (Op W) := let g k := s.getD k (zero o)
  let vf := m.x (g (5 + 3 * i)) (wrapPad o (partOf o f (g 0)) A); let e k := m.x (g k) (sealPad o vf A k)
  let w := m.nat (e 2); let ns := List.range (w / 2 ^ 64 % 256)
  if nu o (e 1) = g 0 then some ⟨e 1, e 3, vf, e 4, .ofNat w, i, ns.map fun j => e (6 + 3 * j), ns.map fun j => e (7 + 3 * j)⟩ else none
/-- THE READER: a function of the find key and the signed part -/
def opn (f : W) (h : Hd W) : Option (Op W) := (List.range (2 ^ d)).findSome? (tryAt o m f (h.As.getLastD (zero o)) (m.post h.memo))
def Op.pak (y : Op W) (b nk : W) : PK W := ⟨avkF o P d y.t y.lv y.vf, b, nk, zero o⟩
/-- the found press: the device reads the seal as a restored wallet would, and signs under the founding policy -/
def pressFd (chk : W → W → SReq W → Option (List (Shown W))) (q : SReq W) (b nk : W) : Option (List (W × W)) :=
  (opn o d m (findKey o sd) q.hd).bind fun y => let c := y.card o KL d sd; let k := y.pak o P d b nk
    if (P.off (.slot 149) || y.tag o == c.tag o d sd) &&
      (P.off (.slot 148) || (q.acts true).length == 1 && (q.acts true).all fun n => n.pk == k.pk o P && k.mkk o P n == y.mk0) &&
      (q.lo == 0 && q.hi == q.hd.As.length && q.tau.isNone && q.hd.coin == 0 && q.hd.vbal == 0 &&
        (P.off (.slot 150) || (chk (y.avk o d) (y.vr o) q).any fun ls => ls.length == (q.paid o P).length && ls.all (·.kept)))
    then (sign o P byWord (fun _ _ => true) k.au q).map (·.2.map fun s => (c.key, s.2)) else none
/-- SHOW on a shared card: the address and the root X that its fingerprint reads -/
def shw (c : Card W) (en : W) (j : Nat) (vf mk0 : W) (e : U) (pt : Path W Bool) : Option (W × W) :=
  if (P.off (.slot 151) || en == c.tag o d sd) && !c.single && (P.off (.slot 152) || c.vr == o.H DomainTagNumber.vr [vf, mk0]) && pt.length == P.dI + P.dH
  then some (c.pk o P d sd j, (val o).climb DomainTagNumber.nd (Hs.Nf (val o) mk0 e) pt) else none
/-- the payer's host: X is the root of a prefix of the list of nodes (2^g blocks each) whose root is the rt that it proves on -/
def hostOk (X rt : W) (L : List W) (k g : Nat) : Bool := g ≤ P.dH && X == root o DomainTagNumber.nd (P.dH - g) (L.take k) && rt == root o DomainTagNumber.nd (P.dH - g) L
/-- the rows from leaves and the signers' pairs -/
def rowsL (t : U) (lv : List W) (hv : W) (pr : Nat → W × W) (s : List Nat) : List (Row W U Bool) :=
  ⟨[root o DomainTagNumber.kn d lv, hv], [t], [], []⟩ :: (s ++ List.replicate (r - s.length) (s.getLastD 0)).map fun i => ⟨[(pr i).1, (pr i).2], [], [], pathOf o DomainTagNumber.kn d lv i⟩
end LedgerRules.ChainCircuits
