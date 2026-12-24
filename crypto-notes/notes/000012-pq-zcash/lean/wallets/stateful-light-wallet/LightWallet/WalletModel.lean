/-! Wallet, symbolic model: terms, device, Rec, ledger facts. -/
namespace LightWalletModel
inductive W | n (k : Nat) | nil | c (a b : W) | H (t : Nat) (x : W) deriving DecidableEq, Repr
def L : List W → W | [] => .nil | a :: l => .c a (L l)
@[simp] theorem L_inj : ∀ {l l' : List W}, L l = L l' ↔ l = l'
  | [], [] => by simp
  | [], _ :: _ => by simp [L]
  | _ :: _, [] => by simp [L]
  | a :: l, b :: l' => by simp [L, L_inj (l := l) (l' := l')]
/-- full-length tagged hash: a free term (no collisions, also across tags) -/
def h (t : Nat) (l : List W) : W := .H t (L l)
@[simp] theorem h_inj {t t' l l'} : h t l = h t' l' ↔ t = t' ∧ l = l' := by simp [h]
def val : W → Nat | .n k => k | _ => 0
/-- short fields are ARBITRARY functions (no injectivity); pads unmask; KEM is correct and its key fixes the coin -/
structure Prim where
  M : Nat
  post : W → W → W → List (W × Nat)  -- keys that a post lists: any function of chg, tag, text
  cut : W → W
  mask : W → W → W
  unmask : W → W → W
  um : ∀ p m, unmask p (mask p m) = m
  ek : W → W
  ct : W → W → W
  key : W → W → W
  dec : W → W → Option W
  kem : ∀ s r, dec s (ct (ek s) r) = some (key (ek s) r)
  key_inj : ∀ e r r', key e r = key e r' → r = r'
structure Keys where (avk vr : W) deriving DecidableEq
def Keys.ik (q : Keys) := h 100 [q.vr]
def Keys.ovk (q : Keys) := h 101 [q.vr]
def Keys.chg (q : Keys) := h 102 [q.vr]
def Keys.sec (q : Keys) (idx : W) := h 3 [q.vr, idx]
def pk (avk s : W) := h 1 [avk, s]
def kk (rcm p : W) := h 2 [rcm, p]
def CM (k psi : W) (v : Nat) := h 4 [k, psi, .n v]
structure Note where (s rcm psi : W) (v : Nat) deriving DecidableEq
def Note.cm (avk : W) (x : Note) := CM (kk x.rcm (pk avk x.s)) x.psi x.v
def Note.nf (avk : W) (x : Note) (e : Nat) := h 5 [avk, x.s, x.rcm, x.psi, .n e]
def pad (g bl : W) := h 6 [g, bl]
inductive Act | spend (x : Note) | out (k g bl : W) (v : Nat) deriving DecidableEq
def Act.al (avk : W) : Act → W
  | .spend x => h 7 [x.cm avk] | .out k g bl v => h 8 [CM k (pad g bl) v]
def Act.pair (avk : W) (e : Nat) : Act → W × W
  | .spend x => (x.nf avk e, x.nf avk (e+1)) | .out k g bl v => (CM k (pad g bl) v, pad g bl)
structure Grp where (avk : W) (acts : List Act) (coin : W) deriving DecidableEq
def Grp.D (g : Grp) (fa : W) := h 9 [g.avk, L (g.acts.map (Act.al g.avk)), fa, g.coin]
structure Ent where (tag chk fld txt : W) deriving DecidableEq
structure Opn where (u t chk fpx ct : W) deriving DecidableEq
structure Bun where
  (pre : List Grp) (last : Grp) (kchg : W) (w emax : Nat) (ids : List W) (ents : List Ent) (ops : List Opn)
  deriving DecidableEq
def fa (kchg : W) (w emax : Nat) := h 10 [kchg, .n w, .n emax]
def Bun.D (b : Bun) := b.last.D (fa b.kchg b.w b.emax)
def Bun.Dpre (b : Bun) := b.pre.map (·.D .nil)
def Bun.grps (b : Bun) := b.pre ++ [b.last]
def Bun.acts (b : Bun) : List (W × Act) := b.grps.flatMap fun g => g.acts.map (g.avk, ·)
def Bun.feeCm (b : Bun) (fee : Nat) := CM b.kchg b.D (b.w - fee)
/-- input notes, as commitments -/
def Bun.ins (b : Bun) : List W := b.acts.filterMap fun | (a, .spend x) => some (x.cm a) | _ => none
/-- what the txid covers -/
def Bun.tx (b : Bun) := (b.Dpre, b.D, b.ids, b.ents, b.ops)
structure Anc where (lv hist : List (List W)) deriving DecidableEq
structure Form where (b : Bun) (fee e : Nat) (anc : Anc) deriving DecidableEq
/-- the public row: all that Rec reads -/
structure Row where
  (pairs : List (W × W)) (Dpre : List W) (D : W) (ents : List Ent) (ops : List Opn) (fee e : Nat) (cmc : W) (ids : List W)
  deriving DecidableEq
def Form.pairs (f : Form) := f.b.acts.map fun p => p.2.pair p.1 f.e
def Form.row (f : Form) : Row := ⟨f.pairs, f.b.Dpre, f.b.D, f.b.ents, f.b.ops, f.fee, f.e, f.b.feeCm f.fee, f.b.ids⟩
/-! addresses, channels -/
def V := 4
structure Str where (pk : W) (lab : List (W × W)) (ek : W) deriving DecidableEq
def Str.fp (s : Str) := h 11 [s.pk, L (s.lab.map fun p => .c p.1 p.2), s.ek]
variable (P : Prim)
def aidx (a : Nat) : W := .c (.n 12) (.n a)   -- 12: the format byte
def labU (q : Keys) (a i : Nat) := P.cut (h 106 [q.ik, .n a, .n i])
def labT (q : Keys) (a i : Nat) := P.mask (h 107 [q.ik, labU P q a i]) (.n (4*a+i))
def dk (q : Keys) (a : Nat) := h 104 [q.ik, .n a]
def addr (q : Keys) (a : Nat) : Str :=
  ⟨pk q.avk (q.sec (aidx a)), (List.range V).map fun i => (labU P q a i, labT P q a i), P.ek (dk q a)⟩
/-- a channel's index i packs the label i % 4 and the drawn byte i / 4 -/
def coinK (y : Keys) (s : Str) (i : Nat) := h 110 [y.ovk, s.fp, .n i]
def mkK (k' fp : W) (i : Nat) (ct : W) := h 12 [k', fp, .n i, h 13 [ct]]
def chan (y : Keys) (s : Str) (i : Nat) := mkK (P.key s.ek (coinK y s i)) s.fp (i % 4) (P.ct s.ek (coinK y s i))
def name (K : W) (m : Nat) := P.cut (h 111 [K, .n m])
def chk (k y tag : W) := P.cut (h 112 [k, P.cut y, tag])
def bit (b : Bool) : W := .n b.toNat
def rcmO (k psi tag : W) (v : Nat) (z : Bool) (txt : W) := h 114 [k, psi, tag, .n v, bit z, h 14 [txt]]
def ent (k y tag : W) (v : Nat) (txt : W) : Ent :=
  ⟨tag, chk P k y tag, P.mask (h 113 [k, y, tag]) (.n v), P.mask (h 109 [k, y]) txt⟩
def opn (y : Keys) (s : Str) (i : Nat) (D : W) : Opn :=
  let l := s.lab.getD (i % 4) (.nil, .nil)
  ⟨l.1, l.2, chk P s.fp D l.1, P.mask (h 108 [y.ovk, D, l.1]) (.c s.fp (.n (i / 4))),
    P.ct s.ek (coinK y s i)⟩
/-! the device: every coin, tag, number and input is the host's free choice -/
inductive RA
  | spend (x : Note) (tag : W)
  | own (g bl : W) (v : Nat) (tag txt : W)
  | pay (s : Str) (i m : Nat) (g bl : W) (v : Nat) (txt : W) deriving DecidableEq
structure RG where (acts : List RA) (coin : W) deriving DecidableEq
structure Req where (pre : List RG) (last : RG) (w emax : Nat) (ids : List W) (idtag : W) deriving DecidableEq
def ownNote (y : Keys) (psi tag : W) (v : Nat) (z : Bool) (txt : W) : Note :=
  ⟨y.sec (h 115 [y.chg, psi]), rcmO y.chg psi tag v z txt, psi, v⟩
def RA.act (y : Keys) : RA → Act
  | .spend x _ => .spend x
  | .own g bl v tag txt =>
      let x := ownNote y (pad g bl) tag v false txt; .out (kk x.rcm (pk y.avk x.s)) g bl v
  | .pay s i m g bl v txt =>
      .out (kk (rcmO (chan P y s i) (pad g bl) (name P (chan P y s i) m) v (m == 0) txt) s.pk) g bl v
def RA.ent (y : Keys) (D : W) (w : Nat) : RA → Ent
  | .spend _ tag => LightWalletModel.ent P y.chg D tag w .nil
  | .own g bl v tag txt => LightWalletModel.ent P y.chg (pad g bl) tag v txt
  | .pay s i m g bl v txt => LightWalletModel.ent P (chan P y s i) (pad g bl) (name P (chan P y s i) m) v txt
def RA.opn (y : Keys) (D : W) : RA → Option Opn
  | .pay s i 0 _ _ _ _ => some (LightWalletModel.opn P y s i D) | _ => none
def RG.grp (y : Keys) (g : RG) : Grp := ⟨y.avk, g.acts.map (RA.act P y), g.coin⟩
def Req.acts (r : Req) : List RA := (r.pre ++ [r.last]).flatMap (·.acts)
def Req.ents (y : Keys) (r : Req) (D : W) : List Ent :=
  r.acts.map (RA.ent P y D r.w) ++ (if r.ids = [] then [] else [ent P y.chg D r.idtag r.w .nil])
def feeNote (y : Keys) (tags Dpre : List W) (D : W) (v : Nat) : Note :=
  ⟨y.sec (h 103 [y.chg, L tags, L Dpre]), h 105 [y.chg, L tags, L Dpre], D, v⟩
def build (y : Keys) (r : Req) : Bun :=
  let pre := r.pre.map (RG.grp P y)
  let x := feeNote y ((r.ents P y .nil).map (·.tag)) (.c (L r.ids) (.n r.w) :: pre.map (·.D .nil)) .nil 0
  let k := kk x.rcm (pk y.avk x.s)
  let D := (r.last.grp P y).D (fa k r.w r.emax)
  ⟨pre, r.last.grp P y, k, r.w, r.emax, r.ids, r.ents P y D, r.acts.filterMap (RA.opn P y D)⟩
/-! Rec -/
def opens (q : Keys) (D : W) (o : Opn) : Option (W × Nat) :=
  let j := val (P.unmask (h 107 [q.ik, o.u]) o.t)
  let s := addr P q (j / 4)
  let ct := o.ct
  if o.u = labU P q (j/4) (j%4) ∧ o.chk = chk P s.fp D o.u then
    (P.dec (dk q (j/4)) ct).map fun k' => (mkK k' s.fp (j%4) ct, j/4) else none
def fitO (q : Keys) (k s : W) (pr : W × W) (en : Ent) (z : Bool) : Option Note :=
  let v := val (P.unmask (h 113 [k, pr.2, en.tag]) en.fld)
  let x : Note := ⟨s, rcmO k pr.2 en.tag v z (P.unmask (h 109 [k, pr.2]) en.txt), pr.2, v⟩
  if en.chk = chk P k pr.2 en.tag ∧ pr.1 = x.cm q.avk then some x else none
def fitK (q : Keys) (K : W × Nat) (p : (W × W) × Ent) (m : Nat) : Option Note :=
  if p.2.tag = name P K.1 m then fitO P q K.1 (q.sec (aidx K.2)) p.1 p.2 (m == 0) else none
def rowW (q : Keys) (r : Row) (en : Ent) := val (P.unmask (h 113 [q.chg, r.D, en.tag]) en.fld)
def tryF (q : Keys) (r : Row) (en : Ent) : Option Note :=
  let x := feeNote q (r.ents.map (·.tag)) (.c (L r.ids) (.n (rowW P q r en)) :: r.Dpre) r.D (rowW P q r en - r.fee)
  if en.chk = chk P q.chg r.D en.tag ∧ r.cmc = x.cm q.avk then some x else none
def fits (q : Keys) (Ks : List (W × Nat)) (r : Row) : List Note :=
  ((r.pairs.zip r.ents).flatMap fun p =>
    (fitO P q q.chg (q.sec (h 115 [q.chg, p.1.2])) p.1 p.2 false).toList.filter
      (fun _ => r.ents.any fun en => (tryF P q r en).isSome) ++
    Ks.flatMap fun K => (List.range P.M).filterMap (fitK P q K p))
  ++ r.ents.filterMap (tryF P q r)
def creds (q : Keys) (Ks : List (W × Nat)) (r : Row) : List Note := (fits P q Ks r).filter (0 < ·.v)
def posted (q : Keys) (r : Row) : List (W × Nat) :=
  (((r.pairs.zip r.ents).filter fun p => (fitO P q q.chg (q.sec (h 115 [q.chg, p.1.2])) p.1 p.2 false).isSome).flatMap fun p =>
    P.post q.chg p.2.tag (P.unmask (h 109 [q.chg, p.1.2]) p.2.txt)).filter fun _ => r.ents.any fun en => (tryF P q r en).isSome
def opened (q : Keys) (rows : List Row) : List (W × Nat) := rows.flatMap fun r =>
  ((r.ops.filterMap (opens P q r.D)).filter fun K => (r.pairs.zip r.ents).any fun p => (fitK P q K p 0).isSome)
  ++ posted P q r
/-! chains -/
structure Blk where (forms : List Form) (mints : List (W × W × Nat)) deriving DecidableEq
abbrev Chain := List Blk
def blk (C : Chain) (i : Nat) : Blk := C.getD i ⟨[], []⟩
def Form.leaves (f : Form) := f.pairs.map (·.1) ++ [f.b.feeCm f.fee]
def Blk.leaves (B : Blk) := B.forms.flatMap Form.leaves ++ B.mints.map fun m => CM m.1 (h 15 [m.2.1]) m.2.2
def rows (C : Chain) : List Row := C.flatMap fun B => B.forms.map Form.row
def Mined (C : Chain) (i : Nat) (f : Form) : Prop := f ∈ (blk C i).forms
instance : Decidable (Mined C i f) := by unfold Mined; infer_instance
/-- Rec(keys, C): note x is credited at height i -/
def Rec (q : Keys) (C : Chain) (i : Nat) (x : Note) : Prop :=
  ∃ f ∈ (blk C i).forms, x ∈ creds P q (opened P q (rows C)) f.row
instance : Decidable (Rec P q C i x) := by unfold Rec; infer_instance
/-- lo r: first file read for 'absent' (0 if unused); ancs r: the filed anchors of an erased plan whose witness never left -/
structure Par where (E lag fin : Nat) (lo : Req → Nat) (ancs : Req → Option (List Anc))
def filed (f : Form) (y : Nat) : List W := f.pairs.map fun p => if y = f.e then p.1 else p.2
def Tf (p : Par) (C : Chain) (y : Nat) : List W :=
  (List.range p.E).flatMap fun i => (blk C (y*p.E+i)).forms.flatMap (filed · y)
def ancAt (p : Par) (C : Chain) (l : Nat) : Anc :=
  ⟨(List.range l).map fun i => (blk C i).leaves, (List.range ((l-1-p.lag)/p.E)).map (Tf p C)⟩
def Anc.has (A : Anc) (w : W) : Prop := ∃ l ∈ A.lv, w ∈ l
instance : Decidable (Anc.has A w) := by unfold Anc.has; infer_instance
/-- (psi, cm) of each note a form makes -/
def Form.made (f : Form) : List (W × W) :=
  (f.b.acts.filterMap fun | (_, .out k g bl v) => some (pad g bl, CM k (pad g bl) v) | _ => none)
  ++ [(f.b.D, f.b.feeCm f.fee)]
/-- the ledger facts on a chain, as hypotheses, for the recursive design -/
structure Valid (p : Par) (C : Chain) : Prop where
  anc : ∀ i f, Mined C i f → ∃ l, l ≤ i ∧ f.anc = ancAt p C l
  inp : ∀ i f, Mined C i f → ∀ w ∈ f.b.ins, f.anc.has w
  some : ∀ i f, Mined C i f → f.b.ins ≠ [] ∨ f.b.ids ≠ []
  once : ∀ i f j g, Mined C i f → Mined C j g → ∀ w, (w ∈ f.b.ins ∧ w ∈ g.b.ins ∨ w ∈ f.b.ids ∧ w ∈ g.b.ids) →
    i = j ∧ f = g
  psi : ∀ i f j g, Mined C i f → Mined C j g → ∀ x ∈ f.made, ∀ y ∈ g.made, x.1 = y.1 → i = j ∧ f = g ∧ x = y
  life : ∀ i f, Mined C i f → f.e ≤ f.b.emax ∧ f.e * p.E ≤ i ∧ i < (f.e + 2) * p.E
  nodup : ∀ i, (blk C i).leaves.Nodup
  leaf1 : ∀ i j k k' psi v v', CM k psi v ∈ (blk C i).leaves → CM k' psi v' ∈ (blk C j).leaves → i = j ∧ v = v'
/-- authority: a mined bundle with a group of y's account has a pressed txid;
    Pr is the set of requests the device of y ever signed, from any host -/
def Auth (y : Keys) (Pr : Req → Prop) (C : Chain) : Prop :=
  ∀ i f, Mined C i f → ∀ g ∈ f.b.grps, g.avk = y.avk → ∃ r, Pr r ∧ (build P y r).tx = f.b.tx
end LightWalletModel
