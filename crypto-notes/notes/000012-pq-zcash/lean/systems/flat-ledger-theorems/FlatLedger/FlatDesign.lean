import Extraction.SupplyAuthority
/-! The flat design. Words W have 64 bytes, K 32 bytes, Cm omega bytes; names and numbers are naturals.
Inputs and outputs count from 0; families indexed by inputs or outputs are maps on the naturals, read below n.
The parameter identifier pid is a constant of the encoding of calls. -/
namespace FlatLedger

/-- Signed data. rest holds branch, expiry and the transparent part; ents and chg are the memo. -/
structure Signed (Cm Rest Ent : Type) where
  n : ℕ
  vbal : ℤ
  rest : Rest
  outs : List Cm
  ents : List Ent
  chg : ℕ
  a : ℕ

/-- The tagged calls of h. A word c is none (0) or some cm (cm, 0, 1); id likewise. nd false / true: note tree / file. uw is the upgrade word. -/
inductive Call (W K Cm VK Id Rest Ent Dem : Type) where
  | vk (v : VK)
  | kd (x uw : W)
  | ak (bl : K) (kd : W)
  | nk (nk : K)
  | pk (ak x : W)
  | ow (rcm : K) (pk : W)
  | cm (ow : W) (a j v : ℕ)
  | k1 (nk : K) (c : Cm)
  | k2 (rcm : K) (c : Cm)
  | nf (kx : K) (c : Cm) (f : ℕ)
  | dm (s : K) (f : ℕ)
  | nm (y : W)
  | B (θ : K) (D : W) (n : ℕ)
  | D (prev : W) (c : Option Cm) (i : ℕ)
  | fe0 (ow : W) (w cap lmax : ℕ)
  | fe1 (x : W) (id : Option Id)
  | tx (s : Signed Cm Rest Ent)
  | en (d : Dem)
  | ch (ok : K) (η : W)
  | pd (ok : K) (a : ℕ)
  | w1 (kx ν : K) (i : ℕ)
  | w2 (bl ν : K) (i : ℕ)
  | nd (file : Bool) (ht : ℕ) (l r : W)
  | fl (k0 k1 k2 k3 : ℕ)

/-- Parameters: an arbitrary h, cuts, formats, signer, delivery, time and capacity. -/
structure Par (W : Type) where
  (K Cm VK Sig Id Rest Ent Dem DK EK Text Coin : Type)
  [dCm : DecidableEq Cm] [dId : DecidableEq Id]
  h : Call W K Cm VK Id Rest Ent Dem → W
  /-- first omega bytes, first 32 bytes, first 7 bytes -/
  cut : W → Cm
  c32 : W → K
  c7 : W → ℕ
  /-- 32 bytes as an integer, bit 255 cleared, bit 0 set: strictly between the sentinels 0 and top of a sorted list -/
  fmt : K → ℕ
  top : ℕ
  fmt_pos : ∀ k, 0 < fmt k
  fmt_lt : ∀ k, fmt k < top
  xor : K → K → K
  xor_cancel : ∀ a b, xor (xor a b) b = a
  sxor : Sig → Sig → Sig
  sxor_cancel : ∀ a b, sxor (sxor a b) b = a
  /-- the stream under tag st: any function -/
  st : K → Sig
  Ver : VK → K → Sig → Prop
  Enc : EK → ℕ × K × Text → Coin → Ent
  Dec : DK → Ent → Option (ℕ × K × Text)
  dem : Ent → Dem
  J : ℕ
  (E γ Λ dE dN dF room : ℕ)
  E_pos : 0 < E
  lag : γ + Λ ≤ E
  fitN : E * room ≤ 2 ^ dN
  fitF : E * room / 3 < 2 ^ dF
  /-- the words 0 and (cm, beta, 1); beta has a field of X values -/
  zero : W
  leaf : Cm → ℕ → W
  X : ℕ
  X_ge : 2 ^ dE ≤ X
  leaf_inj : ∀ c c' β β', β < X → β' < X → leaf c β = leaf c' β' → c = c' ∧ β = β'
  leaf_ne : ∀ c β, leaf c β ≠ zero
  /-- transparent inputs named in the signed data; capacity of the type of (branch, n, l), if any;
  the remaining tests at height t (expiry, branch, transparent side) -/
  tins : Rest → List Id
  cap : Rest → ℕ → ℕ → Option ℕ
  ok : ℕ → Signed Cm Rest Ent → Bool
attribute [instance] Par.dCm Par.dId

namespace Par
variable {W : Type} (P : Par W)
abbrev Cl := Call W P.K P.Cm P.VK P.Id P.Rest P.Ent P.Dem
abbrev Sd := Signed P.Cm P.Rest P.Ent
/-- The first 32 bytes in the format fmt, which fixes two of the 256 bits and leaves the 254 bits. -/
def bits (x : W) : ℕ := P.fmt (P.c32 x)
def name (y : W) : ℕ := P.bits (P.h (.nm y))
def tid (s : P.Sd) : P.K := P.c32 (P.h (.tx s))
def idOf (s : P.Sd) : Option P.Id := (P.tins s.rest).head?
def kd (vk : P.VK) (uw : W) : W := P.h (.kd (P.h (.vk vk)) uw)
def pk (kd : W) (bl nk : P.K) : W := P.h (.pk (P.h (.ak bl kd)) (P.h (.nk nk)))
def com (ow : W) (a j v : ℕ) : P.Cm := P.cut (P.h (.cm ow a j v))

structure Opening where
  kd : W
  (bl nk rcm : P.K)
  (v a j : ℕ)
/-- What B opens to. -/
structure Plan where
  θ : P.K
  n : ℕ
  c : ℕ → Option P.Cm
  ow0 : W
  (w cap lmax : ℕ)
  id : Option P.Id
/-- A form; nf1 is 0 (absent) when p = 0. -/
structure Form where
  sd : P.Sd
  (l fee : ℕ)
  cm0 : P.Cm
  (nf0 nf1 : ℕ → ℕ)
structure Stmt where
  f : P.Form
  rt : W
  R : List W
structure Ports where
  (y0 y1 : ℕ → W)
  B : W
  ν : P.K
  wr : ℕ → P.K
  ct : P.Sig
structure Read (W : Type) where
  (k0 k1 k2 k3 : ℕ)
  path : List (Bool × W)
structure InW where
  real : Bool
  (bl nk rcm : P.K)
  (v a j β : ℕ)
  s : P.K
  path : List (Bool × W)
  read : ℕ → Read W
structure Wit where
  vk : P.VK
  uw : W
  σ : P.Sig
  (k θ : P.K)
  (w cap lmax : ℕ)
  ow : ℕ → W
  v' : ℕ → ℕ
  ins : ℕ → P.InW
/-- A form with the height of its block. -/
structure Mined where
  t : ℕ
  f : P.Form
/-- A slot as the validator sees it. -/
structure Slot where
  (t e : ℕ)
  p : Bool
  (nf0 nf1 : ℕ)

variable {P}
namespace Opening
variable (o : P.Opening)
def ow : W := P.h (.ow o.rcm (P.pk o.kd o.bl o.nk))
def cm : P.Cm := P.com o.ow o.a o.j o.v
def kx : P.K := P.xor (P.c32 (P.h (.k1 o.nk o.cm))) (P.c32 (P.h (.k2 o.rcm o.cm)))
def y (f : ℕ) : W := P.h (.nf o.kx o.cm f)
def nf (f : ℕ) : ℕ := P.name (o.y f)
def pad (ν : P.K) (i : ℕ) : P.K := P.xor (P.c32 (P.h (.w1 o.kx ν i))) (P.c32 (P.h (.w2 o.bl ν i)))
end Opening
def Plan.D (q : P.Plan) : ℕ → W
  | 0 => P.h (.fe1 (P.h (.fe0 q.ow0 q.w q.cap q.lmax)) q.id)
  | i+1 => P.h (.D (q.D i) (q.c i) (i+1))
def Plan.B (q : P.Plan) : W := P.h (.B q.θ (q.D q.n) q.n)

/-! Time -/
variable (P)
def era (t : ℕ) : ℕ := t / P.E
def ix (l : ℕ) : ℕ := (l - P.γ) / P.E
def pb (l : ℕ) : Bool := decide (P.ix l < P.era (l + P.Λ - 1))

/-! Trees and files -/
def tn (tr : Bool) (lf : ℕ → W) : ℕ → ℕ → W
  | 0, p => lf p
  | d+1, p => P.h (.nd tr (d+1) (tn tr lf d (2*p)) (tn tr lf d (2*p+1)))
def up (tr : Bool) (ht : ℕ) (x : W) (z : Bool × W) : P.Cl := if z.1 then .nd tr (ht+1) z.2 x else .nd tr (ht+1) x z.2
/-- Climb from x at height ht; directions are free. -/
def climb (tr : Bool) : ℕ → W → List (Bool × W) → W
  | _, x, [] => x
  | ht, x, z :: zs => climb tr (ht+1) (P.h (P.up tr ht x z)) zs
def key (l : List ℕ) (j : ℕ) : ℕ := (0 :: l.mergeSort (fun a b => decide (a ≤ b))).getD j P.top
def fcall (l : List ℕ) (j : ℕ) : P.Cl := .fl (P.key l (3*j)) (P.key l (3*j+1)) (P.key l (3*j+2)) (P.key l (3*j+3))
def fileRoot (l : List ℕ) : W := P.tn true (fun j => P.h (P.fcall l j)) P.dF 0

variable {P}
def Form.cms (f : P.Form) : List P.Cm := f.cm0 :: f.sd.outs
def Mined.slot (x : P.Mined) (i : ℕ) : Slot := ⟨x.t, P.ix x.f.l, P.pb x.f.l, x.f.nf0 i, x.f.nf1 i⟩
def Mined.slots (x : P.Mined) : List Slot := (List.range x.f.sd.n).map x.slot
variable (P) in
/-- The name dated with the era of the block. -/
def filed (s : Slot) : ℕ := if P.era s.t = s.e then s.nf0 else s.nf1
variable (P) in
/-- Slot b, tested after the submission of a, is not refused on its account. -/
def Passes (a b : Slot) : Prop :=
  ¬ (P.era a.t = b.e ∧ P.filed a = b.nf0) ∧ ¬ (b.p = true ∧ P.era a.t = b.e + 1 ∧ P.filed a = b.nf1)
def pre (ch : List P.Mined) (l : ℕ) : List P.Mined := ch.filter (·.t < l)
def slots (ch : List P.Mined) : List Slot := ch.flatMap (·.slots)
def F (ch : List P.Mined) (f : ℕ) : List ℕ := ((slots ch).filter (P.era ·.t = f)).map P.filed
def notes (ch : List P.Mined) (β : ℕ) : List P.Cm := (ch.filter (P.era ·.t = β)).flatMap (·.f.cms)
def nleaf (ch : List P.Mined) (p : ℕ) : W :=
  ((notes ch (p / 2 ^ P.dN))[p % 2 ^ P.dN]?).elim P.zero (P.leaf · (p / 2 ^ P.dN))
def root (ch : List P.Mined) : W := P.tn false (nleaf ch) (P.dE + P.dN) 0
/-- The statement that the validator derives. -/
def stmt (ch : List P.Mined) (f : P.Form) : P.Stmt :=
  ⟨f, root (pre ch f.l), (List.range (P.ix f.l)).map fun g => P.fileRoot (F (pre ch f.l) g)⟩
def pool (ch : List P.Mined) : ℤ := - (ch.map fun x => x.f.sd.vbal + (x.f.fee : ℤ)).sum
def load (ch : List P.Mined) (t : ℕ) : ℕ := ((ch.filter (·.t = t)).map (·.f.sd.n)).sum

/-- The tests that read one form and its height. -/
structure Mined.Ok (x : P.Mined) : Prop where
  since : x.f.l ≤ x.t
  till : x.t < x.f.l + P.Λ
  fee0 : 0 < x.f.fee
  fee1 : x.f.fee < 2 ^ 51
  vbal : x.f.sd.vbal.natAbs < 2 ^ 51
  shape : x.f.sd.outs.length + 1 = x.f.sd.n
  one : P.pb x.f.l = false → ∀ i < x.f.sd.n, x.f.nf1 i = 0
  eras : P.era x.t + 1 < 2 ^ P.dE
  ty : ∃ K, P.cap x.f.sd.rest x.f.sd.n x.f.l = some K ∧ P.ix x.f.l ≤ K
  ok : P.ok x.t x.f.sd = true
/-- The native rules of the unpruned validator on a chain of len blocks. -/
structure Valid (len : ℕ) (ch : List P.Mined) : Prop where
  sorted : ch.Pairwise (·.t ≤ ·.t)
  below : ∀ x ∈ ch, x.t < len
  each : ∀ x ∈ ch, x.Ok
  names : (slots ch).Pairwise P.Passes
  room : ∀ t, load ch t ≤ P.room
/-- What the proof uses of Tr. -/
structure Tr (ch : List P.Mined) : Prop where
  once : (ch.flatMap fun x => P.tins x.f.sd.rest).Nodup
  funded : ∀ x ∈ ch, x.f.sd.vbal < 0 → P.tins x.f.sd.rest ≠ []

/-! The relation -/
def Read.Gap (r : Read W) (x : ℕ) : Prop := (r.k0 < x ∧ x < r.k1) ∨ (r.k1 < x ∧ x < r.k2) ∨ (r.k2 < x ∧ x < r.k3)
variable (P) in
def rcall (r : Read W) : P.Cl := .fl r.k0 r.k1 r.k2 r.k3
namespace Wit
variable (w : P.Wit)
def op (i : ℕ) : P.Opening :=
  ⟨P.kd w.vk w.uw, (w.ins i).bl, (w.ins i).nk, (w.ins i).rcm, (w.ins i).v, (w.ins i).a, (w.ins i).j⟩
def c (i : ℕ) : Option P.Cm := if (w.ins i).real then some (w.op i).cm else none
def ycall (i f : ℕ) : P.Cl := if (w.ins i).real then .nf (w.op i).kx (w.op i).cm f else .dm (w.ins i).s f
def plan (s : P.Sd) : P.Plan := ⟨w.θ, s.n, w.c, w.ow 0, w.w, w.cap, w.lmax, P.idOf s⟩
end Wit
structure Rel (x : P.Stmt) (q : P.Ports) (w : P.Wit) : Prop where
  path : ∀ i < x.f.sd.n, (w.ins i).real = true → (w.ins i).β < P.X ∧ (w.ins i).path.length = P.dE + P.dN ∧
    P.climb false 0 (P.leaf (w.op i).cm (w.ins i).β) (w.ins i).path = x.rt
  y0 : ∀ i < x.f.sd.n, q.y0 i = P.h (w.ycall i (P.ix x.f.l))
  y1 : ∀ i < x.f.sd.n, q.y1 i = if P.pb x.f.l then P.h (w.ycall i (P.ix x.f.l + 1)) else P.zero
  dummy : ∀ i < x.f.sd.n, (w.ins i).real = false → (w.ins i).v = 0
  read : ∀ i < x.f.sd.n, (w.ins i).real = true → ∀ f, (w.ins i).β ≤ f → f < P.ix x.f.l →
    ((w.ins i).read f).Gap ((w.op i).nf f) ∧ ((w.ins i).read f).path.length = P.dF ∧
    x.R[f]? = some (P.climb true 0 (P.h (P.rcall ((w.ins i).read f))) ((w.ins i).read f).path)
  outs : x.f.cms = (List.range x.f.sd.n).map fun j => P.com (w.ow j) x.f.sd.a j (w.v' j)
  chg : w.v' 0 + x.f.fee = w.w
  fee : x.f.fee ≤ w.cap
  cap : w.cap ≤ w.w
  wlt : w.w < 2 ^ 51
  vlt : ∀ i < x.f.sd.n, (w.ins i).v < 2 ^ 51 ∧ w.v' i < 2 ^ 51
  last : x.f.l ≤ w.lmax
  lmx : w.lmax < 2 ^ 56
  bal : (∑ i ∈ Finset.range x.f.sd.n, (w.ins i).v : ℕ) =
    ((∑ j ∈ Finset.Ico 1 x.f.sd.n, w.v' j : ℕ) : ℤ) + w.w + x.f.sd.vbal
  B : q.B = (w.plan x.f.sd).B
  ver : P.Ver w.vk (P.tid x.f.sd) w.σ
  ct : q.ct = P.sxor w.σ (P.st w.k)
  wr : ∀ i < x.f.sd.n, (w.ins i).real = true → q.wr i = P.xor w.k ((w.op i).pad q.ν i)
/-- The fields of an opening: 51, 256 and 8 bits. -/
def Opening.Rng (o : P.Opening) : Prop := o.v < 2 ^ 51 ∧ o.a < 2 ^ 256 ∧ o.j < 2 ^ 8
def Read.Small (ρ : Read W) : Prop := ρ.k0 < 2 ^ 256 ∧ ρ.k1 < 2 ^ 256 ∧ ρ.k2 < 2 ^ 256 ∧ ρ.k3 < 2 ^ 256
/-- The fields of a witness that Rel leaves free, for real and dummy inputs alike. -/
def Wit.Rng (w : P.Wit) (f : P.Form) : Prop :=
  ∀ i < f.sd.n, (w.ins i).a < 2 ^ 256 ∧ (w.ins i).j < 2 ^ 8 ∧ (w.ins i).path.length ≤ P.dE + P.dN ∧
    ∀ g < P.ix f.l, ((w.ins i).read g).Small ∧ ((w.ins i).read g).path.length ≤ P.dF
structure Tie (f : P.Form) (q : P.Ports) : Prop where
  n0 : ∀ i < f.sd.n, f.nf0 i = P.name (q.y0 i)
  n1 : P.pb f.l = true → ∀ i < f.sd.n, f.nf1 i = P.name (q.y1 i)
  a : f.sd.a = P.name q.B

/-! Device and Scan -/
variable (P)
structure Acct where
  vk : P.VK
  uw : W
  (bl nk : ℕ → P.K)
  dk : ℕ → P.DK
  ek : ℕ → P.EK
  ok : P.K
inductive Out where
  | pay (pk : W) (ek : P.EK) (v : ℕ) (rcm : P.K) (text : P.Text) (coin : P.Coin)
  | fill (ow : W) (e : P.Ent)
structure InR where
  u : ℕ
  rcm : P.K
  (v a j : ℕ)
/-- A request; outs j is read for 1 ≤ j < n. -/
structure Req where
  n : ℕ
  vbal : ℤ
  rest : P.Rest
  θ : P.K
  (w cap lmax : ℕ)
  ins : ℕ → Option P.InR
  outs : ℕ → P.Out
variable {P}
def Acct.kd (A : P.Acct) : W := P.kd A.vk A.uw
def Acct.pk (A : P.Acct) (u : ℕ) : W := P.pk A.kd (A.bl u) (A.nk u)
def Acct.op (A : P.Acct) (r : P.InR) : P.Opening := ⟨A.kd, A.bl r.u, A.nk r.u, r.rcm, r.v, r.a, r.j⟩
def Acct.rcm0 (A : P.Acct) (e : P.Ent) : P.K := P.c32 (P.h (.ch A.ok (P.h (.en (P.dem e)))))
def Acct.pad (A : P.Acct) (a : ℕ) : ℕ := P.c7 (P.h (.pd A.ok a))
def Out.ow : P.Out → W
  | .pay pk _ _ rcm _ _ => P.h (.ow rcm pk)
  | .fill x _ => x
def Out.v : P.Out → ℕ
  | .pay _ _ v _ _ _ => v
  | .fill _ _ => 0
def Out.ent : P.Out → P.Ent
  | .pay _ ek v rcm text coin => P.Enc ek (v, rcm, text) coin
  | .fill _ e => e
namespace Req
variable (r : P.Req) (A : P.Acct)
def ow0 : W := P.h (.ow (A.rcm0 (r.outs 1).ent) (A.pk 0))
/-- The opening of B that the device computes and logs. -/
def plan : P.Plan := ⟨r.θ, r.n, fun i => (r.ins i).map fun z => (A.op z).cm, r.ow0 A, r.w, r.cap, r.lmax, (P.tins r.rest).head?⟩
def a : ℕ := P.name (r.plan A).B
/-- The signed data that the device computes. -/
def sd : P.Sd :=
  ⟨r.n, r.vbal, r.rest, (List.range' 1 (r.n - 1)).map fun j => P.com (r.outs j).ow (r.a A) j (r.outs j).v,
    (List.range' 1 (r.n - 1)).map fun j => (r.outs j).ent, r.w ^^^ A.pad (r.a A), r.a A⟩
def vin (i : ℕ) : ℕ := (r.ins i).elim 0 (·.v)
/-- The tests of Approve. -/
structure Ok : Prop where
  two : 2 ≤ r.n
  cap : r.cap ≤ r.w
  wlt : r.w < 2 ^ 51
  lmx : r.lmax < 2 ^ 56
  vbal : r.vbal.natAbs < 2 ^ 51
  vin : ∀ i < r.n, r.vin i < 2 ^ 51
  vout : ∀ j < r.n, (r.outs j).v < 2 ^ 51
  bal : (∑ i ∈ Finset.range r.n, r.vin i : ℕ) = ((∑ j ∈ Finset.Ico 1 r.n, (r.outs j).v : ℕ) : ℤ) + r.w + r.vbal
/-- The change at a given fee. -/
def change (fee : ℕ) : P.InR := ⟨0, A.rcm0 (r.outs 1).ent, r.w - fee, r.a A, 0⟩
end Req
/-- The trials of Scan on one form: Dec under dk_u on entry j, and the change trial. -/
def Acct.trials (A : P.Acct) (f : P.Form) : List P.InR :=
  (f.sd.ents.zipIdx 1).flatMap (fun z => (List.range P.J).filterMap fun u =>
    (P.Dec (A.dk u) z.1).map fun m => ⟨u, m.2.1, m.1, f.sd.a, z.2⟩) ++
  (f.sd.ents.head?.map fun e => ⟨0, A.rcm0 e, (f.sd.chg ^^^ A.pad f.sd.a) - f.fee, f.sd.a, 0⟩).toList
def Acct.scan (A : P.Acct) (ch : List P.Mined) : List P.InR :=
  ch.flatMap fun x => (A.trials x.f).filter fun z => decide (z.v < 2 ^ 51 ∧ x.f.cms[z.j]? = some (A.op z).cm)
end Par
end FlatLedger
