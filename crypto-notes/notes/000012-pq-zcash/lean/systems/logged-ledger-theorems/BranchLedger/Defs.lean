import Extraction.Ledger
/-! The definitions across branches: eras by any cuts; lag, life, upper depth, p by the branch of the form; leaves of other
kinds, read off their block; room by height.
Words W have 64 bytes, K 32 bytes, Cm w0 bytes; names and numbers are naturals. Action (g, j) has number 2g + j; families are
maps on the naturals. pid (the chain's fixed identifier) and alg are constants of the encoding of calls. -/
namespace BranchLedgers

/-- Signed data. rest holds the expiry and the transparent part; outs are all cm' but the change. -/
structure Signed (K Cm Rest : Type) where
  (br n R : ℕ)
  vbal : ℤ
  rest : Rest
  as : List ℕ
  outs : List Cm
  lams : List K

/-- The tagged calls of h. A word c is none (0) or some cm; id likewise. nd 0, 1, 2: note tree, file, tree of keys (pn).
Dk is D with number 3; bA, bg, bm are the uses of bn; fr is fm on rest. -/
inductive Call (W K Cm Yt Id Rest Ent : Type) where
  | vk (Y : Yt)
  | kd (x uw : W)
  | po (rt hv : W) (tm : ℕ)
  | pp (p : ℕ)
  | ak (bl : K) (kd : W)
  | nk (nk : K)
  | pk (ak x : W)
  | ow (rcm : K) (pk : W)
  | cm (ow : W) (al : K) (j v : ℕ)
  | k1 (nk : K) (c : Cm)
  | k2 (rcm : K) (c : Cm)
  | nf (kx : K) (c : Cm) (f : ℕ)
  | dm (s : K) (f : ℕ)
  | nm (y : W)
  | B (θ : K) (sm acc rem : ℕ) (D : W) (n g : ℕ)
  | D (prev : W) (c : Option Cm) (i : Bool)
  | Dk (prev kd : W)
  | fe0 (ow : W) (w cap lmax : ℕ)
  | fe1 (x : W) (id : Option Id)
  | bA (as : List ℕ)
  | bg (A : W) (g : ℕ)
  | bm (t k : ℕ)
  | tx (br n R : ℕ) (vbal : ℤ) (d : K) (as : List ℕ) (outs : List Cm) (lams : List K)
  | fm (e : Ent)
  | fr (r : Rest)
  | nd (tree : Fin 3) (ht : ℕ) (l r : W)
  | fl (k0 k1 k2 k3 : ℕ)

/-- Parameters: an arbitrary h, cuts, formats, the link, time and room. -/
structure Par (W : Type) where
  (K Cm Yt Pc Id Rest Ent Hn : Type)
  [dCm : DecidableEq Cm] [dId : DecidableEq Id] [dK : DecidableEq K]
  h : Call W K Cm Yt Id Rest Ent → W
  /-- first w0 bytes, first 32 bytes -/
  cut : W → Cm
  c32 : W → K
  /-- 32 bytes as an integer, bit 0 set to 1 + bit 1 -/
  fmt : K → ℕ
  top : ℕ
  fmt_pos : ∀ k, 0 < fmt k
  fmt_lt : ∀ k, fmt k < top
  xor : K → K → K
  k0 : K
  /-- the link and the key map: any functions -/
  Lk : K → Yt → Pc
  Fk : K → Yt
  /-- eras below 2^dE; depth dT + dP (height, place); files cut at dF levels; mints mature after mat blocks -/
  (dE dP dF mat : ℕ)
  (era γ Λ dT room : ℕ → ℕ)
  fitP : ∀ t, room t < 2 ^ dP
  era_mono : Monotone era
  /-- the rule by which a form of a branch may cite anchor l at height t -/
  (cites : ℕ → ℕ → ℕ → Bool) (pb : ℕ → ℕ → Bool)
  lag : ∀ b l t, cites b l t → t < l + Λ b → era t ≤ era (l - γ b) + 1
  fitT : ∀ b l t, cites b l t → t < 2 ^ dT b
  win : ∀ b l t, cites b l t → l ≤ t → t < l + Λ b → era (l - γ b) < era t → pb b l
  /-- the words 0 and wd(cm, b); b has a field of X values -/
  zero : W
  leaf : Cm → ℕ → W
  X : ℕ
  X_ge : 2 ^ dE ≤ X
  leaf_inj : ∀ c c' β β', β < X → β' < X → leaf c β = leaf c' β' → c = c' ∧ β = β'
  leaf_ne : ∀ c β, leaf c β ≠ zero
  /-- the word at a place that holds no note -/
  oth : List (ℕ × Signed K Cm Rest × Cm) → ℕ → W
  oth_ne : ∀ c β x p, β < X → leaf c β ≠ oth x p
  /-- transparent inputs named in the signed data; capacity of the type of (branch, l), if any; the remaining tests at height t
  on signed data, parts, anchor and fee (expiry, branch, R, floor, transparent side) -/
  tins : Rest → List Id
  cap : ℕ → ℕ → Option ℕ
  ok : ℕ → Signed K Cm Rest → List Ent → ℕ → ℕ → Bool
attribute [instance] Par.dCm Par.dId Par.dK

namespace Par
variable {W : Type} (P : Par W)
abbrev Cl := Call W P.K P.Cm P.Yt P.Id P.Rest P.Ent
abbrev Sd := Signed P.K P.Cm P.Rest
/-- The 255 bits. -/
def bits (x : W) : ℕ := P.fmt (P.c32 x)
def name (y : W) : ℕ := P.bits (P.h (.nm y))
def lam (e : P.Ent) : P.K := P.c32 (P.h (.fm e))
def txc (s : P.Sd) : P.Cl := .tx s.br s.n s.R s.vbal (P.c32 (P.h (.fr s.rest))) s.as s.outs s.lams
def tid (s : P.Sd) : P.K := P.c32 (P.h (P.txc s))
def idOf (s : P.Sd) : Option P.Id := (P.tins s.rest).head?
def alc (as : List ℕ) (g : ℕ) : P.Cl := .bg (P.h (.bA as)) g
def al (as : List ℕ) (g : ℕ) : P.K := P.c32 (P.h (P.alc as g))
def kdp (Y : P.Yt) (uw : W) : W := P.h (.kd (P.h (.vk Y)) uw)
def pk (kd : W) (bl nk : P.K) : W := P.h (.pk (P.h (.ak bl kd)) (P.h (.nk nk)))
def com (ow : W) (a : P.K) (j v : ℕ) : P.Cm := P.cut (P.h (.cm ow a j v))
/-- The number of groups, and the group before g. -/
def groups (n : ℕ) : ℕ := (n + 1) / 2
def prev (n g : ℕ) : ℕ := if g = 0 then groups n - 1 else g - 1

structure Opening where
  kd : W
  (bl nk rcm a : P.K)
  (v j : ℕ)
/-- What B_g opens to. -/
structure Plan where
  θ : P.K
  (sm acc rem n g : ℕ)
  ow : W
  (w cap lmax : ℕ)
  id : Option P.Id
  (c0 c1 : Option P.Cm)
  kd : W
/-- A form; nf1 is 0 (absent) when p = 0. -/
structure Form where
  sd : P.Sd
  (l fee : ℕ)
  cm0 : P.Cm
  (nf0 nf1 : ℕ → ℕ)
  parts : List P.Ent
/-- A statement: the form with its parts left out, the root, the tops of each closed file. -/
structure Stmt where
  f : P.Form
  rt : W
  R : List (List W)
/-- The ports of a group that a head shows. -/
structure Ports (W : Type) where
  (y0 y1 : ℕ → W)
  (B B' : W)
structure Read (W : Type) where
  (k0 k1 k2 k3 : ℕ)
  path : List (Bool × W)
structure InW where
  real : Bool
  (bl nk rcm a : P.K)
  (v j β : ℕ)
  s : P.K
  path : List (Bool × W)
  read : ℕ → Read W
structure Seat where
  (rt hv : W)
  tm : ℕ
  on : Bool
  Y : P.Yt
  uw : W
  path : List (Bool × W)
  k : P.K
/-- The witness of a group. -/
structure Wit where
  kd : W
  (θ θ' : P.K)
  (sm acc rem sm' acc' rem' : ℕ)
  Ds : W
  (w cap lmax : ℕ)
  ow : ℕ → W
  v' : ℕ → ℕ
  ins : ℕ → P.InW
  seat : P.Seat
/-- A form with the height of its block; mint i listed in block t. -/
structure Mined where
  t : ℕ
  f : P.Form
structure Mint where
  (t i : ℕ)
  ow : W
  r : P.Hn
  v : ℕ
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
end Opening
namespace Plan
variable (q : P.Plan)
def D0 : W := P.h (.fe1 (P.h (.fe0 q.ow q.w q.cap q.lmax)) q.id)
def D2 : W := P.h (.D (P.h (.D q.D0 q.c0 false)) q.c1 true)
def B : W := P.h (.B q.θ q.sm q.acc q.rem (P.h (.Dk q.D2 q.kd)) q.n q.g)
end Plan
def Mint.alc (m : P.Mint) : P.Cl := .bm m.t (m.i / 256)
def Mint.call (m : P.Mint) : P.Cl := .cm m.ow (P.c32 (P.h m.alc)) (m.i % 256) m.v
def Mint.cm (m : P.Mint) : P.Cm := P.cut (P.h m.call)

/-! Time -/
variable (P)
def ix (b l : ℕ) : ℕ := P.era (l - P.γ b)

/-! Trees and files -/
def tn (tr : Fin 3) (lf : ℕ → W) : ℕ → ℕ → W
  | 0, p => lf p
  | d+1, p => P.h (.nd tr (d+1) (tn tr lf d (2*p)) (tn tr lf d (2*p+1)))
def up (tr : Fin 3) (ht : ℕ) (x : W) (z : Bool × W) : P.Cl := if z.1 then .nd tr (ht+1) z.2 x else .nd tr (ht+1) x z.2
/-- Climb from x at height ht; directions are free. -/
def climb (tr : Fin 3) : ℕ → W → List (Bool × W) → W
  | _, x, [] => x
  | ht, x, z :: zs => climb tr (ht+1) (P.h (P.up tr ht x z)) zs
/-- The place that the directions name. -/
def pos : List (Bool × W) → ℕ
  | [] => 0
  | z :: zs => z.1.toNat + 2 * pos zs
def key (l : List ℕ) (j : ℕ) : ℕ := (0 :: l.mergeSort (fun a b => decide (a ≤ b))).getD j P.top
def fcall (l : List ℕ) (j : ℕ) : P.Cl := .fl (P.key l (3*j)) (P.key l (3*j+1)) (P.key l (3*j+2)) (P.key l (3*j+3))
/-- All nodes at the cut that stand over a leaf with a gap, and then the root over pads only. -/
def ntop (l : List ℕ) : ℕ := l.length / 3 / 2 ^ P.dF + 2
def fileRoot (l : List ℕ) : List W := (List.range (P.ntop l)).map (P.tn 1 (fun j => P.h (P.fcall l j)) P.dF)

variable {P}
def Form.cms (f : P.Form) : List P.Cm := f.cm0 :: f.sd.outs
/-- Output and names of action i, with what V fills in at the off action. -/
def Form.cm (f : P.Form) (i : ℕ) : P.Cm := f.cms.getD i (P.com P.zero (P.al f.sd.as (i / 2)) 1 0)
def Form.N0 (f : P.Form) (i : ℕ) : ℕ := if i < f.sd.n then f.nf0 i else P.name (P.h (.dm P.k0 (P.ix f.sd.br f.l)))
def Form.N1 (f : P.Form) (i : ℕ) : ℕ := if i < f.sd.n then f.nf1 i else P.name (P.h (.dm P.k0 (P.ix f.sd.br f.l + 1)))
def Mined.slot (x : P.Mined) (i : ℕ) : Slot := ⟨x.t, P.ix x.f.sd.br x.f.l, P.pb x.f.sd.br x.f.l, x.f.nf0 i, x.f.nf1 i⟩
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
/-- The leaves of block t: mints due, then outputs. -/
def born (ch : List P.Mined) (ms : List P.Mint) (t : ℕ) : List P.Cm :=
  (ms.filter (·.t + P.mat = t)).map (·.cm) ++ (ch.filter (·.t = t)).flatMap (·.f.cms)
def leafAt (ch : List P.Mined) (ms : List P.Mint) (p : ℕ) : W :=
  ((born ch ms (p / 2 ^ P.dP))[p % 2 ^ P.dP]?).elim (P.oth ((ch.filter (·.t = p / 2 ^ P.dP)).map fun x => (x.t, x.f.sd, x.f.cm0)) p)
    (P.leaf · (P.era (p / 2 ^ P.dP)))
def nleaf (ch : List P.Mined) (ms : List P.Mint) (l p : ℕ) : W := if p < l * 2 ^ P.dP then leafAt ch ms p else P.zero
def root (ch : List P.Mined) (ms : List P.Mint) (b l : ℕ) : W := P.tn 0 (nleaf ch ms l) (P.dT b + P.dP) 0
/-- c is a leaf of era β under anchor l. -/
def Leaf (ch : List P.Mined) (ms : List P.Mint) (l : ℕ) (c : P.Cm) (β : ℕ) : Prop := ∃ t < l, P.era t = β ∧ c ∈ born ch ms t
/-- The statement that the validator derives. -/
def stmt (ch : List P.Mined) (ms : List P.Mint) (f : P.Form) : P.Stmt :=
  ⟨{f with parts := []}, root ch ms f.sd.br f.l, (List.range (P.ix f.sd.br f.l)).map fun g => P.fileRoot (F (pre ch f.l) g)⟩
def pool (ch : List P.Mined) (ms : List P.Mint) : ℤ :=
  ((ms.map (·.v)).sum : ℕ) - (ch.map fun x => x.f.sd.vbal + (x.f.fee : ℤ)).sum
def load (ch : List P.Mined) (t : ℕ) : ℕ := ((ch.filter (·.t = t)).map (·.f.sd.n)).sum

/-- The tests that read one form and its height. -/
structure Mined.Ok (x : P.Mined) : Prop where
  since : x.f.l ≤ x.t
  till : x.t < x.f.l + P.Λ x.f.sd.br ∧ P.cites x.f.sd.br x.f.l x.t
  fee0 : 0 < x.f.fee
  fee1 : x.f.fee < 2 ^ 51
  vbal : x.f.sd.vbal.natAbs < 2 ^ 51
  two : 2 ≤ x.f.sd.n
  few : x.f.sd.n < 2 ^ 12
  shape : x.f.sd.outs.length + 1 = x.f.sd.n
  ring : x.f.sd.as.length = groups x.f.sd.n
  one : P.pb x.f.sd.br x.f.l = false → ∀ i < x.f.sd.n, x.f.nf1 i = 0
  eras : P.era x.t + 1 < 2 ^ P.dE
  ty : ∃ K, P.cap x.f.sd.br x.f.l = some K ∧ P.ix x.f.sd.br x.f.l ≤ K
  ok : P.ok x.t x.f.sd x.f.parts x.f.l x.f.fee = true
  lam : x.f.sd.lams = x.f.parts.map P.lam
/-- The native rules of the unpruned validator on a chain of len blocks. -/
structure Valid (len : ℕ) (ch : List P.Mined) (ms : List P.Mint) : Prop where
  sorted : ch.Pairwise (·.t ≤ ·.t)
  below : ∀ x ∈ ch, x.t < len
  each : ∀ x ∈ ch, x.Ok
  names : (slots ch).Pairwise P.Passes
  mints : ∀ m ∈ ms, m.t < len ∧ m.i < 2 ^ 10 ∧ m.v < 2 ^ 51 ∧ m.t < 2 ^ 32
  places : (ms.map fun m => (m.t, m.i)).Nodup
  room : ∀ t < len, load ch t + (ms.filter (·.t + P.mat = t)).length ≤ P.room t
/-- What the proof uses of the transparent side. -/
structure Tr (ch : List P.Mined) : Prop where
  once : (ch.flatMap fun x => P.tins x.f.sd.rest).Nodup
  funded : ∀ x ∈ ch, x.f.sd.vbal < 0 → P.tins x.f.sd.rest ≠ []

/-! The relation -/
def Read.Gap (r : Read W) (x : ℕ) : Prop := (r.k0 < x ∧ x < r.k1) ∨ (r.k1 < x ∧ x < r.k2) ∨ (r.k2 < x ∧ x < r.k3)
variable (P) in
def rcall (r : Read W) : P.Cl := .fl r.k0 r.k1 r.k2 r.k3
namespace Wit
variable (w : P.Wit)
def op (j : ℕ) : P.Opening :=
  ⟨w.kd, (w.ins j).bl, (w.ins j).nk, (w.ins j).rcm, (w.ins j).a, (w.ins j).v, (w.ins j).j⟩
def c (j : ℕ) : Option P.Cm := if (w.ins j).real then some (w.op j).cm else none
def ycall (j f : ℕ) : P.Cl := if (w.ins j).real then .nf (w.op j).kx (w.op j).cm f else .dm (w.ins j).s f
def plan (s : P.Sd) (g : ℕ) : P.Plan :=
  ⟨w.θ, w.sm, w.acc, w.rem, s.n, g, if g = 0 then w.ow 0 else P.zero, w.w, w.cap, w.lmax, P.idOf s, w.c 0, w.c 1, w.kd⟩
def Bc (s : P.Sd) (g : ℕ) : P.Cl := .B w.θ' w.sm' w.acc' w.rem' (P.h (.Dk w.Ds w.kd)) s.n (prev s.n g)
end Wit
/-- The step on (acc, rem), for a seat that is on at a place, or off. -/
def Step (acc0 rem0 acc rem : ℕ) : Option ℕ → Prop
  | some p => acc0.testBit p = false ∧ acc = acc0 ||| 2 ^ p ∧ rem = rem0 / 2
  | none => acc = acc0 ∧ rem = rem0
/-- The relation of group g; pc is the inner port. -/
structure Rel (x : P.Stmt) (g : ℕ) (q : Ports W) (pc : P.Pc) (w : P.Wit) : Prop where
  path : ∀ j < 2, (w.ins j).real = true → (w.ins j).β < P.X ∧ (w.ins j).path.length = P.dT x.f.sd.br + P.dP ∧
    P.climb 0 0 (P.leaf (w.op j).cm (w.ins j).β) (w.ins j).path = x.rt
  y0 : ∀ j < 2, q.y0 j = P.h (w.ycall j (P.ix x.f.sd.br x.f.l))
  y1 : P.pb x.f.sd.br x.f.l = true → ∀ j < 2, q.y1 j = P.h (w.ycall j (P.ix x.f.sd.br x.f.l + 1))
  dummy : ∀ j < 2, (w.ins j).real = false → (w.ins j).v = 0
  read : ∀ j < 2, (w.ins j).real = true → ∀ f, (w.ins j).β ≤ f → f < P.ix x.f.sd.br x.f.l →
    ((w.ins j).read f).Gap ((w.op j).nf f) ∧ ((w.ins j).read f).path.length = P.dF ∧
    ∃ T, x.R[f]? = some T ∧ P.climb 1 0 (P.h (P.rcall ((w.ins j).read f))) ((w.ins j).read f).path ∈ T
  outs : ∀ j < 2, x.f.cm (2 * g + j) = P.com (w.ow j) (P.al x.f.sd.as g) j (w.v' j)
  chg : w.v' 0 + (if g = 0 then x.f.fee else 0) = w.w
  fee : (if g = 0 then x.f.fee else 0) ≤ w.cap
  cap : w.cap ≤ w.w
  wlt : w.w < 2 ^ 51
  vlt : ∀ j < 2, (w.ins j).v < 2 ^ 51 ∧ w.v' j < 2 ^ 51
  last : x.f.l ≤ w.lmax
  lmx : w.lmax < 2 ^ 56
  bal : (w.sm : ℤ) = (w.sm' + (w.ins 0).v + (w.ins 1).v - w.v' 1 - w.w - if g = 0 then x.f.sd.vbal else 0) % 2 ^ 64
  B : q.B = (w.plan x.f.sd g).B
  B' : q.B' = P.h (w.Bc x.f.sd g)
  po : w.kd = P.h (.po w.seat.rt w.seat.hv w.seat.tm)
  tm : w.seat.tm < 2 ^ 16 ∧ w.seat.tm % 2 = 1
  pc : pc = P.Lk w.seat.k w.seat.Y
  shown : x.f.sd.R ≤ g → w.seat.on = false
  close : g = 0 → w.rem' = 0
  seat : w.seat.on = true → w.seat.path.length = 4 ∧ P.climb 2 0 (P.kdp w.seat.Y w.seat.uw) w.seat.path = w.seat.rt
  step : Step (if g = 0 then 0 else w.acc') (if g = 0 then w.seat.tm else w.rem') w.acc w.rem
    (if w.seat.on then some (pos w.seat.path) else none)
/-- The relation of an approval: it has a witness. -/
def Appr (pc : P.Pc) : Prop := ∃ z k, pc = P.Lk k (P.Fk z)
/-- The fields of an opening: 51 and 8 bits. -/
def Opening.Rng (o : P.Opening) : Prop := o.v < 2 ^ 51 ∧ o.j < 2 ^ 8
def Read.Small (ρ : Read W) : Prop := ρ.k0 < 2 ^ 256 ∧ ρ.k1 < 2 ^ 256 ∧ ρ.k2 < 2 ^ 256 ∧ ρ.k3 < 2 ^ 256
/-- The widths of fields that Rel leaves free. -/
structure Wit.Rng (w : P.Wit) (f : P.Form) : Prop where
  ins : ∀ j < 2, ((w.ins j).j < 2 ^ 8 ∧ (w.ins j).β < P.X) ∧ (w.ins j).path.length ≤ P.dT f.sd.br + P.dP ∧
    ∀ g < P.ix f.sd.br f.l, ((w.ins j).read g).Small ∧ ((w.ins j).read g).path.length ≤ P.dF
  nums : w.acc < 2 ^ 16 ∧ w.rem < 2 ^ 16 ∧ w.sm' < 2 ^ 64 ∧ w.acc' < 2 ^ 16 ∧ w.rem' < 2 ^ 16 ∧ w.seat.path.length ≤ 4
structure Tie (f : P.Form) (g : ℕ) (q : Ports W) : Prop where
  n0 : ∀ j < 2, f.N0 (2 * g + j) = P.name (q.y0 j)
  n1 : P.pb f.sd.br f.l = true → ∀ j < 2, f.N1 (2 * g + j) = P.name (q.y1 j)
  a : f.sd.as[g]? = some (P.name q.B)
  a' : f.sd.as[prev f.sd.n g]? = some (P.name q.B')
  z1 : P.pb f.sd.br f.l = false → ∀ j < 2, q.y1 j = P.zero

/-! Files and requests -/
variable (P)
/-- raw p is a leaf that nobody opens. -/
structure File where
  (t N : ℕ)
  Y : ℕ → P.Yt
  uw : ℕ → W
  hv : W
  raw : ℕ → Option W
/-- What Approve rebuilds and logs. The words ow and the parts come from any wallet text; v i is read for i > 0. -/
structure Req where
  (br n R : ℕ)
  vbal : ℤ
  rest : P.Rest
  parts : List P.Ent
  kd : W
  file : P.File
  θ : ℕ → P.K
  (sm acc rem : ℕ → ℕ)
  (w cap lmax : ℕ)
  ins : ℕ → Option P.Opening
  ow : ℕ → W
  v : ℕ → ℕ
  seat : ℕ → Option ℕ
variable {P}
def File.lc (φ : P.File) (p : ℕ) : P.Cl := if p < φ.N then .kd (P.h (.vk (φ.Y p))) (φ.uw p) else .pp p
def File.lf (φ : P.File) (p : ℕ) : W := ((φ.raw p).filter fun _ => p < φ.N).getD (P.h (φ.lc p))
def File.rt (φ : P.File) : W := P.tn 2 φ.lf 4 0
def File.kd (φ : P.File) : W := P.h (.po φ.rt φ.hv (2 ^ φ.t - 1))
namespace Req
variable (r : P.Req)
def c (i : ℕ) : Option P.Cm := (r.ins i).map (·.cm)
def wg (g : ℕ) : ℕ := if g = 0 then r.w else r.v (2 * g)
def plan (g : ℕ) : P.Plan := ⟨r.θ g, r.sm g, r.acc g, r.rem g, r.n, g, if g = 0 then r.ow 0 else P.zero, r.wg g,
  if g = 0 then r.cap else 0, r.lmax, (P.tins r.rest).head?, r.c (2 * g), r.c (2 * g + 1), r.kd⟩
def as : List ℕ := (List.range (groups r.n)).map fun g => P.name (r.plan g).B
/-- Output i at a given fee. -/
def out (fee i : ℕ) : P.Cm := P.com (r.ow i) (P.al r.as (i / 2)) (i % 2) (if i = 0 then r.w - fee else r.v i)
def sd : P.Sd := ⟨r.br, r.n, r.R, r.vbal, r.rest, r.as, (List.range' 1 (r.n - 1)).map (r.out 0), r.parts.map P.lam⟩
def vin (i : ℕ) : ℕ := (r.ins i).elim 0 (·.v)
/-- The tests of Approve that the proofs read. -/
structure Ok : Prop where
  two : 2 ≤ r.n
  few : r.n < 2 ^ 12
  cap : r.cap ≤ r.w
  wlt : r.w < 2 ^ 51
  lmx : r.lmax < 2 ^ 56
  vbal : r.vbal.natAbs < 2 ^ 51
  ins : ∀ i o, r.ins i = some o → i < r.n ∧ o.kd = r.kd ∧ o.Rng
  vout : ∀ i, r.v i < 2 ^ 51
  off : r.v r.n = 0 ∧ r.ow r.n = P.zero
  bal : ∀ g < groups r.n, (r.sm g : ℤ) = (r.sm (prev r.n g) + r.vin (2 * g) + r.vin (2 * g + 1) - r.v (2 * g + 1) - r.wg g -
    if g = 0 then r.vbal else 0) % 2 ^ 64
  nums : ∀ g < groups r.n, r.acc g < 2 ^ 16 ∧ r.rem g < 2 ^ 16
/-- kd is the file's, and t seats are on. Only Frz reads this. -/
structure Seated : Prop where
  kd : r.kd = r.file.kd
  file : 1 ≤ r.file.t ∧ r.file.t ≤ 16 ∧ r.file.N ≤ 16
  seat : ∀ g p, r.seat g = some p → g < r.R ∧ p < r.file.N ∧ r.file.raw p = none
  step : ∀ g < groups r.n, Step (if g = 0 then 0 else r.acc (g - 1)) (if g = 0 then 2 ^ r.file.t - 1 else r.rem (g - 1))
    (r.acc g) (r.rem g) (r.seat g)
  close : r.rem (groups r.n - 1) = 0
end Req
end Par
end BranchLedgers
