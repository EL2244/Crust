-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.LengthStatements
import RedrawFloors.LateRedrawForger
import Mathlib.Algebra.BigOperators.Field
/-! The experiment in finite form (proof-internal definitions). -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors

instance (priority := 2000) decFinset {α : Type} : DecidableEq (Finset α) :=
  fun a b => Classical.propDecidable (a = b)
instance (priority := 2000) decProd {α β : Type} : DecidableEq (α × β) :=
  fun a b => Classical.propDecidable (a = b)
instance (priority := 2000) decSum {α β : Type} : DecidableEq (α ⊕ β) :=
  fun a b => Classical.propDecidable (a = b)
instance (priority := 2000) decFin {n : ℕ} : DecidableEq (Fin n) :=
  fun a b => Classical.propDecidable (a = b)
instance (priority := 2000) decOption {α : Type} : DecidableEq (Option α) :=
  fun a b => Classical.propDecidable (a = b)
instance (priority := 2000) decFun {α β : Type} : DecidableEq (α → β) :=
  fun a b => Classical.propDecidable (a = b)

instance (priority := 2000) decList {α : Type} : DecidableEq (List α) :=
  fun a b => Classical.propDecidable (a = b)

section cond
variable {Ω β : Type} [Fintype Ω]
def cls (F : Ω → β) (ω : Ω) : Set Ω := {ω' | F ω' = F ω}
/-- E[h1; F = b] / E[h2; F = b]. -/
def Law.rat (L : Law Ω) (F : Ω → β) (b : β) (h1 h2 : Ω → ℝ) : ℝ :=
  (L.E fun ω => h1 ω * ind (F ω = b)) / L.E fun ω => h2 ω * ind (F ω = b)
def Law.post (L : Law Ω) (F : Ω → β) (b : β) (h : Ω → ℝ) : ℝ := L.rat F b h fun _ => 1
end cond

abbrev Fam (X : Type) := Finset (Finset X)

structure Par where
  (Q0 qS v q k t S np mp N k0 u : ℕ)
  (eL e2 e3 dl bb L θ el ha : ℝ)
  /-- the verifier is adaptive: runs are good by replays, and the advice starts with a short history -/
  ad : Prop

namespace Par
variable (pa : Par)
/-- slots in a pool -/
def m : ℕ := pa.np * pa.mp
abbrev PJ := Fin pa.np × Fin pa.mp
abbrev Idx := Fin pa.t ⊕ Fin pa.S × (pa.PJ ⊕ Fin pa.N)
/-- runs after H0 -/
def nw : ℕ := pa.S * (pa.m + pa.N)
def d : ℕ := pa.Q0 + pa.q * (pa.t + pa.nw)
def c3 : ℝ := ((pa.k + 1) * (pa.v + 1)) ^ 2
def c2 : ℝ := (16 * pa.k) ^ pa.k
def sz1 : ℝ := pa.k + pa.S * 2 ^ pa.k * pa.v / pa.eL
def sz0 : ℝ := pa.t * pa.v
  + pa.S * ((pa.m + pa.N) * (pa.v + 1) ^ pa.k * pa.sz1 + pa.v * pa.m / pa.eL)
def epsU {X : Type} (U : Finset X) : ℝ := if U = ∅ then pa.eL / pa.m else pa.eL
def LU {X : Type} (U : Finset X) : ℝ := if U = ∅ then pa.m * pa.L else pa.L
/-- H0 slots and slots of stages below s -/
def early (s : ℕ) : pa.Idx → Prop
  | .inl _ => True
  | .inr a => (a.1 : ℕ) < s
end Par

def labLaw (k v : ℕ) : Law (Option (Fin k)) where
  p o := match o with
    | none => 1 - k / ((k + 1) * (v + 1))
    | some _ => 1 / ((k + 1) * (v + 1))
  nonneg o := by
    cases o
    · have : (k : ℝ) / ((k + 1) * (v + 1)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) v]
      simpa using this
    · positivity
  sum_one := by simp [Fintype.sum_option]; field_simp; ring

/-- a run, a type (0 unused, 1 full, 2 decoy), labels for the scatter -/
abbrev Cell (X M R : Type) (k : ℕ) := (M × R) × Fin 3 × (X → Option (Fin k))
abbrev Om (X Y M R0 R : Type) (pa : Par) := R0 × (X → Y) × (pa.Idx → Cell X M R pa.k)

structure IsPart {X : Type} (W : Finset X) (τ : Fam X) : Prop where
  union : τ.biUnion id = W
  ne : ∅ ∉ τ
  disj : ∀ U ∈ τ, ∀ U' ∈ τ, U ≠ U' → Disjoint U U'

/-- disjoint non-empty clusters of total size at most k -/
def IsFam {X : Type} (k : ℕ) (τ : Fam X) : Prop := IsPart (τ.biUnion id) τ ∧ (τ.biUnion id).card ≤ k

def scat {X : Type} {k : ℕ} (W : Finset X) (lab : X → Option (Fin k)) : Fam X :=
  if (W.filter fun x => lab x ≠ none).card ≤ k then
    (univ.image fun i : Fin k => W.filter fun x => lab x = some i).erase ∅
  else ∅

def small {α : Type} (k : ℕ) (V : Finset α) : Finset (Finset α) := V.powerset.filter fun U => U.card ≤ k

def mergeRule {X : Type} (τ : Fam X) (P : Finset X → Finset X → Prop) : Fam X :=
  if h : ∃ pr : Finset X × Finset X, pr.1 ∈ τ ∧ pr.2 ∈ τ ∧ pr.1 ≠ pr.2 ∧ P pr.1 pr.2 then
    insert (h.choose.1 ∪ h.choose.2) ((τ.erase h.choose.1).erase h.choose.2)
  else τ

/-- add a token from Z: a triple if some pair has P, else a single -/
def tokRule {X : Type} (k : ℕ) (τ : Fam X) (Z : Finset X) (P : X → Finset X → Finset X → Prop) : Fam X :=
  if hz : Z.Nonempty ∧ (τ.biUnion id).card < k then
    if h : ∃ pr : Finset X × Finset X, pr.1 ∈ τ ∧ pr.2 ∈ τ ∧ pr.1 ≠ pr.2 ∧ P hz.1.choose pr.1 pr.2 then
      insert (insert hz.1.choose (h.choose.1 ∪ h.choose.2)) ((τ.erase h.choose.1).erase h.choose.2)
    else insert {hz.1.choose} τ
  else τ

/-- place of the first occurrence -/
def rk {α : Type} : List α → α → ℕ
  | [], _ => 0
  | a :: l, x => if a = x then 0 else rk l x + 1

/-- lists over E of length at most n -/
def lsts {α : Type} (E : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => insert [] ((E ×ˢ lsts E n).image fun p => p.1 :: p.2)

/-- W and its initial segments in the order of o -/
def chainOf {X : Type} (o : List (Option X)) (W : Finset X) : Fam X :=
  insert W (W.image fun y => W.filter fun z => rk o (some z) < rk o (some y))
/-- the first cells of Z in the order that the chain κ gives -/
def firstOf {X : Type} (κ : Fam X) (Z : Finset X) : Finset X :=
  Z.filter fun y => ∀ z ∈ Z, ∀ P ∈ κ, z ∈ P → y ∈ P

section marks
variable {X Y PK : Type}
def ov (A : Finset X) (f g : X → Y) : X → Y := fun x => if x ∈ A then f x else g x
/-- Steps and marks are lists of cells and blanks; steps are oldest first, marks newest first. -/
def cellsOf [Fintype X] (l : List (Option X)) : Finset X := univ.filter fun x => some x ∈ l
/-- step n reads x, which is outside D and has not been read before -/
def NewAt (D : Finset X) (cs : List (Option X)) (n : ℕ) (x : X) : Prop :=
  cs[n]? = some (some x) ∧ x ∉ D ∧ some x ∉ cs.take n
def Match (D : Finset X) (cs : List (Option X)) : List (Option X) → Prop
  | [] => True
  | o :: l => Match D cs l ∧ ∀ x, o = some x → NewAt D cs l.length x
/-- mark the new steps below n whose cell is in A -/
def marks (D A : Finset X) (cs : List (Option X)) : ℕ → List (Option X)
  | 0 => []
  | n + 1 => (if h : ∃ x ∈ A, NewAt D cs n x then some h.choose else none) :: marks D A cs n
abbrev Reads (X Y : Type) := List (Option (X × Y))
def steps (ts : List (Reads X Y)) : List (Option X) := ts.flatten.map (Option.map Prod.fst)
/-- pk, the reads of Gen, the reads of each run (newest run first) -/
abbrev Hist (X Y PK : Type) := PK × Reads X Y × List (Reads X Y)
def Hist.drop (u : ℕ) (h : Hist X Y PK) : Hist X Y PK := (h.1, h.2.1, h.2.2.drop u)
def Hist.cells [Fintype X] (h : Hist X Y PK) : Finset X := cellsOf (steps (h.2.1 :: h.2.2))
end marks

/-- Sum over ordered partitions of τ of the product of w over the parts. -/
def DD {β : Type} (w : Finset β → ℝ) (τ : Finset β) : ℝ :=
  if τ = ∅ then 1 else ∑ τ2 ∈ τ.ssubsets.attach, w (τ \ τ2.1) * DD w τ2.1
termination_by τ.card
decreasing_by exact card_lt_card (mem_ssubsets.1 τ2.2)

lemma DD_empty {β : Type} (w : Finset β → ℝ) : DD w ∅ = 1 := by rw [DD]; simp
lemma DD_ne {β : Type} (w : Finset β → ℝ) {τ : Finset β} (h : τ ≠ ∅) :
    DD w τ = ∑ τ2 ∈ τ.ssubsets, w (τ \ τ2) * DD w τ2 := by
  rw [DD, if_neg h, sum_attach τ.ssubsets fun τ2 => w (τ \ τ2) * DD w τ2]

structure State (X Ω : Type) where
  Pub : Ω → Set Ω
  Lam : Ω → Finset X → Finset X
  pi : Ω → Finset X → Fam X

variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]

namespace Om
variable {pa : Par} (ω : Om X Y M R0 R pa)
def f : X → Y := ω.2.1
def cell (a : pa.Idx) : Cell X M R pa.k := ω.2.2 a
def pool (s : Fin pa.S) (j : pa.PJ) : Cell X M R pa.k := ω.2.2 (.inr (s, .inl j))
def tail (s : Fin pa.S) (i : Fin pa.N) : Cell X M R pa.k := ω.2.2 (.inr (s, .inr i))
def tab (A : Finset X) : X → Option Y := fun x => if x ∈ A then some (ω.f x) else none
/-- number of unused slots in pool s -/
def un (s : Fin pa.S) : ℕ := (univ.filter fun j => (ω.pool s j).2.1 = 0).card
/-- slot a is a test: a full slot of part c of pool s -/
def IsTest (s : Fin pa.S) (c : Fin pa.np) (a : pa.Idx) : Prop :=
  ∃ i, a = .inr (s, .inl (c, i)) ∧ (ω.cell a).2.1 = 1
end Om

namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S) {pa : Par}

def labs (X : Type) [Fintype X] (k v : ℕ) : Law (X → Option (Fin k)) := Law.pi fun _ => labLaw k v
def cellLaw (k v : ℕ) : Law (Cell X M R k) := sc.rho.prod ((Law.unif (Fin 3)).prod (labs X k v))
def PO (pa : Par) : Law (Om X Y M R0 R pa) :=
  sc.coin0.prod ((Law.pi sc.μ).prod (Law.pi fun _ => sc.cellLaw pa.k pa.v))
/-- expectation over ω and a fresh run -/
def Ef (pa : Par) (g : Om X Y M R0 R pa → M × R → ℝ) : ℝ := (sc.PO pa).E fun ω => sc.rho.E (g ω)

/-- the cells that Ver(pk, ., .) can read -/
def RR (pk : PK) : Finset X := univ.filter fun x => ∃ m s g, x ∈ (sc.Ver pk m s).calls g
/-- those cells with their possible values -/
def RV (pk : PK) : Finset (X × Y) := univ.filter fun a => a.1 ∈ sc.RR pk ∧ (sc.μ a.1).p a.2 ≠ 0
def mask (pk : PK) (g : X → Y) (l : List X) : Reads X Y :=
  l.map fun x => if x ∈ sc.RR pk then some (x, g x) else none
def runReads (sk : SK) (pk : PK) (g : X → Y) (ρ : M × R) : Reads X Y := sc.mask pk g ((sc.tryT sk pk ρ).calls g)
/-- the short history -/
def short (r : R0) (f : X → Y) (l : List (M × R)) : Hist X Y PK :=
  (sc.pk r f, sc.mask (sc.pk r f) f ((sc.Gen r).calls f), l.map (sc.runReads (sc.sk r f) (sc.pk r f) f))
def HL (t : ℕ) : Law (R0 × (X → Y) × (Fin t → M × R)) :=
  sc.coin0.prod ((Law.pi sc.μ).prod (Law.pi fun _ => sc.rho))
def shortZ {t : ℕ} (z : R0 × (X → Y) × (Fin t → M × R)) : Hist X Y PK := sc.short z.1 z.2.1 (List.ofFn z.2.2)
/-- k runs on the short history h of t runs, with the marked cells answered from f, match the marks -/
def replay (t k : ℕ) (h : Hist X Y PK) (f : X → Y) (ms : List (Option X)) : ℝ :=
  (sc.HL t).post sc.shortZ h fun z => sc.rho.iid k [] fun l =>
    ind (Match h.cells (steps (l.map (sc.runReads (sc.sk z.1 z.2.1) h.1 (ov (cellsOf ms.tail) f z.2.1)))) ms)
def rwt (t k L : ℕ) (h : Hist X Y PK) (f : X → Y) (ms : List (Option X)) : ℝ :=
  (1 / L) ^ ms.countP Option.isSome * sc.replay t k h f ms
/-- some k of the newest u runs read cells of A in a way that a replay is unlikely to repeat -/
def Odd (t u k L : ℕ) (e : ℝ) (h : Hist X Y PK) (f : X → Y) (A : Finset X) : Prop :=
  ∃ ts, ts.Sublist (h.2.2.take u) ∧ ts.length = k ∧ ∃ n ≤ L,
    sc.rwt t k L (h.drop u) f (marks (h.drop u).cells A (steps ts) n) < e

structure Hyp (pa : Par) : Prop where
  bd : sc.Bounds pa.Q0 pa.qS pa.v
  hq : pa.qS + pa.v ≤ pa.q
  hv : 1 ≤ pa.v
  hk : 1 ≤ pa.k
  hm : 16 * pa.k ≤ pa.m
  hS : 1 ≤ pa.S
  hN : 1 ≤ pa.N
  eL : 0 < pa.eL
  e2 : 0 < pa.e2
  e3 : 0 < pa.e3
  dl : 0 < pa.dl
  dl1 : pa.dl ≤ 1
  bb : 1 ≤ pa.bb
  L : 0 < pa.L
  θ : 0 < pa.θ
  el : 0 < pa.el
  hk0 : pa.k = 2 * pa.k0
  ha : 0 ≤ pa.ha
  had : pa.ad → pa.k ≤ pa.u ∧ pa.u ≤ pa.t ∧ ∀ pk, (((sc.RV pk).card : ℝ) + 2) ^ (pa.Q0 + (pa.q + 1) * (pa.t - pa.u)) ≤ Real.exp pa.ha

def pkO (ω : (Om X Y M R0 R pa)) : PK := sc.pk ω.1 ω.f
def Vr (ω : (Om X Y M R0 R pa)) (ρ : M × R) : Finset X := sc.V ω.1 ω.f ρ ω.f
def Qr (ω : (Om X Y M R0 R pa)) (ρ : M × R) : Finset X :=
  ((sc.Sign (sc.sk ω.1 ω.f) ρ.1 ρ.2).calls ω.f).toFinset ∪ sc.Vr ω ρ
/-- cells read by Gen and by the runs in the slots with property A -/
def dom (ω : (Om X Y M R0 R pa)) (A : pa.Idx → Prop) : Finset X :=
  ((sc.Gen ω.1).calls ω.f).toFinset ∪ (univ.filter A).biUnion fun a => sc.Qr ω (ω.cell a).1
def Seen0 (ω : (Om X Y M R0 R pa)) : Finset X := univ.biUnion fun i : Fin pa.t => sc.Vr ω (ω.cell (.inl i)).1
def U0 (ω : (Om X Y M R0 R pa)) : Finset X := sc.dom ω (pa.early 0) \ sc.Seen0 ω
def W (ω : (Om X Y M R0 R pa)) (ρ : M × R) : Finset X := sc.Vr ω ρ ∩ sc.U0 ω
def TT (ω : (Om X Y M R0 R pa)) (ρ : M × R) : M × S × (X → Option Y) :=
  (ρ.1, (sc.Sign (sc.sk ω.1 ω.f) ρ.1 ρ.2).run ω.f, ω.tab (sc.Vr ω ρ))
def TTw (r : R0) (f : X → Y) (ρ : M × R) : M × S × (X → Option Y) :=
  (ρ.1, (sc.Sign (sc.sk r f) ρ.1 ρ.2).run f, fun x => if x ∈ sc.V r f ρ f then some (f x) else none)
/-- Pr[xs inside Seen_(t+u) | pk and t transcripts = b] ≤ e -/
def Light (t u : ℕ) (e : ℝ) (b : PK × List (M × S × (X → Option Y))) (xs : Finset X) : Prop :=
  (sc.EW fun r f => sc.rho.iid t [] fun l => ind ((sc.pk r f, l.map (sc.TTw r f)) = b) *
      sc.rho.iid u l fun l' => ind (xs ⊆ sc.Seen r f l'))
    ≤ e * sc.EW fun r f => sc.rho.iid t [] fun l => ind ((sc.pk r f, l.map (sc.TTw r f)) = b)
def pub0 (ω : (Om X Y M R0 R pa)) : PK × List (M × S × (X → Option Y)) :=
  (sc.pkO ω, List.ofFn fun i : Fin pa.t => sc.TT ω (ω.cell (.inl i)).1)
def hist (ω : (Om X Y M R0 R pa)) : Hist X Y PK :=
  sc.short ω.1 ω.f (List.ofFn fun i : Fin pa.t => (ω.cell (.inl i)).1)
def good (ω : (Om X Y M R0 R pa)) (ρ : M × R) : Prop := sc.Acc ω.1 ω.f ρ ω.f ∧
  if pa.ad then Disjoint (sc.W ω ρ) ((sc.hist ω).drop pa.u).cells ∧
    ¬ sc.Odd (pa.t - pa.u) pa.u pa.k (pa.k * pa.q) pa.el (sc.hist ω) ω.f (sc.Vr ω ρ)
  else ∀ xs ⊆ sc.W ω ρ, xs.card = pa.k0 → ¬ sc.Light pa.t pa.u pa.el (sc.pub0 ω) xs
/-- the order in which the newest u runs of the base first read the cells of W -/
def chain (ω : (Om X Y M R0 R pa)) : Finset X → Fam X := chainOf (steps ((sc.hist ω).2.2.take pa.u))
def adv0 (ω : (Om X Y M R0 R pa)) : Set (Om X Y M R0 R pa) :=
  cls (fun ω => if pa.ad then some ((sc.hist ω).drop pa.u) else none) ω
def gam (pa : Par) : ℝ := sc.Ef pa fun ω ρ => ind (sc.good ω ρ)
def adv1 (ω : (Om X Y M R0 R pa)) (c : Cell X M R pa.k) : Fam X :=
  if sc.good ω c.1 then
    if c.2.1 = 1 then sc.chain ω (sc.W ω c.1) else if c.2.1 = 2 then scat (sc.W ω c.1) c.2.2 else ∅
  else ∅
abbrev AVal (X Y M R0 R : Type) (pa : Par) := Set (Om X Y M R0 R pa) × (Fin pa.S → pa.PJ → Fam X)
def Adv (s : ℕ) (ω : (Om X Y M R0 R pa)) : AVal X Y M R0 R pa :=
  (sc.adv0 ω, fun s' j => if (s' : ℕ) < s then sc.adv1 ω (ω.pool s' j) else ∅)
def pV (U : Finset X) (ω : (Om X Y M R0 R pa)) : ℝ := sc.rho.E fun ρ => ind (U ⊆ sc.Vr ω ρ)
def h1 (τ : Fam X) (y : X) (ω : (Om X Y M R0 R pa)) : ℝ :=
  pa.m * sc.rho.E fun ρ => ind (sc.good ω ρ ∧ τ.biUnion id ⊆ sc.W ω ρ ∧ y ∈ sc.Vr ω ρ)
def scp (ω : (Om X Y M R0 R pa)) (τ : Fam X) : ℝ :=
  sc.rho.E fun ρ => (labs X pa.k pa.v).E fun lab => ind (sc.good ω ρ ∧ scat (sc.W ω ρ) lab = τ)
def h2 (τ : Fam X) (ω : (Om X Y M R0 R pa)) : ℝ := DD (fun τ1 => pa.m * sc.scp ω τ1) τ

abbrev CVal (X Y M R0 R : Type) (pa : Par) := Set (Om X Y M R0 R pa) × AVal X Y M R0 R pa
abbrev View (X Y M R0 R : Type) (pa : Par) := CVal X Y M R0 R pa × Fam X × (X → Option Y)

section stage
variable (st : State X (Om X Y M R0 R pa))

def leak (ω : (Om X Y M R0 R pa)) (c : Cell X M R pa.k) : Fam X :=
  if sc.good ω c.1 then
    if c.2.1 = 1 then st.pi ω (sc.W ω c.1) else if c.2.1 = 2 then scat (sc.W ω c.1) c.2.2 else ∅
  else ∅
/-- clusters leaked under st by the slots j of pool s with property A -/
def ClA (s : Fin pa.S) (A : pa.PJ → Prop) (ω : (Om X Y M R0 R pa)) : Fam X :=
  (univ.filter A).biUnion fun j => sc.leak st ω (ω.pool s j)
def Cl (s : Fin pa.S) (ω : (Om X Y M R0 R pa)) : Fam X := sc.ClA st s (fun _ => True) ω
def CC (s : ℕ) (ω : (Om X Y M R0 R pa)) : CVal X Y M R0 R pa := (st.Pub ω, sc.Adv s ω)
def _root_.PlainSigFloors.State.O (ω : (Om X Y M R0 R pa)) (τ : Fam X) : Finset X := (insert ∅ τ).biUnion (st.Lam ω)
def view (s : ℕ) (τ : Fam X) (ω : (Om X Y M R0 R pa)) : View X Y M R0 R pa := (sc.CC st s ω, τ, ω.tab (st.O ω τ))
def sig (s : Fin pa.S) (ω : (Om X Y M R0 R pa)) : View X Y M R0 R pa := sc.view st s (sc.Cl st s ω) ω
def fg (s : Fin pa.S) (j : pa.PJ) (ω : (Om X Y M R0 R pa)) : Prop := (ω.pool s j).2.1 = 1 ∧ sc.good ω (ω.pool s j).1
/-- full, good, clean, and the pool is typical -/
def ok (s : Fin pa.S) (j : pa.PJ) (ω : (Om X Y M R0 R pa)) : Prop :=
  sc.fg s j ω ∧ Disjoint (st.pi ω (sc.W ω (ω.pool s j).1)) (sc.ClA st s (· ≠ j) ω)
    ∧ pa.m ≤ 8 * (ω.un s + 1)
def lk (s : Fin pa.S) (b : View X Y M R0 R pa) (U U' : Finset X) : ℝ :=
  (sc.PO pa).post (sc.sig st s) b fun ω => ∑ j, ind (sc.ok st s j ω ∧
    U ∈ st.pi ω (sc.W ω (ω.pool s j).1) ∧ U' ∈ st.pi ω (sc.W ω (ω.pool s j).1))
def linkP (s : Fin pa.S) (ω : (Om X Y M R0 R pa)) (W : Finset X) (U U' : Finset X) : Prop :=
  pa.dl ≤ sc.lk st s (sc.view st s (sc.Cl st s ω ∪ st.pi ω W) ω) U U'
def Link (s : Fin pa.S) (ω : (Om X Y M R0 R pa)) (W : Finset X) : Prop :=
  ∃ pr : Finset X × Finset X, pr.1 ∈ st.pi ω W ∧ pr.2 ∈ st.pi ω W ∧ pr.1 ≠ pr.2 ∧
    sc.linkP st s ω W pr.1 pr.2
def Lhat (ω : (Om X Y M R0 R pa)) (ρ : M × R) : Finset X := (small pa.k (sc.Vr ω ρ)).biUnion (st.Lam ω)
def That (ω : (Om X Y M R0 R pa)) (ρ : M × R) : (M × S × (X → Option Y)) × (X → Option Y) :=
  (sc.TT ω ρ, ω.tab (sc.Lhat st ω ρ))
def PubN (s : Fin pa.S) (x : ℕ) : (Om X Y M R0 R pa) → Set (Om X Y M R0 R pa) := cls fun ω : (Om X Y M R0 R pa) =>
  (st.Pub ω, fun j => ((ω.pool s j).2.1, sc.That st ω (ω.pool s j).1),
    fun i : Fin pa.N => if (i : ℕ) < x then some (sc.That st ω (ω.tail s i).1) else none)
def PC (s : Fin pa.S) (x : ℕ) (ω : (Om X Y M R0 R pa)) : Finset X :=
  (univ.biUnion fun j => sc.Lhat st ω (ω.pool s j).1) ∪
    (univ.filter fun i : Fin pa.N => (i : ℕ) < x).biUnion fun i => sc.Lhat st ω (ω.tail s i).1
def GU (s : Fin pa.S) (x : ℕ) (U : Finset X) (ω : (Om X Y M R0 R pa)) : Set (Om X Y M R0 R pa) × (X → Option Y) :=
  (sc.PubN st s x ω, ω.tab (st.Lam ω U))
def hv (s : Fin pa.S) (x : ℕ) (ω : (Om X Y M R0 R pa)) (U : Finset X) : Finset X :=
  univ.filter fun y => pa.epsU U ≤
    (sc.PO pa).rat (sc.GU st s x U) (sc.GU st s x U ω) (sc.pV (insert y U)) (sc.pV U)
def next (s : Fin pa.S) (x : ℕ) : State X (Om X Y M R0 R pa) where
  Pub := sc.PubN st s x
  Lam ω U := st.Lam ω U ∪ sc.PC st s x ω ∪ U.powerset.biUnion (sc.hv st s x ω)
  pi ω W := mergeRule (st.pi ω W) (sc.linkP st s ω W)
/-- used (either type), good, clean, and the pool is typical -/
def okTypical (s : Fin pa.S) (j : pa.PJ) (ω : (Om X Y M R0 R pa)) : Prop :=
  (ω.pool s j).2.1 ≠ 0 ∧ sc.good ω (ω.pool s j).1 ∧
    Disjoint (sc.leak st ω (ω.pool s j)) (sc.ClA st s (· ≠ j) ω) ∧ pa.m ≤ 8 * (ω.un s + 1)
def nY (s : Fin pa.S) (y : X) (ω : (Om X Y M R0 R pa)) : ℝ := ∑ j, ind (sc.okTypical st s j ω ∧ y ∈ sc.Vr ω (ω.pool s j).1)
def py (s : Fin pa.S) (b : View X Y M R0 R pa) (y : X) : ℝ :=
  (sc.PO pa).post (sc.sig st s) b (sc.nY st s y)
def lky (s : Fin pa.S) (b : View X Y M R0 R pa) (y : X) (U U' : Finset X) : ℝ :=
  (sc.PO pa).rat (sc.sig st s) b (fun ω => ∑ j, ind (sc.okTypical st s j ω ∧ y ∈ sc.Vr ω (ω.pool s j).1 ∧
    U ∈ sc.leak st ω (ω.pool s j) ∧ U' ∈ sc.leak st ω (ω.pool s j))) (sc.nY st s y)
def tripP (s : Fin pa.S) (ω : (Om X Y M R0 R pa)) (W : Finset X) (y : X) (U U' : Finset X) : Prop :=
  1 / (4 * pa.k ^ 2) ≤ sc.lky st s (sc.view st s (sc.Cl st s ω ∪ st.pi ω W) ω) y U U'
/-- b = this is a token stage -/
def nextB (s : Fin pa.S) (x : ℕ) (b : Prop) : State X (Om X Y M R0 R pa) where
  Pub := (sc.next st s x).Pub
  Lam := (sc.next st s x).Lam
  pi ω W := if b then tokRule pa.k (st.pi ω W)
      (firstOf (sc.chain ω W) (W \ (sc.next st s x).O ω (st.pi ω W))) (sc.tripP st s ω W)
    else (sc.next st s x).pi ω W
def Sur (s : Fin pa.S) (τ : Fam X) (y : X) (ω : (Om X Y M R0 R pa)) : Prop :=
  sc.py st s (sc.view st s (sc.Cl st s ω ∪ τ) ω) y < pa.θ ∧ Disjoint τ (sc.Cl st s ω) ∧ pa.m ≤ 4 * ω.un s

def Rs (s : ℕ) (τ : Fam X) (y : X) (ω : (Om X Y M R0 R pa)) : ℝ :=
  (sc.PO pa).rat (sc.view st s τ) (sc.view st s τ ω) (sc.h1 τ y) (sc.h2 τ)
def Gp (s : Fin pa.S) (τ : Fam X) (ω : (Om X Y M R0 R pa)) : View X Y M R0 R pa × Prop :=
  ((sc.CC st s ω, sc.Cl st s ω, ω.tab (st.O ω (sc.Cl st s ω ∪ τ))), pa.m ≤ 8 * ω.un s)
def Rp (s : Fin pa.S) (τ : Fam X) (y : X) (b : View X Y M R0 R pa × Prop) : ℝ :=
  (sc.PO pa).rat (sc.Gp st s τ) b (sc.h1 τ y) (sc.h2 τ)
def jump (s : Fin pa.S) (τ : Fam X) (y : X) (ω : (Om X Y M R0 R pa)) : Prop :=
  pa.e3 ≤ sc.Rp st s τ y (sc.Gp st s τ ω) ∧
    pa.bb ^ 2 * sc.Rs st s τ y ω < sc.Rp st s τ y (sc.Gp st s τ ω)
def Omg (s : Fin pa.S) (ω : (Om X Y M R0 R pa)) (U : Finset X) (y : X) : ℝ :=
  ∑ τ : Fam X, ind (IsFam pa.k τ ∧ (U = ∅ ∨ U ∈ τ) ∧ τ.erase U ⊆ sc.Cl st s ω) * sc.Rs st s τ y ω
def Lis (s : Fin pa.S) (ω : (Om X Y M R0 R pa)) (U : Finset X) : Finset X :=
  univ.filter fun y => pa.e2 ≤ sc.Omg st s ω U y
def badHit (s : Fin pa.S) (x : ℕ) (ω : (Om X Y M R0 R pa)) (ρ : M × R) : Prop :=
  ∃ U ∈ small pa.k (sc.Vr ω ρ), ((sc.Lis st s ω U).card : ℝ) ≤ pa.LU U ∧
    ∃ y ∈ sc.Vr ω ρ, y ∈ sc.Lis st s ω U ∧ y ∉ (sc.next st s x).Lam ω U
/-- the best tail length -/
def pick (s : Fin pa.S) : ℕ := Classical.epsilon fun x => ∀ x' < pa.N,
  (sc.Ef pa fun ω ρ => ind (sc.badHit st s x ω ρ)) ≤ sc.Ef pa fun ω ρ => ind (sc.badHit st s x' ω ρ)
def badNext (s : Fin pa.S) (ω : (Om X Y M R0 R pa)) (ρ : M × R) : Prop :=
  sc.good ω ρ ∧ ∃ y ∈ sc.W ω ρ \ (sc.next st s (sc.pick st s)).O ω (st.pi ω (sc.W ω ρ)),
    (¬ ∃ pr : Finset X × Finset X, pr.1 ∈ st.pi ω (sc.W ω ρ) ∧ pr.2 ∈ st.pi ω (sc.W ω ρ) ∧
      pr.1 ≠ pr.2 ∧ sc.tripP st s ω (sc.W ω ρ) y pr.1 pr.2) ∧
    ¬ sc.Sur st s (st.pi ω (sc.W ω ρ)) y ω
/-- badNext, or the stage names an old cell of the run -/
def badTok (s : Fin pa.S) (ω : (Om X Y M R0 R pa)) (ρ : M × R) : Prop :=
  sc.badNext st s ω ρ ∨ ¬ sc.W ω ρ ∩ (sc.next st s (sc.pick st s)).O ω (st.pi ω (sc.W ω ρ))
    ⊆ st.O ω (st.pi ω (sc.W ω ρ))
def unop : ℝ := sc.Ef pa fun ω ρ => ind (sc.good ω ρ ∧ ¬ sc.W ω ρ ⊆ st.O ω (st.pi ω (sc.W ω ρ)))
def Hv (s : Fin pa.S) (b : View X Y M R0 R pa) : Finset X :=
  univ.filter fun y => b.2.2 y = none ∧
    1 / (2 * pa.v) ≤ (sc.PO pa).post (sc.sig st s) b fun ω => ind (y ∈ sc.dom ω fun _ => True)
/-- beta(H, Bad): H = (sk', c), tb = the oracle on O -/
def bet (pk : PK) (tb : X → Option Y) (Bad : Finset X) (sk' : SK) (c : X → Option Y) : ℝ :=
  sc.rho.E fun ρ => (Law.pi sc.μ).E fun f' =>
    ind (((sc.tryT sk' pk ρ).run (over tb (over c f'))).2.1 = true ∧
      ∀ x ∈ ((sc.tryT sk' pk ρ).run (over tb (over c f'))).2.2, c x ≠ none ∨ x ∈ Bad → tb x ≠ none)
def Gd (s : Fin pa.S) (ε : ℝ) (ω : (Om X Y M R0 R pa)) : Prop :=
  ∃ sk' c, ε ≤ sc.bet (sc.pkO ω) (sc.sig st s ω).2.2 (sc.Hv st s (sc.sig st s ω)) sk' c
/-- clusters of the tests, and of the other slots of the pool -/
def ClT (s : Fin pa.S) (c : Fin pa.np) (ω : (Om X Y M R0 R pa)) : Fam X :=
  sc.ClA st s (fun j => ω.IsTest s c (.inr (s, .inl j))) ω
def ClN (s : Fin pa.S) (c : Fin pa.np) (ω : (Om X Y M R0 R pa)) : Fam X :=
  sc.ClA st s (fun j => ¬ ω.IsTest s c (.inr (s, .inl j))) ω
/-- ω' has the same H^0 as ω and the same values on O(ClN ∪ τ) -/
structure Same0 (s : Fin pa.S) (c : Fin pa.np) (τ : Fam X) (ω ω' : (Om X Y M R0 R pa)) : Prop where
  r0 : ω'.1 = ω.1
  ty : ∀ a, (ω'.cell a).2.1 = (ω.cell a).2.1
  cell : ∀ a, ¬ ω.IsTest s c a → ω'.cell a = ω.cell a
  val : ∀ x ∈ sc.dom ω (fun a => ¬ ω.IsTest s c a) ∪ st.O ω (sc.ClN st s c ω ∪ τ), ω'.f x = ω.f x
def Hit (s : Fin pa.S) (j : pa.PJ) : ℝ := (sc.PO pa).E fun ω =>
  ind (sc.fg s j ω ∧ ∃ y ∈ sc.Vr ω (ω.pool s j).1, y ∈ sc.Hv st s (sc.sig st s ω))

structure Inv (s : ℕ) : Prop where
  loc : ∀ ω ω' : (Om X Y M R0 R pa), ω'.1 = ω.1 → ω'.f = ω.f → (∀ a, pa.early s a → ω'.cell a = ω.cell a) →
    st.Pub ω' = st.Pub ω ∧ st.Lam ω' = st.Lam ω ∧ st.pi ω' = st.pi ω
  stop : ∀ (ω ω' : (Om X Y M R0 R pa)) U, st.Pub ω' = st.Pub ω → (∀ x ∈ st.Lam ω U, ω'.f x = ω.f x) →
    st.Lam ω' U = st.Lam ω U
  mono : ∀ ω U U', U ⊆ U' → st.Lam ω U ⊆ st.Lam ω U'
  sub : ∀ ω U, U ⊆ st.Lam ω U
  seen : ∀ ω, sc.Seen0 ω ⊆ st.Lam ω ∅
  pk : ∀ ω ω', st.Pub ω' = st.Pub ω → sc.pkO ω' = sc.pkO ω
  pubV : ∀ ω ω', st.Pub ω' = st.Pub ω → ∀ s' : Fin pa.S, (s' : ℕ) < s → ∀ j,
    sc.Vr ω' (ω'.pool s' j).1 = sc.Vr ω (ω.pool s' j).1
  pistop : ∀ (ω ω' : (Om X Y M R0 R pa)) W, sc.CC st s ω' = sc.CC st s ω → sc.chain ω' W = sc.chain ω W →
    (∀ x ∈ st.O ω (st.pi ω W), ω'.f x = ω.f x) → st.pi ω' W = st.pi ω W
  part : ∀ ω W, IsFam pa.k (st.pi ω W) ∧ (st.pi ω W).biUnion id ⊆ W
  pub0 : ∀ ω ω', st.Pub ω' = st.Pub ω → sc.pub0 ω' = sc.pub0 ω
  hist : ∀ ω ω' : (Om X Y M R0 R pa), sc.pkO ω' = sc.pkO ω →
    (∀ a, pa.early s a → sc.TT ω' (ω'.cell a).1 = sc.TT ω (ω.cell a).1 ∧
      (ω'.cell a).2.1 = (ω.cell a).2.1) →
    (∀ x ∈ st.Lam ω ∅, ω'.f x = ω.f x) → st.Pub ω' = st.Pub ω
  size1 : ∀ ω U, U.card ≤ pa.k →
    ((st.Lam ω U \ st.Lam ω ∅).card : ℝ) ≤ pa.k + s * 2 ^ pa.k * pa.v / pa.eL
  size0 : ∀ ω, ((st.Lam ω ∅).card : ℝ) ≤ pa.t * pa.v
    + s * ((pa.m + pa.N) * (pa.v + 1) ^ pa.k * pa.sz1 + pa.v * pa.m / pa.eL)
end stage

def St (pa : Par) (tok : Finset ℕ) : ℕ → State X (Om X Y M R0 R pa)
  | 0 => { Pub := cls fun ω => (sc.pkO ω, fun i : Fin pa.t => sc.TT ω (ω.cell (.inl i)).1)
           Lam := fun ω U => U ∪ sc.Seen0 ω
           pi := fun _ _ => ∅ }
  | s + 1 => if h : s < pa.S then
      sc.nextB (St pa tok s) ⟨s, h⟩ (sc.pick (St pa tok s) ⟨s, h⟩) (s ∈ tok) else St pa tok s

lemma St_succ (tok : Finset ℕ) (s : Fin pa.S) : sc.St pa tok (s + 1)
    = sc.nextB (sc.St pa tok s) s (sc.pick (sc.St pa tok s) s) ((s : ℕ) ∈ tok) := by
  rw [St, dif_pos s.2]

lemma St_prefix {tok tok' : Finset ℕ} : ∀ n : ℕ, (∀ s < n, s ∈ tok' ↔ s ∈ tok) →
    sc.St pa tok' n = sc.St pa tok n
  | 0, _ => rfl
  | n + 1, h => by
      simp only [St, St_prefix n fun s hs => h s (by omega), h n (by omega)]

/-! ## The lemmas, as Props (under Hyp pa) -/
variable (pa) (tok : Finset ℕ)

def b1 (pa : Par) (J : ℕ) : ℝ := pa.v * (2 * pa.k + 1) * J + pa.S ^ 3 * pa.v * pa.c3 ^ pa.k / pa.bb
def bRare (pa : Par) : ℝ := pa.c3 ^ (2 * pa.k) * (pa.k + 1) * pa.v / (pa.e2 * pa.L)
def bHit (pa : Par) : ℝ :=
  2 * pa.L * pa.eL * (pa.v + 1) ^ pa.k + 2 * ((pa.k + pa.v) * pa.S * pa.m * (pa.v + 1) + pa.ha) / pa.N

def JumpSumLe : Prop := ∀ J : ℕ, pa.m * pa.c3 ^ pa.k < pa.e3 * pa.bb ^ J →
  ∑ s : Fin pa.S, (sc.Ef pa fun ω ρ => ∑ y ∈ sc.Vr ω ρ, ind (sc.good ω ρ ∧
    sc.jump (sc.St pa tok s) s ((sc.St pa tok s).pi ω (sc.W ω ρ)) y ω)) ≤ b1 pa J ∧
  ∑ s : Fin pa.S, (sc.Ef pa fun ω ρ => (labs X pa.k pa.v).E fun lab => ∑ y ∈ sc.Vr ω ρ,
    ind (sc.good ω ρ ∧ sc.jump (sc.St pa tok s) s (scat (sc.W ω ρ) lab) y ω)) ≤ b1 pa J

def PalmLe : Prop := ∀ (s : Fin pa.S) (ty : Fin 3) (b : View X Y M R0 R pa) (τ : Fam X) (y : X),
  ((sc.PO pa).post (sc.sig (sc.St pa tok s) s) b fun ω => ∑ j, ind (sc.okTypical (sc.St pa tok s) s j ω ∧
    (ω.pool s j).2.1 = ty ∧ sc.leak (sc.St pa tok s) ω (ω.pool s j) = τ ∧ y ∈ sc.Vr ω (ω.pool s j).1))
  ≤ pa.c2 * sc.Rp (sc.St pa tok s) s τ y ((b.1, b.2.1 \ τ, b.2.2), True)

def RareListLe : Prop := ∀ s : Fin pa.S, (sc.Ef pa fun ω ρ => ind (sc.good ω ρ ∧
    ∃ U ∈ insert ∅ ((sc.St pa tok s).pi ω (sc.W ω ρ)), pa.LU U < (sc.Lis (sc.St pa tok s) s ω U).card))
  ≤ bRare pa

def BadHitLe : Prop := ∀ s : Fin pa.S,
  (sc.Ef pa fun ω ρ => ind (sc.badHit (sc.St pa tok s) s (sc.pick (sc.St pa tok s) s) ω ρ)) ≤ bHit pa

def HitSumLe : Prop := ∀ (J : ℕ) (th : ℝ), tok.card ≤ pa.k → pa.m * pa.c3 ^ pa.k < pa.e3 * pa.bb ^ J → 0 < th →
  pa.e3 * pa.c2 * (pa.m * pa.k + 1) ^ pa.k ≤ th / 8 → pa.k ^ 2 * pa.dl ≤ th / 8 →
  pa.e2 * (pa.k + 1) * pa.c2 * pa.bb ^ 2 ≤ th / 4 →
  ∑ s : Fin pa.S, ∑ j, sc.Hit (sc.St pa tok s) s j ≤
    pa.S * (pa.m * (0.92 : ℝ) ^ pa.m + pa.m * (pa.v * pa.m / (pa.t + 1)) + th * (2 * pa.v * pa.d))
      + pa.m * (2 * b1 pa J + 2 * pa.k + pa.v + pa.S * bRare pa + pa.S * bHit pa)

def LNext : Prop := ∀ J : ℕ, pa.m * pa.c3 ^ pa.k < pa.e3 * pa.bb ^ J →
  pa.e3 * pa.c2 * (pa.m * pa.k + 1) ^ pa.k ≤ pa.θ / 8 →
  pa.e2 * (pa.k + 1) * pa.c2 * pa.bb ^ 2 ≤ pa.θ / 8 →
  ∑ s : Fin pa.S, (sc.Ef pa fun ω ρ => ind (sc.badTok (sc.St pa tok s) s ω ρ)) ≤
    pa.S * ((0.992 : ℝ) ^ pa.m + pa.v * pa.m / (pa.t + 1) + bRare pa + bHit pa) + 32 * b1 pa J + pa.v

def LTokens : Prop := ∀ n ≤ pa.S, tok.card = pa.k → (∀ s ∈ tok, s < n) →
  sc.unop (sc.St pa tok n) ≤
    ∑ s : Fin pa.S, ind ((s : ℕ) ∈ tok) * (sc.Ef pa fun ω ρ => ind (sc.badTok (sc.St pa tok s) s ω ρ))
      + (pa.v * (pa.t + pa.u)) ^ pa.k0 / pa.el * ((16 * pa.c3) ^ (12 * pa.k) * pa.θ) ^ pa.k0

def kap (pa : Par) (a : ℝ) : ℝ := pa.k * (2 + 2 * Real.log pa.S + Real.log (pa.S * pa.np * pa.k / pa.dl)
  + Real.log (4 * pa.S * pa.np * pa.k ^ 4 / a))
def bx (pa : Par) : ℝ :=
  pa.mp * pa.S * pa.k ^ 2 * (pa.v + 1) / (pa.np + 1) * Real.log (pa.S * (pa.k * pa.mp + 1) ^ 2)
def cost (a : ℝ) : ℝ := 3 * a * pa.d + 1 + pa.mp * sc.gam pa / 3 * kap pa a + bx pa

structure IsCode (s : Fin pa.S) (c : Fin pa.np) (B : ℝ) (cd : (Om X Y M R0 R pa) → Fam X → ℝ) : Prop where
  nonneg : ∀ ω τ, 0 ≤ cd ω τ
  sum_le : ∀ ω, ∑ τ, cd ω τ ≤ 1
  meas : ∀ τ ω ω', sc.Same0 (sc.St pa tok s) s c τ ω ω' → cd ω' τ = cd ω τ
  pos : ∀ ω, 0 < cd ω (sc.ClT (sc.St pa tok s) s c ω)
  len : ((sc.PO pa).E fun ω => -Real.log (cd ω (sc.ClT (sc.St pa tok s) s c ω))) ≤ B

def LCodeScaled : Prop := ∀ (s : Fin pa.S) (c : Fin pa.np) (a : ℝ), 0 < a → a ≤ 1 →
  ∃ cd, sc.IsCode pa tok s c (sc.cost pa a) cd

def LCode : Prop := ∀ (s : Fin pa.S) (c : Fin pa.np) (B H : ℝ) (cd : (Om X Y M R0 R pa) → Fam X → ℝ),
  sc.IsCode pa tok s c B cd → 0 < sc.gam pa → 0 ≤ H + Real.log (sc.gam pa / 2) →
  (pa.mp * sc.gam pa / 3 - pa.mp * (pa.v * pa.nw / (pa.t + 1)) - ∑ i, sc.Hit (sc.St pa tok s) s (c, i)
        - pa.mp * sc.unop (sc.St pa tok s))
      * (H + Real.log (sc.gam pa / 2)) - B - pa.mp * sc.gam pa
    ≤ pa.mp * H * (sc.PO pa).E fun ω => ind (sc.Gd (sc.St pa tok s) s (Real.exp (-H)) ω)

def LR : Prop := ∀ (s : Fin pa.S) (ε : ℝ) (Cap T0 : ℕ), 0 < ε → 0 < Cap →
  pa.sz0 + (pa.t + pa.nw) * (pa.v + 1) ^ pa.k * pa.sz1 ≤ T0 →
  ∃ A : PK → Early X Y M S,
    (∀ k, (A k).Plain ∧ (A k).Calls (pa.t + pa.nw) ((pa.t + pa.nw) * pa.v + T0 + Cap + pa.q)) ∧
    ε / 4 * ((sc.PO pa).E fun ω => ind (sc.Gd (sc.St pa tok s) s ε ω)) - pa.q * pa.d / Cap
      - (pa.t + pa.nw) / Fintype.card M ≤ sc.adv A

variable {pa}
def GdK (st : State X (Om X Y M R0 R pa)) (s : Fin pa.S) (ε : ℝ) (n : ℕ) (ω : (Om X Y M R0 R pa)) : Prop :=
  ∀ Ys : Finset X, Ys.card ≤ n →
    ∃ sk' c, ε ≤ sc.bet (sc.pkO ω) (sc.sig st s ω).2.2 (sc.Hv st s (sc.sig st s ω) ∪ Ys) sk' c
def E0 (η : ℝ) (ω : (Om X Y M R0 R pa)) : Prop := η / 2 ≤ sc.rho.E fun ρ => ind (sc.good ω ρ)

variable (pa)
structure IsCodeK (s : Fin pa.S) (c : Fin pa.np) (A0 κ Bx : ℝ) (cd : (Om X Y M R0 R pa) → Fam X → ℝ)
    (xx : (Om X Y M R0 R pa) → ℝ) : Prop where
  nonneg : ∀ ω τ, 0 ≤ cd ω τ
  sum_le : ∀ ω, ∑ τ, cd ω τ ≤ 1
  meas : ∀ τ ω ω', sc.Same0 (sc.St pa tok s) s c τ ω ω' → cd ω' τ = cd ω τ
  pos : ∀ ω, 0 < cd ω (sc.ClT (sc.St pa tok s) s c ω)
  xx0 : ∀ ω, 0 ≤ xx ω
  xxE : (sc.PO pa).E xx ≤ Bx
  len : ∀ ω, -Real.log (cd ω (sc.ClT (sc.St pa tok s) s c ω))
    ≤ A0 + (∑ i, ind (sc.fg s (c, i) ω)) * κ + xx ω

def LCodeScaledK : Prop := ∀ (s : Fin pa.S) (c : Fin pa.np) (a : ℝ), 0 < a → a ≤ 1 →
  ∃ cd xx, sc.IsCodeK pa tok s c (3 * a * pa.d + 1) (kap pa a) (bx pa) cd xx

def LCodeK : Prop := ∀ (s : Fin pa.S) (c : Fin pa.np) (A0 κ Bx H η G z : ℝ) (n : ℕ) cd xx,
  sc.IsCodeK pa tok s c A0 κ Bx cd xx → 0 < η → η ≤ 1 → 0 ≤ κ → 0 ≤ G → 96 * n ≤ η * pa.mp →
  2 * κ + G ≤ H + Real.log (η / 2) → η * pa.mp * (1 + pa.k) + A0 + z ≤ η * pa.mp * G / 48 →
  ((sc.PO pa).E fun ω => ind (sc.E0 η ω ∧ ¬ sc.GdK (sc.St pa tok s) s (Real.exp (-H)) n ω)) ≤
    Real.exp (-(η * pa.mp / 24))
      + 96 * (pa.mp * (pa.v * pa.nw / (pa.t + 1)) + ∑ i, sc.Hit (sc.St pa tok s) s (c, i)
          + pa.mp * sc.unop (sc.St pa tok s)) / (η * pa.mp)
      + Bx / (η * pa.k * pa.mp) + Real.exp (-z)

/-- v0 is the true bound on Ver's calls; pa.v is taken larger, which lowers the threshold of Hv. -/
def LRK : Prop := ∀ (s : Fin pa.S) (ε e1 : ℝ) (v0 K Cap T0 : ℕ), sc.Bounds pa.Q0 pa.qS v0 →
  0 < ε → ε ≤ 1 → 0 < e1 → 0 < Cap →
  pa.sz0 + (pa.t + pa.nw) * (pa.v + 1) ^ pa.k * pa.sz1 ≤ T0 →
  ∃ (A : PK → Early X Y M S) (succ : (Om X Y M R0 R pa) → ℝ),
    (∀ k, (A k).Plain ∧ (A k).Calls (pa.t + pa.nw) ((pa.t + pa.nw) * pa.v + T0 + Cap + K * pa.q)) ∧
    (∀ ω, 0 ≤ succ ω ∧ succ ω ≤ 1) ∧
    (∀ r0 f (ms : List M), ((Law.pi fun _ => sc.cellLaw pa.k pa.v).E fun c => succ (r0, f, c))
        - (ms.length + (pa.t + pa.nw)) * K / Fintype.card M
      ≤ sc.winEarly (sc.sk r0 f) (sc.pk r0 f) f (A (sc.pk r0 f)) ms) ∧
    ((sc.PO pa).E fun ω => ind (sc.GdK (sc.St pa tok s) s ε (K * pa.q) ω) * (1 - succ ω))
      ≤ (1 - ε) ^ K + v0 / (2 * pa.v) + K * pa.q * e1 + pa.d / (e1 * Cap)

/-- Mix over a coin i, then repeat n times. -/
def Rep : Prop := ∀ (I : Type) [Fintype I] (LI : Law I) (A : I → PK → Early X Y M S)
  (p : I → R0 → (X → Y) → ℝ) (Q0 qS v N T n : ℕ) (κ : ℝ), sc.Bounds Q0 qS v → 0 ≤ κ →
  (∀ i k, (A i k).Plain ∧ (A i k).Calls N T) → (∀ i r0 f, 0 ≤ p i r0 f ∧ p i r0 f ≤ 1) →
  (∀ i r0 f (ms : List M), p i r0 f - (ms.length + N) * κ
      ≤ sc.winEarly (sc.sk r0 f) (sc.pk r0 f) f (A i (sc.pk r0 f)) ms) →
  ∃ B : PK → Early X Y M S, (∀ k, (B k).Plain ∧ (B k).Calls (n * N) (n * (T + v))) ∧
    (sc.EW fun r0 f => 1 - (1 - LI.E fun i => p i r0 f) ^ n) - n * (n * N) * κ ≤ sc.adv B
end Scheme
end PlainSigFloors
