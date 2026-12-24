-- Part of the proof of the query bounds (definitions in ExperimentDefs).
import SignatureFloors.ForgerStatements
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
  (Q0 qS v q k t S np mp N : ℕ)
  (eL e2 e3 dl bb L : ℝ)

namespace Par
variable (pa : Par)
/-- slots in a pool -/
def m : ℕ := pa.np * pa.mp
abbrev PJ := Fin pa.np × Fin pa.mp
abbrev Idx := Fin pa.t ⊕ Fin pa.S × (pa.PJ ⊕ Fin pa.N)
/-- runs after H0 -/
def nw : ℕ := pa.S * (pa.m + pa.N)
def d : ℕ := pa.Q0 + pa.q * (pa.t + pa.nw)
def c3 : ℝ := (pa.k + 1) ^ 3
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

def labLaw (k : ℕ) : Law (Option (Fin k)) where
  p o := match o with
    | none => 1 - k / (k + 1) ^ 2
    | some _ => 1 / (k + 1) ^ 2
  nonneg o := by
    cases o
    · have : (k : ℝ) / (k + 1) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      simpa using this
    · positivity
  sum_one := by simp [Fintype.sum_option]; ring

/-- a run, a type (0 unused, 1 full, 2 decoy), labels for the scatter -/
abbrev Cell (X M R : Type) (k : ℕ) := (M × R) × Fin 3 × (X → Option (Fin k))
abbrev Om (X Y M R0 R : Type) (pa : Par) := R0 × (X → Y) × (pa.Idx → Cell X M R pa.k)

structure IsPart {X : Type} (W : Finset X) (τ : Fam X) : Prop where
  union : τ.biUnion id = W
  ne : ∅ ∉ τ
  disj : ∀ U ∈ τ, ∀ U' ∈ τ, U ≠ U' → Disjoint U U'

def scat {X : Type} {k : ℕ} (W : Finset X) (lab : X → Option (Fin k)) : Fam X :=
  (univ.image fun i : Fin k => W.filter fun x => lab x = some i).erase ∅

def small {α : Type} (k : ℕ) (V : Finset α) : Finset (Finset α) := V.powerset.filter fun U => U.card ≤ k

def mergeRule {X : Type} (τ : Fam X) (P : Finset X → Finset X → Prop) : Fam X :=
  if h : ∃ pr : Finset X × Finset X, pr.1 ∈ τ ∧ pr.2 ∈ τ ∧ pr.1 ≠ pr.2 ∧ P pr.1 pr.2 then
    insert (h.choose.1 ∪ h.choose.2) ((τ.erase h.choose.1).erase h.choose.2)
  else τ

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

def labs (X : Type) [Fintype X] (k : ℕ) : Law (X → Option (Fin k)) := Law.pi fun _ => labLaw k
def cellLaw (k : ℕ) : Law (Cell X M R k) := sc.rho.prod ((Law.unif (Fin 3)).prod (labs X k))
def PO (pa : Par) : Law (Om X Y M R0 R pa) :=
  sc.coin0.prod ((Law.pi sc.μ).prod (Law.pi fun _ => sc.cellLaw pa.k))
/-- expectation over ω and a fresh run -/
def Ef (pa : Par) (g : Om X Y M R0 R pa → M × R → ℝ) : ℝ := (sc.PO pa).E fun ω => sc.rho.E (g ω)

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
def good (ω : (Om X Y M R0 R pa)) (ρ : M × R) : Prop := sc.Acc ω.1 ω.f ρ ω.f ∧ (sc.W ω ρ).card ≤ pa.k
def gam (pa : Par) : ℝ := sc.Ef pa fun ω ρ => ind (sc.good ω ρ)
def TT (ω : (Om X Y M R0 R pa)) (ρ : M × R) : M × S × (X → Option Y) :=
  (ρ.1, (sc.Sign (sc.sk ω.1 ω.f) ρ.1 ρ.2).run ω.f, ω.tab (sc.Vr ω ρ))
def adv1 (ω : (Om X Y M R0 R pa)) (c : Cell X M R pa.k) : Fam X :=
  if sc.good ω c.1 then
    if c.2.1 = 1 then {sc.W ω c.1} else if c.2.1 = 2 then scat (sc.W ω c.1) c.2.2 else ∅
  else ∅
def Adv (s : ℕ) (ω : (Om X Y M R0 R pa)) : Fin pa.S → pa.PJ → Fam X :=
  fun s' j => if (s' : ℕ) < s then sc.adv1 ω (ω.pool s' j) else ∅
def pV (U : Finset X) (ω : (Om X Y M R0 R pa)) : ℝ := sc.rho.E fun ρ => ind (U ⊆ sc.Vr ω ρ)
def h1 (τ : Fam X) (y : X) (ω : (Om X Y M R0 R pa)) : ℝ :=
  pa.m * sc.rho.E fun ρ => ind (sc.good ω ρ ∧ sc.W ω ρ = τ.biUnion id ∧ y ∈ sc.Vr ω ρ)
def scp (ω : (Om X Y M R0 R pa)) (τ : Fam X) : ℝ :=
  sc.rho.E fun ρ => (labs X pa.k).E fun lab => ind (sc.good ω ρ ∧ scat (sc.W ω ρ) lab = τ)
def h2 (τ : Fam X) (ω : (Om X Y M R0 R pa)) : ℝ := DD (fun τ1 => pa.m * sc.scp ω τ1) τ

abbrev CVal (X Y M R0 R : Type) (pa : Par) := Set (Om X Y M R0 R pa) × (Fin pa.S → pa.PJ → Fam X)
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

def Rs (s : ℕ) (τ : Fam X) (y : X) (ω : (Om X Y M R0 R pa)) : ℝ :=
  (sc.PO pa).rat (sc.view st s τ) (sc.view st s τ ω) (sc.h1 τ y) (sc.h2 τ)
def Gp (s : Fin pa.S) (τ : Fam X) (ω : (Om X Y M R0 R pa)) : View X Y M R0 R pa × Prop :=
  ((sc.CC st s ω, sc.Cl st s ω, ω.tab (st.O ω (sc.Cl st s ω ∪ τ))), pa.m ≤ 8 * ω.un s)
def Rp (s : Fin pa.S) (τ : Fam X) (y : X) (b : View X Y M R0 R pa × Prop) : ℝ :=
  (sc.PO pa).rat (sc.Gp st s τ) b (sc.h1 τ y) (sc.h2 τ)
def jump (s : Fin pa.S) (τ : Fam X) (y : X) (ω : (Om X Y M R0 R pa)) : Prop :=
  pa.e3 ≤ sc.Rp st s τ y (sc.Gp st s τ ω) ∧
    pa.bb ^ 2 * sc.Rs st s τ y ω < sc.Rp st s τ y (sc.Gp st s τ ω)
def _root_.PlainSigFloors.State.cons (k : ℕ) (ω : (Om X Y M R0 R pa)) (τ : Fam X) : Prop :=
  st.pi ω (τ.biUnion id) = τ ∧ (τ.biUnion id).card ≤ k
def Omg (s : Fin pa.S) (ω : (Om X Y M R0 R pa)) (U : Finset X) (y : X) : ℝ :=
  ∑ τ : Fam X, ind (st.cons pa.k ω τ ∧ (U = ∅ ∨ U ∈ τ) ∧ τ.erase U ⊆ sc.Cl st s ω) * sc.Rs st s τ y ω
def Lis (s : Fin pa.S) (ω : (Om X Y M R0 R pa)) (U : Finset X) : Finset X :=
  univ.filter fun y => pa.e2 ≤ sc.Omg st s ω U y
def badHit (s : Fin pa.S) (x : ℕ) (ω : (Om X Y M R0 R pa)) (ρ : M × R) : Prop :=
  ∃ U ∈ small pa.k (sc.Vr ω ρ), ((sc.Lis st s ω U).card : ℝ) ≤ pa.LU U ∧
    ∃ y ∈ sc.Vr ω ρ, y ∈ sc.Lis st s ω U ∧ y ∉ (sc.next st s x).Lam ω U
/-- the best tail length -/
def pick (s : Fin pa.S) : ℕ := Classical.epsilon fun x => ∀ x' < pa.N,
  (sc.Ef pa fun ω ρ => ind (sc.badHit st s x ω ρ)) ≤ sc.Ef pa fun ω ρ => ind (sc.badHit st s x' ω ρ)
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
  pistop : ∀ (ω ω' : (Om X Y M R0 R pa)) W, sc.CC st s ω' = sc.CC st s ω →
    (∀ x ∈ st.O ω (st.pi ω W), ω'.f x = ω.f x) → st.pi ω' W = st.pi ω W
  part : ∀ ω W, IsPart W (st.pi ω W)
  hist : ∀ ω ω' : (Om X Y M R0 R pa), sc.pkO ω' = sc.pkO ω →
    (∀ a, pa.early s a → sc.TT ω' (ω'.cell a).1 = sc.TT ω (ω.cell a).1 ∧
      (ω'.cell a).2.1 = (ω.cell a).2.1) →
    (∀ x ∈ st.Lam ω ∅, ω'.f x = ω.f x) → st.Pub ω' = st.Pub ω
  size1 : ∀ ω U, U.card ≤ pa.k →
    ((st.Lam ω U \ st.Lam ω ∅).card : ℝ) ≤ pa.k + s * 2 ^ pa.k * pa.v / pa.eL
  size0 : ∀ ω, ((st.Lam ω ∅).card : ℝ) ≤ pa.t * pa.v
    + s * ((pa.m + pa.N) * (pa.v + 1) ^ pa.k * pa.sz1 + pa.v * pa.m / pa.eL)
end stage

def St (pa : Par) : ℕ → State X (Om X Y M R0 R pa)
  | 0 => { Pub := cls fun ω => (sc.pkO ω, fun i : Fin pa.t => sc.TT ω (ω.cell (.inl i)).1)
           Lam := fun ω U => U ∪ sc.Seen0 ω
           pi := fun _ W => W.image fun x => {x} }
  | s + 1 => if h : s < pa.S then sc.next (St pa s) ⟨s, h⟩ (sc.pick (St pa s) ⟨s, h⟩) else St pa s

lemma St_succ (s : Fin pa.S) :
    sc.St pa (s + 1) = sc.next (sc.St pa s) s (sc.pick (sc.St pa s) s) := by
  rw [St, dif_pos s.2]

/-! ## The lemmas, as Props (under Hyp pa) -/
variable (pa)

def b1 (pa : Par) (J : ℕ) : ℝ := pa.v * (pa.k + 1) * J + pa.S ^ 3 * pa.v / pa.bb
def bRare (pa : Par) : ℝ := pa.c3 ^ pa.k * (pa.k + 1) * pa.v / (pa.e2 * pa.L)
def bHit (pa : Par) : ℝ :=
  2 * pa.L * pa.eL * (pa.v + 1) ^ pa.k + 2 * pa.k * pa.S * pa.m * (pa.v + 1) / pa.N

def JumpSumLe : Prop := ∀ J : ℕ, pa.m * pa.c3 ^ pa.k < pa.e3 * pa.bb ^ J →
  ∑ s : Fin pa.S, (sc.Ef pa fun ω ρ => ∑ y ∈ sc.Vr ω ρ, ind (sc.good ω ρ ∧
    sc.jump (sc.St pa s) s ((sc.St pa s).pi ω (sc.W ω ρ)) y ω)) ≤ b1 pa J

def PalmLe : Prop := ∀ (s : Fin pa.S) (b : View X Y M R0 R pa) (τ : Fam X) (y : X),
  ((sc.PO pa).post (sc.sig (sc.St pa s) s) b fun ω => ∑ j, ind (sc.ok (sc.St pa s) s j ω ∧
    (sc.St pa s).pi ω (sc.W ω (ω.pool s j).1) = τ ∧ y ∈ sc.Vr ω (ω.pool s j).1))
  ≤ pa.c2 * sc.Rp (sc.St pa s) s τ y ((b.1, b.2.1 \ τ, b.2.2), True)

def RareListLe : Prop := ∀ s : Fin pa.S, (sc.Ef pa fun ω ρ => ind (sc.good ω ρ ∧
    ∃ U ∈ insert ∅ ((sc.St pa s).pi ω (sc.W ω ρ)), pa.LU U < (sc.Lis (sc.St pa s) s ω U).card))
  ≤ bRare pa

def BadHitLe : Prop := ∀ s : Fin pa.S,
  (sc.Ef pa fun ω ρ => ind (sc.badHit (sc.St pa s) s (sc.pick (sc.St pa s) s) ω ρ)) ≤ bHit pa

def HitSumLe : Prop := ∀ (J : ℕ) (th : ℝ), pa.m * pa.c3 ^ pa.k < pa.e3 * pa.bb ^ J → 0 < th →
  pa.e3 * pa.c2 * (pa.m * pa.k + 1) ^ pa.k ≤ th / 8 → pa.k ^ 2 * pa.dl ≤ th / 8 →
  pa.e2 * (pa.k + 1) * pa.c2 * pa.bb ^ 2 ≤ th / 4 →
  ∑ s : Fin pa.S, ∑ j, sc.Hit (sc.St pa s) s j ≤
    pa.S * (pa.m * (0.92 : ℝ) ^ pa.m + pa.m * (pa.v * pa.m / (pa.t + 1)) + th * (2 * pa.v * pa.d))
      + pa.m * (2 * b1 pa J + pa.k + pa.v + pa.S * bRare pa + pa.S * bHit pa)

def cost (a : ℝ) : ℝ := a * pa.d + 1
  + pa.mp * sc.gam pa / 3 * pa.k * (Real.log (1 / a) + 2 + 2 * Real.log pa.S
      + Real.log (pa.S * pa.np * pa.k / pa.dl))
  + pa.mp * pa.S * pa.k ^ 2 / (pa.np + 1) * Real.log (pa.S * (pa.k * pa.mp + 1) ^ 2)

structure IsCode (s : Fin pa.S) (c : Fin pa.np) (B : ℝ) (cd : (Om X Y M R0 R pa) → Fam X → ℝ) : Prop where
  nonneg : ∀ ω τ, 0 ≤ cd ω τ
  sum_le : ∀ ω, ∑ τ, cd ω τ ≤ 1
  meas : ∀ τ ω ω', sc.Same0 (sc.St pa s) s c τ ω ω' → cd ω' τ = cd ω τ
  pos : ∀ ω, 0 < cd ω (sc.ClT (sc.St pa s) s c ω)
  len : ((sc.PO pa).E fun ω => -Real.log (cd ω (sc.ClT (sc.St pa s) s c ω))) ≤ B

def LCodeScaled : Prop := ∀ (s : Fin pa.S) (c : Fin pa.np) (a : ℝ), 0 < a → a ≤ 1 →
  ∃ cd, sc.IsCode pa s c (sc.cost pa a) cd

def LCode : Prop := ∀ (s : Fin pa.S) (c : Fin pa.np) (B H : ℝ) (cd : (Om X Y M R0 R pa) → Fam X → ℝ),
  sc.IsCode pa s c B cd → 0 < sc.gam pa → 0 ≤ H + Real.log (sc.gam pa / 2) →
  (pa.mp * sc.gam pa / 3 - pa.mp * (pa.v * pa.nw / (pa.t + 1)) - ∑ i, sc.Hit (sc.St pa s) s (c, i))
      * (H + Real.log (sc.gam pa / 2)) - B - pa.mp * sc.gam pa
    ≤ pa.mp * H * (sc.PO pa).E fun ω => ind (sc.Gd (sc.St pa s) s (Real.exp (-H)) ω)

end Scheme
end PlainSigFloors
