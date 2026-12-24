import MainLines.Order
import Extraction.TapeSpace
/-! Sites, Read, Open, probes, the extractor and the three finders.
Time is counted in draws; one draw costs T. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
namespace TapeTheorems.CompiledLine
open Car Sys
namespace Main
variable {S : Sys} (M : Main S)
abbrev Site := M.Fork × S.Sl
def rnd (s : M.Fork) : ℕ := (M.t.qry s).1.round
def Open (H : M.Run) : Prop := ¬ M.Clash H ∧ M.Read H
/-- H occupies the site x with the needed item a. -/
def At (x : M.Site) (H : M.Run) (a : S.Item) : Prop :=
  M.On x.1 H ∧ a ∈ M.Need H ∧ a.c = x.2 ∧ M.rnd x.1 ≤ S.last a.rc.id ∧ M.t.qry x.1 = (a.rc.q (M.rnd x.1), none)
noncomputable def occ (x : M.Site) (H : M.Run) : Option S.Item := if h : ∃ a, M.At x H a then some h.choose else none
/-- (s_i, c) -/
noncomputable def site (H : M.Run) (a : S.Item) (i : ℕ) : Option M.Site :=
  if h : ∃ x, M.At x H a ∧ M.rnd x.1 = i then some h.choose else none
noncomputable def chal (s : M.Fork) (H : M.Run) : S.Chal := if h : M.On s H then h.choose.2 else default
def evOf (a : S.Item) : S.K := S.ev (a.rc.st (S.io a.rc.id + 1)).cl a.c

/-- Read at a site of round i°, for type id and header hd: law of the output, mean number of draws. -/
noncomputable def readK (id : S.Ty) (hd : S.Hd) (x : M.Site) (H : M.Run) : Law S.Word × ℝ :=
  if ¬ S.leaf id ∧ M.rnd x.1 = S.io id then
    let r := S.rp id hd x.2
    let Lv := fun H => M.occ x H ≠ none
    let pt := fun H => S.pt id hd x.2 (M.chal x.1 H)
    let rs := fun H => S.rest id hd x.2 (M.chal x.1 H)
    let ev := fun H => (M.occ x H).elim 0 evOf
    ((r.read (M.draw x.1) Lv pt rs ev H).map (S.emb id hd x.2), r.draws (M.draw x.1) Lv pt rs ev H)
  else (Law.dirac default, 0)
noncomputable def read (x : M.Site) (H : M.Run) : Law S.Word × ℝ :=
  (M.occ x H).elim (Law.dirac default, 0) fun a => M.readK a.rc.id a.rc.hd x H
/-- An extended run: a run and the independent outputs of Read. -/
abbrev X := M.Run × (M.Site → S.Word)
abbrev Tapes := M.Site → List M.X
noncomputable def ker (H : M.Run) : Law (M.Site → S.Word) := Law.pi fun x => (M.read x H).1
/-- The main extended run, and a tape of probes for each site. -/
noncomputable def space : Space M.X M.Site := ⟨M.law.ext M.ker, fun x => (M.draw x.1).ext M.ker⟩

/-- The parent item and the place in its content. -/
noncomputable def up (H : M.Run) (a : S.Item) : Option (S.Item × ℕ) := a.par.elim (fun _ => none) fun z =>
  if h : ∃ a' ∈ M.Need H, a'.rc.q 0 = z.1.rc.q 0 ∧ a'.c = z.2.1 then some (h.choose, z.2.2) else none
noncomputable def word (ω : M.X) (a : S.Item) : S.Word := (M.site ω.1 a (S.io a.rc.id)).elim default ω.2
noncomputable def slice (ω : M.X) (a : S.Item) (j : ℕ) : S.Body := S.slice a.rc.id a.rc.hd a.c a.R j (M.word ω a)
/-- Open(u) -/
noncomputable def opn (ω : M.X) (a : S.Item) : Option S.Body := a.par.elim some fun _ =>
  ((M.up ω.1 a).map fun z => M.slice ω z.1 z.2).filter fun b => S.Check a.rc b
/-- Draws of Read at a, and of Open(a). -/
noncomputable def rc (H : M.Run) (a : S.Item) : ℝ := (M.site H a (S.io a.rc.id)).elim 0 fun x => (M.read x H).2
noncomputable def oc (H : M.Run) (a : S.Item) : ℝ := (M.up H a).elim 0 fun z => M.rc H z.1
noncomputable def prf (x : M.Site) (ω : M.X) : Option (S.Item × S.Body) :=
  (M.occ x ω.1).bind fun a => (M.opn ω a).map (a, ·)
noncomputable def val (x : M.Site) (ω : M.X) : Option S.T := (M.prf x ω).map fun z => z.2.τ (M.rnd x.1)
noncomputable def posAt (x : M.Site) (ω : M.X) : Finset ℕ := (M.occ x ω.1).elim ∅ fun a => S.rpos a.rc
/-- The cost of Open in a probe. -/
noncomputable def pc (x : M.Site) (ω : M.X) : ℝ := (M.occ x ω.1).elim 0 (M.oc ω.1)
/-- The body of the first probe of value u that opens p. -/
noncomputable def table (x : M.Site) (u : S.T) (p : ℕ) : List M.X → Option S.Body
  | [] => none
  | ω :: l => if M.val x ω = some u ∧ p ∈ M.posAt x ω then (M.prf x ω).map (·.2) else table x u p l
abbrev Listed (x : M.Site) (u : S.T) (l : List M.X) : Prop := filt (M.val x) 1 u ∅ l = .pass

/-- Finder for Dev at one site: read to the first value; a different one collides under D. -/
def devWin (x : M.Site) (ω : M.X) (l : List M.X) : Prop :=
  ∃ u U, M.val x ω = some u ∧ filt (M.val x) 1 u ∅ l = .fail U ∧ ∃ u' ∈ U, ∃ id, Coll (S.D id (M.rnd x.1)) (u, u')
noncomputable def devAt (x : M.Site) (ω : M.X) (l : List M.X) : ℝ :=
  (M.val x ω).elim 0 fun u => pay (fun b => 1 + M.pc x b) l (range (fReads (M.val x) 1 u ∅ l))
def DevWin (ω : M.X) (tp : M.Tapes) (a : S.Item) : Prop := ∃ x, M.At x ω.1 a ∧ M.devWin x ω (tp x)
noncomputable def devTime (ω : M.X) (tp : M.Tapes) (a : S.Item) : ℝ :=
  M.oc ω.1 a + ∑ x, ind (M.At x ω.1 a) * M.devAt x ω (tp x)
/-- Finder for Col at the site of round 1: two paths to one position. After the first value, Open runs only on
probes that name a position still wanted. -/
def colWin (x : M.Site) (ω : M.X) (l : List M.X) : Prop :=
  ∃ a b b' p, M.prf x ω = some (a, b) ∧ M.Listed x (b.τ 0) l ∧ p ∈ S.rpos a.rc ∧
    M.table x (b.τ 0) p (l.take (eReads (M.val x) 1 (M.posAt x) (b.τ 0) (S.rpos a.rc) l)) = some b' ∧
    Coll S.h (clashH S.h (S.encNode a.rc.id) 0 (S.encLeaf a.rc.id (b'.salt p, b'.col p)) (S.encLeaf a.rc.id (b.salt p, b.col p)) p
      (b'.path p) (b.path p))
noncomputable def colAt (x : M.Site) (ω : M.X) (l : List M.X) : ℝ := (M.val x ω).elim 0 fun u =>
  let f := fReads (M.val x) 1 u ∅ l
  let e := eReads (M.val x) 1 (M.posAt x) u (M.posAt x ω) l
  e + pay (M.pc x) l (range f) + pay (M.pc x) l {j ∈ Ico f e | ∃ b, l[j]? = some b ∧
    ∃ p ∈ M.posAt x b, p ∈ M.posAt x ω ∧ p ∉ opened (M.val x) (M.posAt x) u (l.take j)}
def ColWin (ω : M.X) (tp : M.Tapes) (a : S.Item) : Prop := ∃ x, M.site ω.1 a 0 = some x ∧ M.colWin x ω (tp x)
noncomputable def colTime (ω : M.X) (tp : M.Tapes) (a : S.Item) : ℝ :=
  M.oc ω.1 a + (M.site ω.1 a 0).elim 0 fun x => M.colAt x ω (tp x)
/-- Bodies of tops, simulated bodies and slices, with their records. -/
def Held (ω : M.X) (r : S.Rec) (b : S.Body) : Prop := (∃ o, (o, b) ∈ M.tops ω.1 ∧ o.rc = r) ∨ (r, b) ∈ M.sims ω.1 ∨
  ∃ a ∈ M.Need ω.1, ∃ j, a.R[j]? = some r ∧ b = M.slice ω a j
/-- The third finder. -/
def PortWin (ω : M.X) : Prop := ∃ r b r' b', M.Held ω r b ∧ M.Held ω r' b' ∧ Coll (S.D r.id 0) (b.τ 0, b'.τ 0)
/-- T_N in draws. -/
noncomputable def TN : ℝ := M.law.E fun H => ∑ a ∈ M.Need H, M.rc H a

noncomputable def pair (x : M.Site) (e : M.X × ℕ) : ℕ × S.Sym := (e.2, (M.prf x e.1).elim default fun z => z.2.col e.2)
def dec (a : S.Item) (b : S.Body) : List (ℕ × S.Sym) → S.Wit :=
  S.Dec a.rc.id a.rc.hd (b.τ (S.last a.rc.id)) (a.rc.past (S.last a.rc.id)) (a.rc.st (S.last a.rc.id)).cl
/-- Fill: Dec on the pairs held at the last site. -/
noncomputable def fill (ω : M.X) (tp : M.Tapes) (a : S.Item) : Option S.Wit :=
  (M.opn ω a).bind fun b => (M.site ω.1 a (S.last a.rc.id)).map fun x => dec a b
    ((held (M.val x) 1 (M.posAt x) (b.τ (S.last a.rc.id)) (S.v a.rc.id) (S.rpos a.rc) (tp x)).map (M.pair x))
/-- The cost of the probes that Fill reads. -/
noncomputable def fillPay (x : M.Site) (cost : M.X → ℝ) (ω : M.X) (l : List M.X) : ℝ := (M.prf x ω).elim 0 fun z =>
  pay cost l (range (gReads (M.val x) 1 (M.posAt x) (z.2.τ (M.rnd x.1)) (S.v z.1.rc.id) (S.rpos z.1.rc) l))
noncomputable def fillTime (ω : M.X) (tp : M.Tapes) (a : S.Item) : ℝ := ind (S.leaf a.rc.id) *
  (M.site ω.1 a (S.last a.rc.id)).elim 0 fun x => M.fillPay x (fun b => 1 + M.pc x b) ω (tp x)
/-- The words of ω and the witnesses wit are an explanation. -/
def Expl (ω : M.X) (wit : S.Item → Option S.Wit) : Prop := ∃ y : S.Qry → S.Port,
  (∀ a ∈ M.Need ω.1, if S.leaf a.rc.id then ∃ w, wit a = some w ∧ S.Rel a.rc.id a.rc.hd (y (a.rc.q 0)) w
    else S.Valid a.rc.id a.rc.hd a.c a.R (y (a.rc.q 0)) (M.word ω a)) ∧
  ∀ r b, M.Held ω r b → b.y = y (r.q 0)
/-- The extractor succeeds. -/
def Wins (ω : M.X) (tp : M.Tapes) : Prop := M.Open ω.1 ∧ M.Expl ω (M.fill ω tp)
/-- The probability that it fails, on infinite tapes. -/
noncomputable abbrev fail : ℝ := M.space.PP.real (Space.Ev M.Wins)ᶜ
end Main

/-- The charge of one slot in round i; P is 1 + Ψ_c and G is F_c + Ψ_c. -/
noncomputable def Sys.Λ (S : Sys) (T : ℝ) (P G : S.Ty → S.Hd → S.Sl → ℝ) (id : S.Ty) (hd : S.Hd) (c : S.Sl) (i : ℕ) : ℝ :=
  S.w id hd c * (S.ε id i + T / S.W') + ind (i = 0) * (S.wh id hd c * S.ℓ id * T / S.W) +
  ind (¬ S.leaf id ∧ i = S.io id) * (P id hd c * (S.rp id hd c).ζ +
    (S.rp id hd c).n * T * (1 / S.W' + G id hd c * S.Ξ id hd c))
/-- The charges for T_N and T_L. -/
noncomputable def Sys.ΛN (S : Sys) (id : S.Ty) (hd : S.Hd) (c : S.Sl) (i : ℕ) : ℝ :=
  ind (¬ S.leaf id ∧ i = S.io id) * (S.rp id hd c).n
noncomputable def Sys.ΛL (S : Sys) (id : S.Ty) (hd : S.Hd) (c : S.Sl) (i : ℕ) : ℝ :=
  ind (S.leaf id ∧ i = S.last id) * S.v id + ind (¬ S.leaf id ∧ i = S.io id) * ((S.rp id hd c).n * S.vs id hd c)
/-- m bounds 2^(-b_i) times the sum of Λ over slots, for all types, rounds and allowed headers. -/
def Sys.Max (S : Sys) (Λ : S.Ty → S.Hd → S.Sl → ℕ → ℝ) (m : ℝ) : Prop :=
  0 ≤ m ∧ ∀ id hd, S.allowed id hd → ∀ i ≤ S.last id, (1 / 2) ^ S.b id i * ∑ c ∈ S.slots id, Λ id hd c i ≤ m

/-- The work factors. The Dev finder picks item a with probability w(a) / (N wb), the Col finder with wh(a) / (N wb). -/
structure Main.Work {S : Sys} (M : Main S) (T N : ℝ) : Prop where
  dev : M.space.MeanU (fun ω tp => ∑ a ∈ M.Need ω.1, a.w / (N * S.wb) * ind (M.DevWin ω tp a)) ≤
    .ofReal (T / S.W') * M.space.MeanU fun ω tp => 1 + ∑ a ∈ M.Need ω.1, a.w / (N * S.wb) * M.devTime ω tp a
  col : M.space.MeanU (fun ω tp => ∑ a ∈ M.Need ω.1, a.wh / (N * S.wb) * ind (M.ColWin ω tp a)) ≤
    .ofReal (T / S.W) * M.space.MeanU fun ω tp => 1 + ∑ a ∈ M.Need ω.1, a.wh / (N * S.wb) * M.colTime ω tp a
  port : M.space.μ.P M.PortWin ≤ T / S.W' * (1 + M.TN)
end TapeTheorems.CompiledLine
