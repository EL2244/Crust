import CircuitFiles.Check
import CircuitFiles.Programs
import LedgerRules.CompletenessAssignment
import LayoutCheckers.FlatSealCompletion
import RecursiveGate.ListedVerifiers
import RecursiveGate.RegistryGate
/-! The input of a step, the table that it gives, and the check that this table is valid. Definitions.
g is a registry with the advice of its soundness check, and i the id of the step. -/
namespace StepInputs
open TowerField CompiledCircuits RecursiveGate GenericNodeText
open Leaf (D Dg n64)
open RecursiveGate.RootCheck hiding vr head
open NodeHiding.Files (Con Plan Tbl row look tab)
open RecursiveVerifier.NodeText hiding hdr Kd Nd V4 Op
open RecursiveVerifier (dE)
open CompiledCircuits.FrameRows (v v4)

/-- An object: id, root, and the bytes of accumulator and proof. -/
structure Object where
  id : ℕ
  root : Dg
  e : List UInt8
/-- The input of a step: children; the root of the header and the root that the app gives; branch bit and input of the trapdoor call;
the values of the app's inner ports and of the variables of its statements. -/
structure Input where
  kids : List Object
  (root out : Dg)
  br : Bool
  td : Dg
  link : ℕ → K
  data : ℕ → ℕ → K
/-- An app: statements, each a list of terms that vanish, with names for their ports. Ports of one name hold one value. -/
abbrev App := List (Stm × List ℕ)

section
variable (g : Gt) (i : ℕ)
def words (j : ℕ) : List K := n64 j :: n64 (g.X.lo j) :: (uD g.R.key).l
def Object.header (o : Object) : List K := words g o.id ++ o.root.l ++ acc (g.R.nb o.id) (g.R.ib o.id) o.e
def Object.digest (o : Object) : Dg := (xof realC g.X.ka (o.header g) 0).1
def verifier (j : ℕ) : Vr := vrA g.key g.k g.S j (g.X.lo j)
/-- Check accepts the object: proof, both claims and accumulator. -/
def Object.Checks (o : Object) : Prop := Vf (xof realC) g.R (fun j _ => verifier g j) o.id (g.X.lo o.id) (o.digest g) o.e = true
/-- The ports below 1000: the app's root, then root, digest, id and rank of each child. -/
def Input.port (x : Input) (n : ℕ) : K := if n < 1000 then
  (x.out.l ++ x.kids.flatMap fun o => o.root.l ++ (o.digest g).l ++ [n64 o.id, n64 (g.X.lo o.id)]).getD n 0 else x.link n
def Input.env (x : Input) (n : ℕ) : Env := ⟨x.data n, realC, fun _ _ => []⟩
/-- 𝖥(td): 64 bytes of BLAKE3 keyed by td, on the message kt, 255 -/
def trapdoor (kt td : Dg) : Dg × Dg := realC 0 (n64 (33 + 2 ^ 32 * 27)) td kt ⟨255, 0, 0, 0⟩
/-- A valid input: the children have allowed ids and pass Check, the app's assertions are met, and the app ends with the root,
unless the branch bit is 1 and the trapdoor call gives τ. -/
structure Input.Valid (app : App) (x : Input) : Prop where
  kids : List.Forall₂ (fun p o => o.id ∈ p ∧ o.Checks g) (g.kids i) x.kids
  app : ∀ y ∈ app.zipIdx, (∀ z ∈ y.1.1.zs, z.v (x.env y.2) = 0) ∧ y.1.1.port.map (·.v (x.env y.2)) = y.1.2.map (x.port g)
  root : if x.br then trapdoor g.X.kt x.td = (g.X.t0, g.X.t1) else x.root = x.out

/-! The sources. Variables of the frame: header 0.., app's root 300, bit 304, trapdoor input 308, child j from 1000 (j + 1), its picks 500 further, inner ports from 2^23. -/
def below : Bool := (g.kids i).flatten.all (g.X.lo · < g.X.lo i)
def frameCfg : FrameRows.Cfg := ⟨0, (g.kids i).map (·.map n64), true, below g i, n64 i, n64 (g.X.lo i), n64 (g.X.lo i), g.X.ka, g.X.kt, g.X.t0, g.X.t1⟩
def slots : List (List ℕ × ℕ) := (g.kids i).zipIdx
def head (s : List ℕ × ℕ) : List Tm := hdr (dim g.R (s.1.headD 0)) (1000 * s.2 + 1000)
def digestT (s : List ℕ × ℕ) : List Tm := hint 20 4 (c64 0 :: ((mapD cs g.X.ka).l ++ head g s))
def picks (s : List ℕ × ℕ) : List ℕ := R s.1.length (1000 * s.2 + 1500 + ·)
def portT (n : ℕ) : Tm := if n < 1000 then
  gk ((v4 300).l ++ (slots g i).flatMap fun s => let o := 1000 * s.2 + 1000; (v4 (o + 6)).l ++ digestT g s ++ [v o, v (o + 1)]) n else v (2 ^ 23 + n)
/-- the variables whose columns the check shows: headers and picks of the children -/
def shownV : List ℕ := (slots g i).flatMap fun s => R (dim g.R (s.1.headD 0)).n (1000 * s.2 + 1000 + ·) ++ picks s
def frameS (app : App) : Stm := ⟨(FrameRows.stm (frameCfg g i)).zs, (app.flatMap (·.2)).map (portT g i) ++ (R 10 v ++ ap (.bit 304) [] :: (shownV g i).map v) ++
  (slots g i).flatMap (fun s => let o := 1000 * s.2 + 1000; v o :: v (o + 1) :: (v4 2).l ++ digestT g s), []⟩
def results (y : Vo) : List Tm := y.st.l ++ ([y.v1, y.v2, y.al, y.a2, y.s6] ++ y.gp ++ y.xz ++ y.rl ++ y.rw ++ y.s ++ y.cf).flatMap E.l
def sizes (y : Vo) : List ℕ := [y.gp, y.xz, y.rl, y.rw, y.s, y.cf].map List.length
def unflat (n : List ℕ) (l : List Tm) : Vo := let f := fun j => els (l.drop (19 + 3 * (n.take j).sum)) (n.getD j 0)
  ⟨q4 l 0, el l 4, el l 7, el l 10, el l 13, el l 16, f 0, f 1, f 2, f 3, f 4, f 5⟩
/-- the 64 quotients of the fold: variables 0.. hold s₆(z) and z -/
def quotS (wide : Bool) : Stm := let l := R 198 v
  ⟨if wide then [] else (List.range 64).flatMap fun t => fd [(el l (6 + 3 * t), el l 3 + k (cs (omK t)))] (el l 0), [], []⟩

/-- Untrusted. Q: the ops of frame and verifiers; Z n: those that vanish by source n; exA, exS, exP, ex: its registers of ports, shown words,
statements and results of the children; op lists of the sources, of the app and of the weights; len: sizes of a verifier's results;
adv: the table's columns in the plain layout; var: the columns of the weights' variables; lay, col: the columns of the app's variables and ports. -/
structure Advice where
  Q : Array Op
  Z : ℕ → List ℕ
  (exA exS exP : List ℕ)
  ex : ℕ → List ℕ
  frame : Prog × Sim
  kid : ℕ → ℕ → Pr → Prog × Sim
  quot : ℕ → Prog × Sim
  app : ℕ → Prog
  len : ℕ → List ℕ
  adv : Adv
  var : ℕ → Kv
  wp : Stm → Prog
  lay : ℕ → Lay
  col : ℕ → ℕ
variable (P : Plan) (app : App) (a : Advice)
def Advice.prog : Prog := let n := (g.kids i).length
  ⟨a.Q, (List.range (2 * n + 1)).flatMap a.Z, [], (a.exA ++ a.exS ++ (List.range n).flatMap a.ex).map (·, 0)⟩
def Advice.progs : List (Stm × Prog) := let p := a.prog g i; let T := terms a.Q
  (⟨p.zs.map (T[·]!), [], p.port.map (T[·.1]!)⟩, p) :: app.zipIdx.map fun y => (⟨y.1.1.zs, [], y.1.1.port⟩, a.app y.2)
def resultV (j : ℕ) : List ℕ := R (a.ex j).length (20000 * j + 20000 + ·)
def sourcesOk : Bool := simulates a.Q a.frame.2 ⟨frameS g i app, 0, fun _ => none, true⟩ a.frame.1 (fun _ => none) (a.Z 0) (a.exA ++ a.exS ++ a.exP) &&
  (a.exA.length = (app.flatMap (·.2)).length && a.exS.length = 11 + (shownV g i).length && (app.flatMap (·.2)).all (· < 2 ^ 23)) &&
  (slots g i).all fun s => let j := s.2; let o := 1000 * j + 1000
    simulates a.Q (a.quot j).2 ⟨quotS (g.wd (s.1.headD 0)), (8 + j) * 2 ^ 24, fun t => if t < 6 then (a.ex j)[16 + t]? else none, false⟩ (a.quot j).1 (fun _ => none) (a.Z (2 * j + 2)) [] &&
    (22 ≤ (a.ex j).length && (a.ex j).length < 20000 && s.1.length < 500 && (dim g.R (s.1.headD 0)).n < 500) &&
    (LedgerRules.BackendDecider.par (fun d => let y := (verifier g d).y; let p := a.kid j d y
      sizes y.1.1 = a.len j && g.X.lo d ≤ g.X.lo i && simulates a.Q p.2 ⟨⟨y.2.z, results y.1.1, []⟩, (1 + j) * 2 ^ 24, fun t => if t < 10 then a.exP[10 * j + t]? else none, false⟩ p.1
        (fun t => if t = o + 1 then some (n64 (g.X.lo d)) else if 2 ≤ t ∧ t < 6 then (words g d)[t]? else none) (a.Z (2 * j + 1)) (a.ex j)) s.1.toArray).all id

/-! Constraints as rows over the words -/
def limbs (l : List Con) : Array RowChecker.Row := (⟨[], []⟩ :: l.flatMap fun k => CompiledCircuits.parts ⟨k.ps, k.c⟩).toArray
def freeRows (G : ℕ → ℕ → Lc) : List Con := (List.range 3).flatMap fun kind => (List.range 16384).flatMap fun r => (NodeHiding.Files.parts (row G kind r)).filter P.Free
def inShape (c : ℕ) : Bool := c % 256 < 208 && c / 256 < 3904
def limb (l : Lc) (j : ℕ) : Kv := l.map fun e => (e.1, [e.2.c0, e.2.c1, e.2.c2].getD j 0)
/-- two rows with the same products have the same sum -/
def twin (s : CompiledCircuits.Sg × Std.HashMap (List (Kv × Kv)) Kv) (q : Rq) : CompiledCircuits.Sg × Std.HashMap (List (Kv × Kv)) Kv := let r := q.map (red s.1 s.1.size)
  match s.2[r.1]? with | some c => (elim s.1 ([], add c r.2), s.2) | none => (s.1, s.2.insert r.1 r.2)
/-- The rows T follow from the rows of the op lists l in the plain layout, and the forms X hold the ports of the first list from n on. -/
def follows (T : Array RowChecker.Row) (X : List Kv) (n : ℕ) (l : List (Stm × Prog)) (a : Adv) : Bool :=
  let Z := a.parts l; let E := (Z.flatMap (·.z.s.toList) ++ (links Part.ports Z).map fun x => eqR x.1 x.2).toArray
  let σ := (E.foldl twin (E.foldl elim ((E.filter fun q => q.1 = [] ∧ q.2.length < 2).foldl elim {}), {})).1; let V := (E.filter (·.1 ≠ [])).map fun q => toRow (q.map (red σ σ.size))
  let d := index V; let tm := a.tm Z.toArray
  Z.all (·.ok a) && l.length ≤ 56 && a.oh 0 = none && T.all (a.row tm σ V d.find) && X.all (fun x => a.fit (toL x)) &&
  X.map (fun x => red σ σ.size (sub (a.dl tm) x)) = (((Z.take 1).flatMap Part.ports).drop n).map (red σ σ.size)

/-- the columns of the variables, as the soundness check of the registry reads them -/
def columns : AdC := g.a i (txt tv g.R g.X i).2
/-- the claims of the children, on variables -/
def claims : List Cl := (slots g i).flatMap fun s => let h := s.1.headD 0; let y := unflat (a.len s.2) ((resultV a s.2).map v)
  [c0 (dim g.R h) (head g s), c1 (g.wd h) (spec g.S h).e[0]! y, c2 (R (g.R.ib i) fun b => k (mix s.1 (1000 * s.2 + 1000) (· / 2 ^ b % 2))) y]
/-- The weights at the point held by the variables 10..; they are the variables 400.., and the claimed values 500.. -/
def weightText : M Unit := do
  let d := dim g.R i; let r := els (R (3 * d.pt) fun t => v (10 + t)) d.pt; let c := claims g i a
  let e64 ← eqM (((r.take d.g).drop 8).take 6) 64; let e32 ← eqM ((r.drop (d.g + d.b + 8)).take 5) 32; let b64 ← eqM (((r.drop d.g).take d.b).take 6) 64
  let u ← mp (wt d r e64 e32 b64) c
  RecursiveVerifier.NodeText.eqs (u.flatMap E.l) (R (3 * c.length) fun t => v (400 + t))
  RecursiveVerifier.NodeText.eqs (c.flatMap (·.v.l)) (R (3 * c.length) fun t => v (500 + t))
def weightVar (rd : ℕ → Kv) (x : ℕ) : Kv :=
  if x < 400 then [((P.pi ((x - 10) / 3)).getD ((x - 10) % 3) 0, 1), ((P.ch ((x - 10) / 3)).getD ((x - 10) % 3) 0, 1)]
  else if x < 500 then limb (P.weight.ps.getD ((x - 400) / 3) ([], [])).1 ((x - 400) % 3)
  else if x < 1000 then limb (P.claim.ps.getD ((x - 500) / 3) ([], [])).1 ((x - 500) % 3) else if x < 20000 then rd x else a.var x
def maskedRows : List Con := (List.range P.steps.size).filterMap fun m => match P.mask m, P.step m with | some _, .solve k _ => some k | _, _ => none
/-- The check of an input's table. -/
def okInput : Bool := let G := look (tab 32 16384 (RecursiveVerifier.ProductDecider.Gm (g.R.C i))) (RecursiveVerifier.ProductDecider.Gm (g.R.C i))
  let F := freeRows P G; let rd := (columns g i).var; let n := (g.kids i).length
  let Y := ((shownV g i ++ (List.range n).flatMap (resultV a)).map (weightVar P a rd))
  (i ∈ g.R.ids && n < 8 && g.X.lo i < 2 ^ 64 && P.weight.ps.length = 3 * n && F.all (·.cols.all inShape) && (P.br :: P.st).all inShape &&
    Y.all (·.all fun e => inShape e.1 && P.tm e.1 = 0) && (List.range 3).all fun q => (List.range 16384).all fun r =>
      (RecursiveVerifier.ProductDecider.kr g.k q r).all (· % 256 < 208)) &&
  sourcesOk g i app a && follows (limbs F) ((P.st ++ [P.br]).map vr ++ Y) a.exA.length (a.progs g i app) a.adv &&
  (n = 0 || P.n = (dim g.R i).pt && P.n < 130 && let T := limbs (F ++ maskedRows P); let s : Stm := ⟨((weightText g i a).run { nv := 2 ^ 22 }).2.z, [], []⟩
    CompiledCircuits.check T 0 s (index T).find (a.wp s) ⟨weightVar P a rd, fun _ => 0, fun _ _ => []⟩)

/-- The words that the plan calls statement, accumulator and branch bit are those of the header and of the frame in the soundness check,
and the accumulator is the point, or 0 if there are no slots, and the value. -/
def okHeader : Bool := let rd := (columns g i).var; let e := (spec g.S i).e; let n := (dim g.R i).pt
  !g.wd i && e[0]! = 12 && zbE e = 64 && P.n = (if g.kids i = [] then 0 else n) && R (dim g.R i).n rd = (P.st ++ P.acc).map vr && rd 304 = vr P.br &&
  (List.range (3 * n + 3)).all fun x => let c := P.acc.getD x 0; let k := P.con c; let one := fun c => (c, NodeHiding.Files.kT 1)
    let l := if 3 * n ≤ x then [one (P.v.getD (x - 3 * n) 0)] else if P.n = 0 then [] else [one ((P.pi (x / 3)).getD (x % 3) 0), one ((P.ch (x / 3)).getD (x % 3) 0)]
    NodeHiding.Files.same [one c] l || (P.solved k && k.ps = [] && NodeHiding.Files.same k.c (one c :: l))

/-- The circuit holds the rows of the app's statements, and ports of one name are one column, which for the names below 1000 is the frame's. -/
def okApp : Bool := let T := tableC (g.R.C i); let d := index T
  app.zipIdx.all fun y => CompiledCircuits.check T (g.cap i) ⟨y.1.1.zs, [], y.1.1.port⟩ d.find (a.app y.2) (a.lay y.2) && (a.app y.2).port.map (·.2) = y.1.2.map a.col &&
    y.1.2.all fun n => 1000 ≤ n || (g.F i)[n]? = some (a.col n)
/-- the variables of Q that hold id, rank, key, the children and Check's values, and the registers that read no others -/
def kidVar (t : ℕ) : Bool := t < 6 || (1000 ≤ t && t < 2 ^ 23) || 2 ^ 24 ≤ t
def kidOp : Opc → Bool | .var t | .bit t => kidVar t | o => closed o
def kidStep (C : Array Bool) : CompiledCircuits.Op → Array Bool
  | .app o l => let b := kidOp o && l.all (C.getD · false); C.push b
  | .out _ r => let b := C.getD r false; C.push b
/-- the unchanged words that the table of an input takes from these alone -/
def kidWord (tm : ℕ → Tm) (C : Array Bool) (c : ℕ) : Bool := inShape c && 166 ≤ c % 256 && !a.adv.der c && P.tm c = 0 && (a.adv.dl tm c).all fun e => let u := e.1 / 256
  if 200 ≤ e.1 % 256 then e.1 % 256 = 200 && kidVar u else u ≤ a.adv.nv || (u - (a.adv.nv + 1) < a.adv.S && C.getD (u - (a.adv.nv + 1)) false)
/-- The challenges and the weights of the fold read only such words and the draws. -/
def okFold : Bool := let Z := (a.adv.parts (a.progs g i app)).toArray; let C := a.Q.foldl kidStep #[]; let gr := kidWord P a (a.adv.tm Z) C; let lab := fun m => (P.mask m).isSome
  a.adv.oh 0 = none && P.shows id (fun c => gr c || (P.pad c).isSome || c ∈ P.κ ++ P.k ++ P.salt) true P.chs &&
  P.all (fun m => !lab m || P.agrees P.ren gr lab false m) && P.weight.ps.all fun p => Plan.formOk P.ren (P.good gr lab P.steps.size) p.1
/-- The input that a table v holds, for the children kids. -/
def Input.read (v : ℕ → K) (kids : List Object) : Input := let ρ := GenericNodeText.env tv g.R g.X i (g.a i) realC v; let d := Leaf.d4 ρ.v
  ⟨kids, d 6, d 300, (d 6).l ≠ (d 300).l, d 308, fun n => v (a.col n), fun n u => CompiledCircuits.ev v ((a.lay n).var u)⟩

/-! The table -/
noncomputable section
variable (x : Input)
def frameV (t : ℕ) : K := if t < 1000 then (words g i ++ x.root.l ++ .replicate 290 0 ++ x.out.l ++ [RowChecker.bitK x.br, 0, 0, 0] ++ x.td.l).getD t 0
  else if 2 ^ 23 ≤ t then x.link (t - 2 ^ 23) else match x.kids[t / 1000 - 1]? with
    | some o => if t % 1000 < 500 then (o.header g).getD (t % 1000) 0 else RowChecker.bitK (((g.kids i).getD (t / 1000 - 1) []).idxOf o.id = t % 1000 - 500)
    | none => 0
/-- the values of Check's run -/
def Object.env (o : Object) : Env := vρ (xof realC) (verifier g o.id) g.R.C (uD g.R.key) (g.R.nb o.id) (g.R.ib o.id) o.id (g.X.lo o.id) (o.digest g) o.e
def Object.quot (o : Object) (t : ℕ) : K := let m := vk (o.env g) ((results (verifier g o.id).y.1.1).drop 16)
  if t < 6 then m.getD t 0 else
    let q := @Classical.epsilon T ⟨T.zero⟩ fun q => iF q = dE m 0 / (dE m 1 + TowerProofs.HiddenFolds.ptE ((t - 6) / 3)); [q.c0, q.c1, q.c2].getD (t % 3) 0
def progV (t : ℕ) : K := let n := t / 2 ^ 24
  if n = 0 then frameV g i x t else if n < 8 then (x.kids[n - 1]?.map fun o => (o.env g).v (t % 2 ^ 24)).getD 0 else (x.kids[n - 8]?.map (·.quot g (t % 2 ^ 24))).getD 0
def envs : ℕ → Env | 0 => ⟨progV g i x, realC, fun _ _ => []⟩ | n + 1 => x.env n
/-- The table of an input: its words by the linear map of the advice, the words inside each block by the compression function. -/
def Input.words (c : ℕ) : K := if inShape c then LayoutChecks.filS (RowChecker.blk (wOf realC off0 a.adv (envs g i x) (a.adv.tm (a.adv.parts (a.progs g i app)).toArray)
  fun j => if j = 168 then 1 else 0) (c / 256)) (c % 256) else 0
def Input.table : Tbl := fun c => iK (x.words g i app a c)
end
end
end StepInputs
