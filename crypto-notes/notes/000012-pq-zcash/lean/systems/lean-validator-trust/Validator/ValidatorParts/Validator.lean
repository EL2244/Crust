import Validator.ValidatorParts.Main
import Validator.ValidatorParts.Back
import Validator.ValidatorParts.Front
import Validator.ValidatorParts.Ref
import Validator.ValidatorParts.Words
import Validator.ValidatorParts.Appr
import Authority.ApprovalTables.ApprovalReference
import Authority.ApprovalTables.ApprovalTable
import Authority.ApprovalTables.Census
/-! The validator (glue). -/
namespace ByteValidator
/-- The programs with their covers (pair1, full1: step 1, if two), the approval's forms. -/
structure Lib where
  two : Bool
  (pair full pair1 full1 : SealFront.Prog)
  ap : ApTab
namespace Files
variable (fl : Files Lib)
/-- The files with the tables and programs of step s. -/
def on (s : Nat) : Files Lib := {fl.at s with x := if s = 0 then fl.x else {fl.x with pair := fl.x.pair1, full := fl.x.full1}}
def fa : Nat := fl.x.full.P.az.size
def fixed : Bool := (fl.tb.ok && fl.tb.census && fl.tb.nO ≤ 160) && (fl.x.pair.wf && fl.x.full.wf) && 40 ≤ fl.fa && fl.fa + 185 ≤ fl.x.pair.P.az.size
def groups (l : List Item) : List (SealFront.Grp Item) := SealFront.groups ([0, 1].flatMap fun s => let u := l.filter (·.st.step = s)
  [((fl.on s).x.pair, (u.filter (·.pair)).toArray), ((fl.on s).x.full, (u.filter (!·.pair)).toArray)])
/-- The words of an item by kind: the group's, then the approval's. -/
def wd (P : Pre) (i : Item) (nu : V) : Array V := let G := fl.tb.gw P i
  if i.pair then let a := fl.x.ap.words i.st.as i.st.m i.st.g i.ac; #[G.w, G.w5 nu, a.a2, a.a5 fun j => nu[fl.fa + j]!] else #[G.w, G.w5 nu, #[], #[]]
def ver (l : List Item) : XP Seal := XP.test (((l.map fun i => Task.spawn fun _ =>
    i.st.step ≤ fl.x.two.toNat && (fl.on i.st.step).tb.okW i).map Task.get).all id) fun _ =>
  let gs := fl.groups l; let P := fl.tb.pre; let Q := fl.tb1.pre
  SealLevels.back (SealFront.sites gs) (SealFront.front (fun i => (fl.on i.st.step).wd (if i.st.step = 0 then P else Q) i) gs)
def tests (r : Coin) : Bool := (fl.fixed && fl.tb.censusFacts fl.x.ap.hm) && fl.x.pair.P.selfTest fl.x.pair.fw fl.fa fl.tb r &&
  fl.x.full.P.selfTest fl.x.full.fw fl.fa fl.tb r && fl.x.pair.P.selfTestA fl.x.pair.fw fl.fa fl.tb r
def fixedCan : Bool := (fl.aty.length = 32 ∧ fl.x.ap = .can fl.x.ap.hm) && fl.x.ap.test fl.x.ap.hm
end Files
def theM : Mods Lib where
  ok _ fl r := fl.fixedCan && (fl.on 0).tests r && (!fl.x.two || (fl.on 1).tests r)
  entry fl l := SealLevels.entry (SealFront.sites (fl.groups l))
  ver := Files.ver
  pass := SealLevels.pass
  keep fl := fl.tb.keep
def theV : Validator := mkV theM
end ByteValidator
