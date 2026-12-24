import Validator.ValidatorParts.Main
import Validator.ValidatorParts.Back
import Validator.ValidatorParts.Front
import Validator.ValidatorParts.Ref
import Validator.ValidatorParts.Words
import Validator.ValidatorParts.Appr
import Validator.ValidatorParts.Census
/-! The validator (glue). -/
namespace ByteValidator
/-- The two programs with their covers, the approval's forms. -/
structure Lib where
  (pair full : SealFront.Prog)
  ap : ApTab
namespace Files
variable (fl : Files Lib)
def fa : Nat := fl.x.full.P.az.size
def fixed : Bool := (fl.tb.ok && fl.tb.census && fl.tb.nO ≤ 160) && (fl.x.pair.wf && fl.x.full.wf) && 40 ≤ fl.fa && fl.fa + 185 ≤ fl.x.pair.P.az.size
def groups (l : List Item) : List (SealFront.Grp Item) := SealFront.groups fl.x.pair fl.x.full (l.filter (·.pair)).toArray (l.filter (!·.pair)).toArray
/-- The words of an item by kind: the group's, then the approval's. -/
def wd (P : Pre) (i : Item) (nu : V) : Array V := let G := fl.tb.gw P i
  if i.pair then let a := fl.x.ap.words i.st.as i.st.m i.st.g i.ac; #[G.w, G.w5 nu, a.a2, a.a5 fun j => nu[fl.fa + j]!] else #[G.w, G.w5 nu, #[], #[]]
def ver (l : List Item) : XP Seal := XP.test (((l.map fun i => Task.spawn fun _ => fl.tb.okW i).map Task.get).all id) fun _ =>
  let gs := fl.groups l; let P := fl.tb.pre; SealLevels.back (SealFront.sites gs) (SealFront.front (fl.wd P) gs)
end Files
def theM : Mods Lib where
  ok _ fl r := fl.fixed && fl.x.pair.P.selfTest fl.x.pair.fw fl.fa fl.tb r && fl.x.full.P.selfTest fl.x.full.fw fl.fa fl.tb r
  entry fl l := SealLevels.entry (SealFront.sites (fl.groups l))
  ver := Files.ver
  pass := SealLevels.pass
  keep fl := fl.tb.keep
def theV : Validator := mkV theM
end ByteValidator
