import Validator.NodeRun
import Validator.InnerProofs
import Validator.OuterCodes
import Validator.OuterHashes
/-! The validator. -/
namespace ReadStatement
def mkR (pk : W) : Validator where
  run := runR pk
  acc f κ fl y := if y.headD 0 < 3 then accN (fl.headD .empty) (dec fl.tail) f κ y else accI pk f y
  code i := if i.1 < 192 then codeN i else codeI i
  pass z := if z.kind.1 < 192 then passN z else passI z
  rows fl i := if i.1 < 192 then rowsN (dec fl) i else rowsI pk i
  lanes := lanesI pk
  live _ i j := i.1 < 66 && j < capR i
  kids fl ad i v := let F := dec fl; let a := v.toArray; (adv F ad).elim [] fun A => if i.1 < 66 then kidsN F A i (a.getD · 0) ++ kidsI pk A i (a.getD · 0) else []
  more fl ad i v := let F := dec fl; let a := v.toArray; (if i.1 < 66 then (adv F ad).elim [] (moreN pk F · i (a.getD · 0)) else moreI pk i (a.getD · 0)).take v.length
def theR : Validator := mkR pk0
end ReadStatement
