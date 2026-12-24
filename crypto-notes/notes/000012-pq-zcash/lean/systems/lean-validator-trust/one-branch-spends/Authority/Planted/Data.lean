import Validator.Planted.ExampleChains
import Authority.Spec
/-! A mint of 10 on a solo account with place x, then a form that spends it; e is evidence in the block's header. -/
namespace ByteValidator.PlantedCases
def acct (x : Place) : Acct := ⟨1, zero 64, zero 32, fun p => if p = 0 then x else .pad⟩
def ntA (x : Place) (a : Str) : Note := ⟨H (acct x).akc, zero 32, zero 32, a, 0, 10⟩
def mintW (ow : Str) : Mint := ⟨0, 0, ow, 10⟩
def oA (x : Place) : Note := ntA x ((H m0.alc).take 32)
def bs2 (ow c1 c2 n1 n2 e : Str) : List Str := [blk [[0, 1] ++ ow ++ zero 12 ++ le 7 10], e ++ (fb (fm 1 [c1, c2] [n1, n2])).drop 32]
def sg (c2 : Str) : Signed := ⟨2, 1, 0, 0, zero 64, [], [le 32 1], [c2], [[], []]⟩
def xC (x : Place) : Form := fm 1 [(out 1 0 9).cm c0, (out 1 1 0).cm c0] [(oA x).nf c0 0, dum 1]
def sC : Signed := sg ((out 1 1 0).cm c0)
def bsC (x : Place) (e : Str) := bs2 (H ((oA x).owc c0)) ((out 1 0 9).cm c0) ((out 1 1 0).cm c0) ((oA x).nf c0 0) (dum 1) e
def chC (x : Place) : Chain := ⟨2, [mintW (H ((oA x).owc c0))], [xC x]⟩
def clC (x : Place) : Claims := ⟨[oA x], [], [], [acct x]⟩
def apubs (a : Acct) : List Str := (List.range 16).flatMap fun p => (List.range 4).flatMap fun d =>
  a.akc :: a.po :: subc 2 (d + 1) (a.node d (2 * p)) (a.node d (2 * p + 1)) :: (a.pl p).calls p
def pubsC (x : Place) : List Str := pubs c0 (chC x) [oA x] ++ (sC.calls ++ apubs (acct x))
/-- The explicit premise: no pair among the listed strings. -/
def FactC (x : Place) : Prop := Clean (pubsC x)
/-- A form under the word of a plan with cap 0 that pays fee 1. -/
def qD : Plan := ⟨zero 44, zero 64, zero 64, zero 64, zero 64, zero 64, 2, 0, 10, 0, 1⟩
def xD : Form := {xC .pad with as := [name (H qD.B)]}
def chD : Chain := {chC .pad with forms := [xD]}
def sD : Signed := {sC with as := xD.as}
def bsD : List Str := [(bsC .pad []).headD [], fb xD]
def FactD : Prop := parse c0 bsD = some chD ∧ txs c0 bsD = some [(xD, sD)] ∧ purse c0 bsD = some 0 ∧ Clean (pubs c0 chD [] ++ (sD.calls ++ qD.calls))
end ByteValidator.PlantedCases
