import Hiding.Code.GroupProver
import NextBlock.Code.SealItems
/-! The closer of a bundle: the items again, then a seal a list. -/
namespace ByteValidator
/-- f on each member, in order; then e. -/
def eachP {α β γ : Type} (f : α → Pg 0 β) : List α → (List β → Pg 0 γ) → Pg 0 γ
  | [], e => e []
  | a :: l, e => (f a).bind fun b => eachP f l fun r => e (b :: r)
def closeB (f : List ByteArray) (o : Bundle) : Pg 0 (List Str) := let fl := (Raws.of f).load.kit (o.2.2.headD default).1.br
  eachP (fun z => (itemT (fl.at z.1.step).tb o.2.1 z.1).pg) o.2.2 fun u => let its := u.map (·.getD default); let ls := its.zip (o.2.2.map (·.2))
  eachP (shutP fl its.toArray fun i => (ls.lookup i).elim [] (callsP (fl.at i.st.step).tb fl.x.ap i)) (listsZ o.1) .out
def theB : Prover theN.Files := mkB fun _ => closeB
end ByteValidator
