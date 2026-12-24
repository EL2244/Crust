import NodeHiding.SeededDraws
/-! Steps as programs over attempts. Definitions. -/
open Finset Classical
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding
variable {P V Rq Rc Ob Out I : Type}

/-- a step on fixed records a i: all records up to the first result (Reproofs.retry with the draws fixed) -/
def stepD (res : Rc → Option Ob) (a : I → Rc) : List I → List Rc × Option Ob
  | [] => ([], none)
  | i :: l => if res (a i) = none then ((a i) :: (stepD res a l).1, (stepD res a l).2) else ([a i], res (a i))

/-- ask the attempts l of q until a result comes -/
def stepAsk (res : Rc → Option Ob) (q : Rq) :
    List I → (List Rc × Option Ob → Adv P V (Rq × I) Rc Out) → Adv P V (Rq × I) Rc Out
  | [], k => k ([], none)
  | i :: l, k => .req (q, i) fun r =>
      if res r = none then stepAsk res q l fun o => k (r :: o.1, o.2) else k ([r], res r)

/-- an adversary that asks for steps, as one that asks for attempts -/
def steps (res : Rq → Rc → Option Ob) (l : List I) :
    Adv P V Rq (List Rc × Option Ob) Out → Adv P V (Rq × I) Rc Out
  | .done o => .done o
  | .call x k => .call x fun y => steps res l (k y)
  | .req q k => stepAsk (res q) q l fun o => steps res l (k o)
end NodeHiding
