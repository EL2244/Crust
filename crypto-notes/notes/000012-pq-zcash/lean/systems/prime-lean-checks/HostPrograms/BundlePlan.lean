import LedgerSpec.DeviceScreen
import HostPrograms.GroupPlan
import HostPrograms.Serialiser
/-! Host code: complete a bundle and its memo for the default device. -/
namespace PrimeDesign
def spell (ws : List W) : Str := ws.flatMap fun w => Wire.le 32 w.toNat
def bare (m : Str) : Eff := ⟨[], [], [], 0, true, 0, [], 0, m⟩
def outI (o : Note) (own : Option W) : Item := ⟨.out, o, own, 0, 0, 0, 0⟩
def thetas (l : List Item) : List Item := l.zipIdx.map fun y => { y.1 with theta := num y.2 }
/-- Memo on z = 0; spends, change, lines, k zero outputs in the order of their rks; the fee note last. -/
def planS (k : Nat) (Q : Kem) (G : Group) (l : List Payee) (v f e : Nat) : Pg (List Item × List W × W × Str) := do
  let ok ← F G.acct.vr 8; let es : List (List W × W) ← l.mapM (·.entry Q 0); let n := max 1 (G.items.length + (l.length + k + 1) - if G.ins = [] then 5 else 4)
  let m := spell (0 :: (num v ^^^ (← F ok 10 [0, num 0])) :: (num f ^^^ (← F ok 10 [0, num 1])) :: 1 :: (← F ok 14 [0]) ::
    (es.map Prod.fst ++ List.replicate (n - l.length) (List.replicate 7 0)).flatten)
  let o ← record G.acct (bare m) 0; let j : W := (← F ok 9 [0]) ||| 2 ^ 255
  let fe : Item := ⟨.fee, ← record G.acct (bare m) 1, some ((← F ok 9 [0]) ||| 2 ^ 255), 0, 0, e, f⟩
  let ys := thetas ((← G.items.mapM G.fix) ++ outI o j :: ((l.zip es).map (fun u => outI ⟨u.1.pk, u.1.v, 0, u.2.2⟩ none) ++
    (List.range k).map fun i => outI ⟨o.pk, 0, 0, num i⟩ j))
  let s := (ys.zip (← ys.mapM G.link)).mergeSort (·.2.2 ≤ ·.2.2)
  pure (s.map (·.1) ++ [fe], s.map (·.2.2), (← G.link fe).2, m)
end PrimeDesign
