import LedgerSpec.Completeness
import HostPrograms.Serialiser
import HostPrograms.SharedHost
/-! Host code: each lot's first transaction stamped, the others stripped; the block is run once, to count its calls. -/
namespace PrimeDesign
def bareOf (is : List W) (r : List Tx) : List (W × Tx) := (is.zip r).filter fun x => x.2.body.eff.on ∧ x.2.stamp.isNone
def strip (t : Tx) : Tx := { t with stamp := none }
def dress (c : Cfg) (u : Lot) : Pg (List Tx) := if u.on = [] then pure (u.l.map strip) else do
  let t ← get u.l.head?; let r := u.l.tail.map strip
  let is ← r.mapM (·.ok)
  let n ← name c .tg (sorted (u.on.flatMap (·.words)))
  pure (⟨t.body, t.sigs, some ⟨u.a, n, sorted ((bareOf is r).map (·.1)), u.pf⟩⟩ :: r)
def pack0 (c : Cfg) {Hi : Hist} (v : View Hi) (us : List Lot) : Pg Str := do
  let s := Wire.enc (← us.mapM (dress c)).flatten
  let _ ← block c Hi (fun _ _ _ => true) v s
  pure s
end PrimeDesign
