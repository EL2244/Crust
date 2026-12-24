import LedgerSpec.Device
/-! Host code: fill in own pk, rks and fcw of a group. -/
namespace PrimeDesign
def Group.fix (G : Group) (y : Item) : Pg Item := do pure { y with o.pk := ((← y.own.toList.mapM G.acct.addr).map (·.2.2)).headD y.o.pk }
def planK (G : Group) : Pg (List Item × List W × W) := do
  let ys ← G.items.mapM G.fix
  let ws ← ys.mapM G.link
  pure (ys, sorted ((ws.filter (!·.1)).map (·.2)), ((ws.filter (·.1)).headD default).2)
end PrimeDesign
