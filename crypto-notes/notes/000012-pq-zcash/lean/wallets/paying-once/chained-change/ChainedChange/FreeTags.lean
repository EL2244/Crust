import LedgerRules.TagTable
import ChainedChange.KeyedDeviceRule
/-! The tags of these rules are free in the recursive design's tag table. -/
theorem LedgerRules.ChainCircuits.tags_free : ([136, DomainTagNumber.dk, DomainTagNumber.da, LineRules.tl, LineRules.tj, LineRules.tset] ++ 0 :: tags.map (·.2)).Nodup := by decide
#print axioms LedgerRules.ChainCircuits.tags_free
