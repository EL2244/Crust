import Statement.KeyedStatement
import Validator.LedgerState
/-! The read primitives are the model's. -/
namespace ReadStatement
open LedgerRules.ChainCircuits LedgerRules.Safe CompiledCircuits
def RealEq : Prop := cf real = realC
def KecEq : Prop := ∀ l : List U, l.length = 21 → toW (w4 (kec 12 l) 0) = QuadByteHash.p12 l
def HEq : Prop := ∀ c t l, l ≠ [] → l.length ≤ 30 → toW (H c t l) = hashT (dial c).nt (toW c.chid) t (l.map toW)
end ReadStatement
