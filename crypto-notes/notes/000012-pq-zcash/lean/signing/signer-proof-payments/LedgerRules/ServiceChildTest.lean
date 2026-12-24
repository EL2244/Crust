import LedgerRules.WideBlockTest
import ServiceChild.ClosedServiceTest
import ServiceChild.ChildRowsPass
/-! The test of hv's service child, on the file whose ports cacOk ties; it also checks that headers have 129 to 256 words of 64 bits. FrameRows.kh spells out keyed BLAKE3 for inputs of exactly two chunks, which is this range. Joint slice. -/
namespace CompiledCircuits.PaymentCircuits
variable [S : Shp]
def svOk (c : CompiledCircuits.Cfg) (z : Fs) (s : AdQ) : Bool := c.checkSv (LedgerRules.ChainCircuits.CachedHistory.hR true) (z.b 3) (cap 5) z.e.j (z.e.fi 3).1 (z.e.fi 3).2 s.gh s.hm s.he && (cap 3 = cap 5 ∧ c.dQuad = 13 ∧ cE c 9 = LedgerRules.ChainCircuits.ChildRows.KA0 ∧ ∀ n ∈ [S.hc, S.hp], 128 < n ∧ n ≤ 256)
end CompiledCircuits.PaymentCircuits
