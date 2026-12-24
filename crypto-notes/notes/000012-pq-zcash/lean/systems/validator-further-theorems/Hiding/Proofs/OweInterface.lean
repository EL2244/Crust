import Hiding.Code.Owe
import Acceptance.AcceptanceProofs.Reach
/-! What Seals takes from owe and wrap, stated as ByteValidator.OweOk and proved as owe_ok in OweBack.lean. -/
namespace ByteValidator
def OweOk : Prop := ∀ b c (f : Raws) r g bs ty xs, oweU b c f r g bs = some (ty, xs) → ∃ fl ∈ f.load.k0 :: f.load.ks, let ix := listsZ bs
  (f.load.ok theM c r ∧ fl.testHonest r ∧ ty = fl.aty ∧ ty.length = 32 ∧ fl.x.ap.hm = f.b0.k.hm) ∧
  (∀ x ∈ xs, (f.load.kit x.br = fl ∧ x.step ≤ fl.x.two.toNat) ∧ x.Fits ∧ x.pid = c.pid ∧ x.K = (fl.at x.step).tb.K ∧ (¬ x.g < x.R → x.as = [])) ∧
  (ix.length < 256 ∧ (xs = [] → ix = []) ∧ ∀ l ∈ ix, (l.length ≤ 8192 ∧ fl.need (l.map (xs[·]!.kind)) ≤ 2 ^ 21) ∧ ∃ ts : List (List Str), (ts.length ≤ 8 ∧ ∀ r ∈ ts, r.flatten.length < 2 ^ 32) ∧
    ∀ j ∈ l, j < xs.length ∧ xs[j]!.recs ∈ ts) ∧
  ∀ h its sl zs, g.Le h → xs.mapM (itemOf c fl h) = some its → sl.length = ix.length → (∀ s ∈ sl, s.length ≤ 172000) →
    (ix.zip sl).mapM (sealV theM fl h its.toArray) = .ok zs →
    parse c (wrapZ bs sl) = parse c bs ∧ ∃ R, laxU c f r h (wrapZ bs sl) = some R ∧ (b → theU.run c f r h (wrapZ bs sl) = some R)
end ByteValidator
