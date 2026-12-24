import UnprovedHeights.Code.LaxValidator
import Validator.ValidatorProofs.Glue
/-! What an accepting run of laxO gives. -/
namespace ByteValidator
def OtherIn : Prop := ∀ c (x : (ℕ → Bool) × List ByteArray) r g bs R, laxO c x r g bs = some R → let f := Raws.of x.2
  ∃ D R0, (f.check c g = some D ∧ R = Report.wider D R0 ∧ f.load.ok theM c r ∧ R0.Brief) ∧ ∃ bs' s ks, ledgerV c f.load.net g bs' = some (s, ks) ∧
    (∀ ch, parse c bs' = some ch → parse c bs = some ch) ∧ Got theM f.load g ((ks.flatMap (·.ys)).filter (!x.1 ·.f.t)) R0
end ByteValidator
