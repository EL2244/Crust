import WalletProgram.PlanFeeLaws
import WalletProgram.ShapePremises
/-! LawY on linkK; name (a txid names its act: fresh coins) is a premise. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore LedgerRules.HushGames LedgerRules.Safe List
variable {cf : Conf} {X : Xt} {st : Bool} {F : Fam (setup cf X).o (setup cf X).b0.par (setup cf X).Hs} {sp} (t : FitH cf X F sp) (t' : FitP cf X F sp) {U : Univ (linkK cf X st).prog} {Y} (i : U.In Y) {a : OnceLinks.Cs}
  (s1 : (heldC cf X st F sp Y).Sub a) (s2 : (planC cf X st F sp Y).Sub a) (gd : OnceLinks.Good (setup cf X) a)
def lawY (name : ∀ {g a k ch x i pl co g' a' k' ch' x' i' pl' co' p p'}, U.plan k p → U.plan k' p' → Pl.txid cf p = Pl.txid cf p' → ¬Pl.plan p = none →
    ((linkK cf X st).fn g).build a k ch x i pl co = some p → ((linkK cf X st).fn g').build a' k' ch' x' i' pl' co' = some p' → Act.aid x = Act.aid x') : ConsentProgram.LawY (readK cf X st) U (lawF cf st) := ⟨fun c b => cf.scale * ((readK cf X st).blk ⟨none, 0, 0, 0⟩ c b).units, fun g c b h => congrArg (cf.scale * ·) (law_units g c b h), fun _ _ _ => rfl,
  law_late t i s1 gd, law_sameY t' i s2 gd, name, fun is b r => (is_kind is).1 ((kind_plan b).1 r), law_pub⟩
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.lawY
