import Validator.Serial
import Authority.ApprovalTables.Validator
/-! theW too reads G one point after another. -/
namespace ByteValidator
theorem Sq.lrun (c net) : ∀ bs s, Sq.Tr (LS.run c net · s bs)
  | [], _ => Sq.const _
  | _ :: bs, _ => Sq.bind (Sq.step' _ _ _ _) fun _ => Sq.map _ (Sq.lrun c net bs _)
theorem serialW_of {X : Type} (M : Mods X) (hm dev) : Serial (mkW M hm dev).1 := fun c (fl : Files X) r bs =>
  have t : Sq.Tr fun g => (mkW M hm dev).run c fl r g bs := (congrArg Sq.Tr (funext fun g => by
      show _ = Option.filter (fun _ => (ledgerV c fl.net g bs).any _) ((mkV M).run c fl r g bs)
      cases (mkV M).run c fl r g bs <;> cases ledgerV c fl.net g bs <;> rfl)).mp
    (Sq.bind (Sq.all c M fl r bs) fun R => Sq.bind (f := (ledgerV c fl.net · bs)) (Sq.bind (Sq.init' _) (Sq.lrun _ _ bs)) fun z =>
      Sq.const ((some R).filter fun _ => txOk c bs (z.2.flatMap (·.ys)) && (seats z.2).length ≤ 2 ^ 44))
  t.1.imp fun t e => ⟨e, fun G g => ⟨fun h => (e _).trans ((t.enough G g h).trans (e _).symm), fun h n => t.needs G g h (e g ▸ n)⟩⟩
theorem serialW : Serial theW.1 := serialW_of _ _ _
end ByteValidator
#print axioms ByteValidator.serialW
