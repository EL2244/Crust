import Authority.Spec
import Validator.ValidatorParts.Ledger
/-! The statements that V derived carry the txid, id and anchor of the signed data as the specification reads them (proved as txOk_ok). -/
namespace ByteValidator
deriving instance DecidableEq for Form
instance (s : Signed) : Decidable s.Fits := by unfold Signed.Fits; infer_instance
def signsB (c : Cfg) : List Mined → List (Form × Signed) → Bool
  | [], [] => true
  | y :: ys, z :: tx => let m := z.2.m; let i := z.2.id
    ((z.2.Fits ∧ z.2.as = z.1.as ∧ ¬ (0 < z.2.ex ∧ z.2.ex < z.1.t)) ∧ y.f = z.1) && y.st.all (fun x => x.m = m ∧ x.id = i ∧ x.l = z.1.l) && signsB c ys tx
  | _, _ => false
def txOk (c : Cfg) (bs : List Str) (ys : List Mined) : Bool := (txs c bs).any (signsB c ys)
end ByteValidator
