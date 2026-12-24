import Validator.ValidatorProofs.GlueIface
import Validator.ValidatorProofs.Kec
import Validator.ValidatorParts.Back
/-! What back takes from front, and what it gives (back_safe proves Back). -/
open Module
namespace ByteValidator
/-- (Out, In) of a call with input a, as bits. -/
def ioB (a : St) : KN ⊕ KN → F2 := Sum.elim (bits (perm a)) (bits a)
/-- FRONT: on 2^l sites, front l runs a protocol that leaves a false claim on any inputs that break Rows. -/
def FrontOk (sites : ℕ) (front : ℕ → XP Front) (Rows : (ℕ → St) → Prop) : Prop := ∀ l, 8 ≤ l → sites ≤ 2 ^ l →
  ∃ π : PolyMultLevels.Proto (Prop × ((Fin l → F) × Dual F (KN ⊕ KN → F)) × F), XP.Sim (front l) π (fun a o => o.1 ∧ a.Is o.2) ∧ ∀ In, ¬ Rows In →
    π.RBR fun o => o.1 → o.2.2 ≠ o.2.1.2 (_root_.Seal.mle (fun c => _root_.Seal.up F (ioB (In (Nat.ofBits c)))) o.2.1.1)
/-- BACK: the first tree names a table whose calls meet Rows. -/
def Back : Prop := ∀ {X} (M : Mods X), M.pass = SealLevels.pass → ∀ sites front Rows, FrontOk sites front Rows →
  (SealLevels.back sites front).Safe (fun z Us => ∃ In, Rows In ∧ ∀ c < sites, z.Holds (mkV M) (z.cols Us) (mid (In c) 3)) []
end ByteValidator
