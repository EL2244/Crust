import Acceptance.AcceptanceProofs.Completeness
import Validator.ValidatorProofs.BackIface
/-! What back takes from front, and what it gives; back_comp gives BackC. -/
open Module
namespace ByteValidator
/-- The call at unused sites: its state after chi of round 3 (from 0) is 0. -/
noncomputable def padIn : St := bitsE.symm (kp.In 3 0)
/-- FRONT: on 2^l sites with the calls In, front l leaves a true claim, at cost 30,000. -/
def FrontC (sites : ℕ) (front : ℕ → XP Front) (In : ℕ → St) : Prop := ∀ l, 8 ≤ l → l ≤ 21 → sites ≤ 2 ^ l → (front l).Cp 30000 fun a =>
  ∃ o : ((Fin l → F) × Dual F (KN ⊕ KN → F)) × F, a.Is o ∧ o.2 = o.1.2 (_root_.Seal.mle (fun c => _root_.Seal.up F (ioB (In (Nat.ofBits c)))) o.1.1)
def BackC : Prop := ∀ sites front In, sites ≤ 2 ^ 21 → (∀ s, sites ≤ s → In s = padIn) → FrontC sites front In →
  (SealLevels.back sites front).Comp (fun _ Us σ _ => σ = 0 ∧ Us ≠ []) [] 1 65535
end ByteValidator
