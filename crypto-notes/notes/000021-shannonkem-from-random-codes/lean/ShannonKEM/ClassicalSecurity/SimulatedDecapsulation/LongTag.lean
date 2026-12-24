import ShannonKEM.ClassicalSecurity.SimulatedDecapsulation.KeysFromSeeds
/-!
# The long tag

`withLongTag` sends the first block of the sender's coins as it is, as the end of the tag. That block is
independent of the others, so decryption fails just as often as without it.
-/
noncomputable section
namespace ShannonKEM.Transform
open Classical Sum
open Matrix (vecCons)
variable {lm n S : ℕ} (P : Encryption lm)

instance [h : Fintype P.Sk] : Fintype P.withLongTag.Sk := h
instance [h : Nonempty P.Sk] : Nonempty P.withLongTag.Sk := h
instance [Fintype P.Ct] : Fintype P.withLongTag.Ct := inferInstanceAs (Fintype (_ ⊕ _))

/-- The long tag does not change the failure probability. -/
theorem failureProb_withLongTag (sk A m) : P.withLongTag.failureProb sk A m = P.failureProb sk A m :=
  avg_congr fun g => (avg_cons (n := P.coinBlocks) _).trans <| avg_congr fun c =>
    avg_const (α := Block) (ind (P.decrypt sk A g (P.encrypt A (P.publicKey A sk) g c m) (· = m) ≠ m))

/-- Of the coins for `S` ciphertexts, the first blocks can be drawn before the others. -/
theorem avg_firstBlocks (f : (Fin S → Fin (n + 1) → Block) → ℚ) :
    avg f = avg fun x : Fin S → Block => avg fun c : Fin S → Fin n → Block =>
      f fun s => vecCons (x s) (c s) :=
  (avg_inv (fun (p : (Fin S → Block) × (Fin S → Fin n → Block)) s => vecCons (p.1 s) (p.2 s))
    (fun w => (fun s => w s 0, fun s j => w s j.succ)) (fun _ => rfl)
    (fun w => funext fun s => cons_eta (w s)) f).symm.trans (avg_prod _)

end ShannonKEM.Transform
