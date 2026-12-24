import PrunedLedger.DeviceClaims
import PrunedLedger.MemoScan
/-! Runs under a host's one-time key, and mints in Scan. -/
namespace PrunedLedger.M
set_option synthInstance.maxSize 16000
variable (T : Table) (H : Hash Nat)
/-- the account that the device displays -/
def Press.acct (R : Press) : Acct := ⟨(R.pol H).avk H, R.vr⟩
/-- the branch is listed, and the run is under that avk or has no spend under any key of the host -/
abbrev Press.Seen (R : Press) : Prop := T.Lists R.eff.br ∧ (R.avk = (R.pol H).avk H ∨ ∀ a ∈ R.acts, a.spend = false) ∧
  R.D1 (T.parOf R.eff) H ∧ R.D2' T ∧ R.D3 ∧ R.D4 T ∧ R.m < R.eff.c
/-- a mint with κ and the public word w -/
def scanMint (a : Acct) (par w κ id v : Nat) : Option (Nat × Note Nat) :=
  let k := M.G H 16 [par, a.xk H par, w]; let N : Note Nat := ⟨a.pk H k, v, H .mint [id], M.G H 17 [par, a.xk H par, w]⟩
  if (N.tri H).κ = κ then some (k, N) else none
end PrunedLedger.M
