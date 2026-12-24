import FlatLedger.StandardSigner
/-! The model's signature test (Verify, msb, msg, words) for SLH-DSA-SHAKE-128f, on a signature made by OpenSSL 3.5.
Input: vk, pid, m, signature in hex, one a line. -/
namespace FlatLedger.Gate.Vec
open OneCallLayout
abbrev S := shakeSigner
instance (s r m σ) : Decidable (S.Verify s r m σ) := inferInstanceAs (Decidable (_ = true))
def unhex (s : String) : List ℕ :=
  let d := s.toList.filterMap fun c => if c.isDigit then some (c.toNat - 48) else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87) else none
  (List.range (d.length / 2)).map (let a := d.toArray; fun i => 16 * a[2 * i]! + a[2 * i + 1]!)
def le (n : ℕ) (b : List ℕ) : Bv n := let a := b.toArray; fun i => bits (a.getD (i / 8) 0) (i % 8)
def check (vk pid m sg : List ℕ) : Bool :=
  let a := sg.toArray
  decide (S.Verify (msb 128 0 (ex (le 256 vk))) (msb 128 128 (ex (le 256 vk))) (msg (le 248 pid) (le 256 m))
    (words fun j i => bits (a.getD (16 * j.val + i.val / 8) 0) (7 - i.val % 8)))
end FlatLedger.Gate.Vec
open FlatLedger.Gate.Vec in
def main : IO Unit := do
  let h ← IO.getStdin
  let vk := unhex (← h.getLine); let pid := unhex (← h.getLine); let m := unhex (← h.getLine); let sg := unhex (← h.getLine)
  IO.println s!"valid {check vk pid m sg}"
  IO.println s!"message flipped {check vk pid (m.modify 31 (· ^^^ 128)) sg}"
  IO.println s!"context flipped {check vk (pid.modify 30 (· ^^^ 1)) m sg}"
  IO.println s!"last signature byte flipped {check vk pid m (sg.modify 17087 (· ^^^ 1))}"
