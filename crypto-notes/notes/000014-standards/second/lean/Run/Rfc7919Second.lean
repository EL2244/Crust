import Run.Domain
import Standards.Rfc7919Second

/-! A list is given by its length and its elements, and an absent one by `fail`. A cipher suite is a number, odd for
an FFDHE suite. An ending is the number of its alert, 0 if it has none. Each name begins with `second.`. -/
namespace Run.Rfc7919Second
open Standards Standards.Rfc7919Second Run.Domain
set_option exponentiation.threshold 1023

def list : Reader (Option (List Nat)) := do
  let .int (.ofNat n) ← value | pure none
  some <$> (List.range n).mapM fun _ => nat

def some' {α : Type} (x : Reader (Option α)) : Reader α := do ← x
def codes : Reader (Option (List Codepoint)) := (·.map (·.map (.ofNat 16))) <$> list
def group : Reader Group := do named (.ofNat 16 (← nat))

def ending : Option Ending → List Value
  | none => []
  | some .insufficient_security => [.int 71]
  | some .handshake_failure => [.int 40]
  | some .unnamed => [.int 0]

instance (p n : Nat) : Decidable (Shorter p n) := Nat.decLt ..
instance (S : Server Nat) (h : ClientHello Nat) : (s : Selection Nat) → Decidable (S.May h s)
  | .named .. | .custom _ | .other _ | .refuse _ => by unfold Server.May; infer_instance

/-- The policy that accepts the groups of at least `bits + 1` bits. -/
def policy (bits : Nat) (h : 767 ≤ bits) : Policy where
  accepts p _ := ¬Shorter p bits
  must p _ hp := by simpa [Shorter] using Nat.lt_of_lt_of_le hp (Nat.pow_le_pow_right (by omega) h)

def ops : List Op := [
  op "second.group" do
    let some G := named (.ofNat 16 (← nat)) | pure [.fail]
    pure ([G.b, G.p, G.q, g, G.strength, G.exponentBits].map fun n : Nat => .int n),
  op "second.floorE" do pure [.int (floorE (← nat))],
  op "second.modulus" do pure [.int (modulus (← nat) (← nat))],
  -- Fermat's test of `q` to the base `a`.
  op "second.fermat" do
    let (G, a) := (← group, ← nat)
    pure [truth (powMod a (G.q - 1) (G.q - 1 + 1) = 1)],
  op "second.codepoint" do
    let c : Codepoint := .ofNat 16 (← nat)
    pure [truth (isFFDHE c), truth (isPrivateUse c)],
  op "second.ranges" do
    let (p, m, x) := (← nat, ← nat, ← nat)
    pure ([decide (InRange p x), @decide (Traditional p x) instDecidableAnd, @decide (Short m x) instDecidableAnd].map truth
      ++ ending (server p x)),
  op "second.client" do
    let (offered, bits, signature) := ((← some' codes).filterMap named, ← nat, ← nat)
    if h : _ then
      pure (ending (client offered (policy bits h) ⟨if signature = 2 then none else some (signature = 1), ← nat, ← nat, ← nat⟩))
    else failure,
  op "second.server" do
    let (suites, groups, suite, group) := (← some' list, ← codes, ← some' list, ← some' codes)
    let selection : Selection Nat ← match ← nat, ← nat with
      | 0, s => do pure (.named s (.ofNat 16 (← nat)))
      | 1, s => pure (.custom s)
      | 2, s => pure (.other s)
      | _, e => pure (.refuse (if e = 71 then .insufficient_security else .handshake_failure))
    pure [truth (decide (Server.May ⟨(· % 2 = 1), suite.contains, group.contains⟩ ⟨suites, groups⟩ selection))],
  op "second.preferred" do
    let (supported, groups) := (← some' codes, ← some' codes)
    pure [(preferred supported.contains groups).elim .fail (.int ·.toNat)]]

end Run.Rfc7919Second
