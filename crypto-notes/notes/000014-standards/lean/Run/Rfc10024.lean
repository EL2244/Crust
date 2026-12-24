import Run.Rfc9846
import Standards.Rfc10024

/-! The client's ML-KEM keys are given by the seed `d ‖ z`. -/
namespace Run.Rfc10024
open Standards Standards.Rfc9846 Standards.Rfc10024 Run.Rfc9846

def groups : List (Σ G : HybridGroup, Bytes → Option G.ECDHE.Key) := open Sp800186 in
  [⟨X25519MLKEM768, vector? 32⟩, ⟨SecP256r1MLKEM768, pair P256⟩, ⟨SecP384r1MLKEM1024, pair P384⟩]
def group (value : Nat) := groups.find? (·.1.value.toNat = value)

def keys (G : HybridGroup) (seed : Bytes) : Option (Vector Byte G.ekLength × Vector Byte G.dkLength) := do
  Fips203.ML_KEM.KeyGen_internal (P := G.MLKEM) (← vector? 32 (seed.take 32)) (← vector? 32 (seed.drop 32))

def client (G : HybridGroup) (seed : Bytes) (key : G.ECDHE.Key) (share : Bytes) := do
  let dk := (← keys G seed).2
  if h : _ then G.client dk key share h else none

def letter : Recommended → Value
  | .Y => .bytes (Rfc8032.ascii "Y")
  | .N => .bytes (Rfc8032.ascii "N")
  | .D => .bytes (Rfc8032.ascii "D")

def ops : List Op := [
  ("registry", fun
    | [] => some (registry.flatMap (fun (G, dtls, r) => [nat G.value.toNat, bit dtls, letter r]) ++
        obsoleted.flatMap fun (value, r) => [nat value.toNat, letter r])
    | _ => none),
  ("client-share", fun
    | [.int (.ofNat g), .bytes seed, .bytes key] => do
      let some ⟨G, read⟩ := group g | none
      some [.bytes (G.clientShare (← keys G seed).1 (← read key))]
    | _ => none),
  ("client-secret", fun
    | [.int (.ofNat g), .bytes seed, .bytes key, .bytes share] => do
      let some ⟨G, read⟩ := group g | none
      ends (client G seed (← read key) share) ([.bytes ·])
    | _ => none),
  ("server-secret", fun
    | [.int (.ofNat g), .bytes key, m, .bytes share] => do
      let some ⟨G, read⟩ := group g | none
      ends (G.server (← read key) share (← Rfc8017.rbg 32 m)) fun (s, K) => [.bytes s, .bytes K]
    | _ => none),
  -- The two handshake traffic secrets of a client.
  ("client", fun
    | [.int (.ofNat s), .bytes seed, .bytes key, .bytes CH, .bytes SH] => do
      let (S, e) := (← suite s, ← serverShare SH)
      let some ⟨G, read⟩ := group e.group.toNat | none
      let K ← ← client G seed (← read key) e.key_exchange
      schedule S.HASH [0, 0, 0, 0, 0, 0, 1, 1] none (some K) fun | .ClientHello1 => CH | .ServerHello => SH | _ => none
    | _ => none),
  -- The share in the ServerHello, and the two secrets of a server.
  ("server", fun
    | [.int (.ofNat s), .bytes key, m, .bytes CH, .bytes SH] => do
      let (S, g) := (← suite s, (← serverShare SH).group)
      let some ⟨G, read⟩ := group g.toNat | none
      let e ← (← clientShares CH).find? (·.group = g)
      let (share, K) ← ← G.server (← read key) e.key_exchange (← Rfc8017.rbg 32 m)
      guard (share = (← serverShare SH).key_exchange.val)
      schedule S.HASH [0, 0, 0, 0, 0, 0, 1, 1] none (some K) fun | .ClientHello1 => CH | .ServerHello => SH | _ => none
    | _ => none)]

end Run.Rfc10024
