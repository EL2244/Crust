import Run.Value
import Standards.Rfc5116Second

/-! An algorithm is given by its numeric identifier. A key of another length gives `fail`. -/
namespace Run.Rfc5116Second
open Standards Standards.Rfc5116Second

def result : Option Bytes → Option (List Value)
  | some x => some [.bytes x]
  | none => some [.fail]

def ops : List Op := [
  ("aead-lengths", fun
    | [.int (.ofNat id), .int (.ofNat p)] =>
      match registry id with
      | some E => some ([E.K_LEN, E.P_MAX, E.A_MAX, E.N_MIN, E.N_MAX, E.C_MAX, E.C_LEN p].map fun n : Nat => .int n)
      | none => some [.fail]
    | _ => none),
  ("aead-encrypt", fun
    | [.int (.ofNat id), .bytes K, .bytes N, .bytes P, .bytes A] => do
      let E ← registry id
      result do (← E.encrypt (← vector? _ K) N P A).toList
    | _ => none),
  ("aead-decrypt", fun
    | [.int (.ofNat id), .bytes K, .bytes N, .bytes A, .bytes C] => do
      let E ← registry id
      result do E.decrypt (← vector? _ K) N A C
    | _ => none),
  -- An algorithm with small limits, whose ciphertext is the plaintext and one octet of the key.
  ("small", fun
    | [.bytes [k], .bytes N, .bytes X, .bytes A] => do
      let E : AEAD := {
        K_LEN := 1, P_MAX := 2, A_MAX := 3, N_MIN := 4, N_MAX := 5, C_MAX := 3, C_LEN p := p + 1
        key := by decide, positive := by decide, nonce := by decide, expands := by omega
        largest := ⟨by omega, 2, by omega⟩
        enc K _ P _ _ := first _ (P ++ K) (by simp)
        dec _ _ _ C _ := some C.dropLast }
      some ((← result ((E.encrypt #v[k] N X A).map (·.toList))) ++ (← result (E.decrypt #v[k] N A X)))
    | _ => none),
  ("nonce", fun
    | [.bytes Fixed, .int (.ofNat C), .int (.ofNat Counter)] => do
      if h : _ then some [.bytes (nonce (← vector? Fixed.length Fixed) C Counter h)] else some [.fail]
    | _ => none),
  ("implicit-nonce", fun
    | [.bytes Common, .bytes Distinct, .int (.ofNat C), .int (.ofNat Counter)] => do
      if h : _ then
        let explicit := explicitPart (← vector? Distinct.length Distinct) C Counter h
        some [.bytes explicit, .bytes (reconstruct (← vector? Common.length Common) explicit)]
      else some [.fail]
    | _ => none),
  ("gcm-permitted", fun
    | [.int (.ofNat n)] => some [.bits [permitted.P n, permitted.A n, permitted.IV n]]
    | _ => none)]

end Run.Rfc5116Second
