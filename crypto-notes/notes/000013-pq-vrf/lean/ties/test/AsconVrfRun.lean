import Replay
import VrfRust.AsconVrf.Funs
import VrfRust.AsconVrfHash.Funs
/-! AsconVrfRun CALLS FILE [NAME]: plays vectors of ascon-vrf on its translation, with the translated oracle.rs as the outside
calls. CALLS is keys, verify or prove. A refused proof gives an empty output. -/
open Aeneas Aeneas.Std Replay ascon_vrf

open ascon_vrf_hash.oracle in
instance : Ext where
  oracle_second_matrix := second_matrix
  oracle_first_matrix := first_matrix
  oracle_key_point := key_point
  oracle_keystream := keystream
  oracle_aes256 := aes256
  oracle_input_point := input_point
  oracle_encrypt128 := encrypt128
  oracle_aes128 := aes128
  oracle_coins := coins
  oracle_encrypt256 := encrypt256
  oracle_digest := digest
  oracle_encrypt128_all := encrypt128_all
  oracle_encrypt256_counters := encrypt256_counters
  oracle_challenge := challenge
  oracle_third_message := third_message
  oracle_second_message := second_message
  oracle_first_message := first_message
  oracle_salt := salt
  oracle_output := output

def params : Play lean.params.Params := do
  match (← get).lines.lookup "params" with
  | some "recommended" => pure .Recommended
  | some "fast" => pure .Fast
  | some "slow" => pure .Slow
  | _ => throw "no parameters"
def secret : Play vrf.SecretKey := do
  must "secret key" (vrf.SecretKey.Insts.CoreConvertTryFromShared0SliceU8Error.try_from (slice (← input "secret_key")))
def keys : Play Unit := do
  let k ← secret
  expect "public_key" (ofArray (← call (do let p ← vrf.SecretKey.impl.public_key k; p.to_bytes)))
  expect "output" (ofArray (← call (k.evaluate (slice (← input "input")))))
def prove : Play Unit := do
  let p ← params
  let k ← secret
  let (y, q) ← call (k.prove p (slice (← input "input")))
  expect "output" (ofArray y)
  expect "proof" (ofVec (← call q.to_bytes))
def verify : Play Unit := do
  let p ← params
  let k ← must "public key" (vrf.PublicKey.Insts.CoreConvertTryFromShared0SliceU8Error.try_from (slice (← input "public_key")))
  let x ← input "input"
  let before := (← get).lines
  let q ← must "proof" (lean.proof.Proof.from_bytes p (slice (← input "proof")))
  let after := (← get).lines
  modify ({ · with lines := before })
  expect "output" (match ← call (k.verify (slice x) q) with | .Ok y => ofArray y | .Err _ => .empty)
  modify ({ · with lines := after })
/-- Plays each vector of the file. -/
def each (p : Play Unit) : Play Unit := do
  for _ in (← get).lines.filter (·.1 = "params") do
    modify fun c => { c with lines := c.lines.dropWhile (·.1 ≠ "params") }
    p
def main (args : List String) : IO UInt32 :=
  play (each (match args.headD "" with | "keys" => keys | "verify" => verify | _ => prove)) (args.drop 1)
