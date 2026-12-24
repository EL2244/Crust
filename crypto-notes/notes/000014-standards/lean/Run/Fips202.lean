import Run.Value
import Standards.Fips202.Fast
import Standards.Fips202.Requirements

/-! A message is given as `H n`, the arguments of `h2b`, and an output as the result of `b2h`. A parameter
that the text does not admit gives `fail`. -/
namespace Run.Fips202
open Standards Standards.Fips202

def digits (x : Bytes) : Vector Digit (2 * x.length) :=
  let a := first x.length x
  .ofFn fun k =>
    let byte := (a[k.val / 2]'(by omega)).toNat
    Fin.ofNat 16 (if k.val % 2 = 0 then byte / 16 else byte)

def message (x : Bytes) (n : Nat) : Option Bits :=
  if h : n ≤ 8 * x.length then some (h2b (digits x) n h) else none

def output (S : Bits) : List Value :=
  let H := b2h S
  [.bytes (List.ofFn fun i : Fin (ceilDiv S.length 8) =>
    .ofNat 8 (16 * H[2 * i.val].val + H[2 * i.val + 1].val))]

def hash {d : Nat} (name : String) (f : Bits → Vector Bool d) (H? : Nat → Option Hash) : List Op := [
  (name, fun
    | [.bytes x, .int (.ofNat n)] => do output (f (← message x n))
    | _ => none),
  (name ++ "-bytes", fun
    | [.int (.ofNat max), .bytes x] => match H? max with
      | some H => some [.int H.B, .int H.L, if h : _ then .bytes (H x h) else .fail]
      | none => some [.fail]
    | _ => none),
  -- The Monte Carlo test of the validation system: 1000 digests, each of the one before.
  (name ++ "-monte", fun
    | [.bytes x] => do output (Nat.repeat (fun M => f M) 1000 (← message x (8 * x.length)))
    | _ => none)]

def xof (name : String) (f : Bits → (d : Nat) → Vector Bool d) : List Op := [
  (name, fun
    | [.bytes x, .int (.ofNat n), .int (.ofNat d)] => do output (f (← message x n) d)
    | _ => none),
  -- Each message is the first 128 bits of the output before, and each length, in bytes from lo to hi,
  -- comes from its last two bytes.
  (name ++ "-monte", fun
    | [.bytes x, .int (.ofNat len), .int (.ofNat lo), .int (.ofNat hi)] =>
      let step := fun ((out, len) : Bytes × Nat) =>
        let out : Bytes := bytesOfBitsLsb (f (bitsOfBytesLsb ((out ++ .replicate 16 0).take 16)) (8 * len))
        (out, lo + natOfBytesBE (out.drop (len - 2)) % (hi - lo + 1))
      some [.bytes (Nat.repeat step 1000 (x, len)).1]
    | _ => none)]

/-- An operation on states of width `b`. -/
def onState (b : Nat) (x : Bytes) (f : [Width b] → Vector Bool b → Vector Bool b) : Option (List Value) :=
  if h : _ then have : Width b := ⟨h⟩; do output (f (← vector? b (← message x b))) else some [.fail]

def step (name : String) (f : {b : Nat} → [Width b] → StateArray b → StateArray b) : Op :=
  (name, fun
    | [.int (.ofNat b), .bytes x] => onState b x fun S => toBitString (f (toStateArray S))
    | _ => none)

instance (b nr) : Decidable (PermittedPermutation b nr) := by unfold PermittedPermutation; infer_instance

def ops : List Op :=
  hash "SHA3-224" SHA3_224 (fun max => if h : _ then some (SHA3_224.bytes max h) else none) ++
  hash "SHA3-256" SHA3_256 (fun max => if h : _ then some (SHA3_256.bytes max h) else none) ++
  hash "SHA3-384" SHA3_384 (fun max => if h : _ then some (SHA3_384.bytes max h) else none) ++
  hash "SHA3-512" SHA3_512 (fun max => if h : _ then some (SHA3_512.bytes max h) else none) ++
  xof "SHAKE128" SHAKE128 ++ xof "SHAKE256" SHAKE256 ++
  xof "RawSHAKE128" RawSHAKE128 ++ xof "RawSHAKE256" RawSHAKE256 ++
  xof "Alternate-SHAKE128" Alternate.SHAKE128 ++ xof "Alternate-SHAKE256" Alternate.SHAKE256 ++ [
  step "theta" θ, step "rho" ρ, step "pi" π, step "chi" χ,
  ("iota", fun
    | [.int (.ofNat b), .bytes x, .int ir] => onState b x fun S => toBitString (ι (toStateArray S) ir)
    | _ => none),
  ("KECCAK-p", fun
    | [.int (.ofNat b), .int (.ofNat nr), .bytes x] => onState b x (KECCAK_p b nr)
    | _ => none),
  ("KECCAK-f", fun
    | [.int (.ofNat b), .bytes x] => onState b x (KECCAK_f b)
    | _ => none),
  ("KECCAK", fun
    | [.int (.ofNat c), .bytes x, .int (.ofNat n), .int (.ofNat d)] =>
      if h : _ then do output (KECCAK c (← message x n) d h) else some [.fail]
    | [.int (.ofNat r), .int (.ofNat c), .bytes x, .int (.ofNat n), .int (.ofNat d)] =>
      if hb : _ then have : Width (r + c) := ⟨hb⟩
        if h : _ then do output (KECCAK_family r c (← message x n) d h) else some [.fail]
      else some [.fail]
    | _ => none),
  -- SPONGE[KECCAK-p[1600, nr], pad10*1, r]
  ("SPONGE", fun
    | [.int (.ofNat nr), .int (.ofNat r), .bytes x, .int (.ofNat n), .int (.ofNat d)] =>
      if h : _ then do output (SPONGE (KECCAK_p 1600 nr) pad10s1 r (← message x n) d h) else some [.fail]
    | _ => none),
  ("rc", fun | [.int t] => some [.bits [rc t]] | _ => none),
  ("pad10*1", fun | [.int (.ofNat (x + 1)), .int (.ofNat m)] => some [.bits (pad10s1 (x + 1) m)] | _ => none),
  ("Trunc", fun | [.int (.ofNat s), .bits X] => some [if h : _ then .bits (Trunc s X h) else .fail] | _ => none),
  ("h2b", fun
    | [.bytes x, .int (.ofNat n)] => some [if h : _ then .bits (h2b (digits x) n h) else .fail]
    | [.bytes x] => some [.bits (h2b (digits x) (hn := by omega))]
    | _ => none),
  ("B", fun | [] => some ([SHA3_224.B, SHA3_256.B, SHA3_384.B, SHA3_512.B].map fun n : Nat => .int n) | _ => none),
  ("b2h", fun | [.bits S] => some (output S) | _ => none),
  ("digestLengths", fun | [] => some (digestLengths.map fun n : Nat => .int n) | _ => none),
  ("approvedHashes", fun
    | [.bits M] => some (approvedHashes.flatMap fun ⟨d, H⟩ => .int d :: output (H M))
    | _ => none),
  ("approvedXOFs", fun
    | [.bits M, .int (.ofNat d)] => some (approvedXOFs.flatMap fun f => output (f M d))
    | _ => none),
  ("PermittedPermutation", fun
    | [.int (.ofNat b), .int (.ofNat nr)] => some [.bits [PermittedPermutation b nr]]
    | _ => none),
  -- The characters in ASCII.
  ("Digit-char", fun | [] => some [.bytes ((List.finRange 16).map fun d => .ofNat 8 (Digit.char d).toNat)] | _ => none)]

end Run.Fips202
