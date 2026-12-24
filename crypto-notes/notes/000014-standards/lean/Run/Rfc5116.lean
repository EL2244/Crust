import Run.Basic
import Standards.Rfc5116

/-! An algorithm is given by its number in the registry. -/
namespace Run.Rfc5116
open Standards Standards.Rfc5116

def result : Option Bytes → List Value
  | some x => [.bytes x]
  | none => [.fail]

/-- The operations on the algorithms that `find` gives by number, for this document and those that add to it. -/
def aead (find : Nat → Option AEAD) : List Op := [
  -- K_LEN, P_MAX, A_MAX, N_MIN, N_MAX, C_MAX and the length of the ciphertext for a plaintext of p octets.
  ("aead-parameters", fun
    | [.int (.ofNat id), .int (.ofNat p)] =>
      match find id with
      | some X => some ([X.K_LEN, X.P_MAX, X.A_MAX, X.N_MIN, X.N_MAX, X.C_MAX, X.C_LEN p].map fun n : Nat => .int n)
      | none => some [.fail]
    | _ => none),
  ("aead-encrypt", fun
    | [.int (.ofNat id), .bytes K, .bytes N, .bytes P, .bytes A] => do
      let X ← find id
      some (result ((·.toList) <$> X.tryEncrypt (← vector? _ K) N P A))
    | _ => none),
  ("aead-decrypt", fun
    | [.int (.ofNat id), .bytes K, .bytes N, .bytes A, .bytes C] => do
      let X ← find id
      some (result (X.tryDecrypt (← vector? _ K) N A C))
    | _ => none)]

/-- An algorithm with small limits, for the checks of lengths: the ciphertext is the plaintext and one zero octet. -/
def small : AEAD where
  K_LEN := 1
  P_MAX := 2
  A_MAX := 4
  N_MIN := 6
  N_MAX := 8
  C_MAX := 3
  C_LEN p := p + 1
  encrypt _ _ P _ _ := (first P.length P).push 0
  decrypt _ _ _ C _ := some C.dropLast

/-- The same algorithm with other limits. -/
def limited (p a n m : Nat) (h : 0 < p ∧ 0 < a ∧ n ≤ m) : AEAD where
  K_LEN := 1
  P_MAX := p
  A_MAX := a
  N_MIN := n
  N_MAX := m
  C_MAX := p + 1
  C_LEN p := p + 1
  encrypt _ _ P _ _ := (first P.length P).push 0
  decrypt _ _ _ C _ := some C.dropLast
  sizes := by omega
  eq_C_MAX := ⟨p, by omega⟩

instance (x) : Decidable (PermittedNonces x) := by unfold PermittedNonces; infer_instance
instance (X : AEAD) : Decidable X.Recommended := by unfold AEAD.Recommended; infer_instance
instance (n) : Decidable (RecommendedLength n) := by unfold RecommendedLength; infer_instance
instance {C} (x) : Decidable (PermittedCounters (C := C) x) := by unfold PermittedCounters; infer_instance
instance {C} (x) : Decidable (RecommendedCounters (C := C) x) := by unfold RecommendedCounters; infer_instance
instance {F} (x) : Decidable (PermittedFixed (F := F) x) := by unfold PermittedFixed; infer_instance
instance (n) : Decidable (PrivateUse n) := by unfold PrivateUse; infer_instance
instance (C x) : Decidable (RecommendedPosition C x) := by unfold RecommendedPosition; infer_instance
instance (s) [∀ F C, Decidable (s F C)] : Decidable (RecommendedSupport s) := by
  unfold RecommendedSupport; infer_instance
instance {I} (x) : Decidable (PermittedCommon (I := I) x) := by unfold PermittedCommon; infer_instance
instance {n} (A) : Decidable (PermittedAD (α := Fin n) A) := by unfold PermittedAD; infer_instance
instance (s n) : Decidable (PermittedEntry s n) := by unfold PermittedEntry; infer_instance
instance (a) [DecidablePred a] (n) : Decidable (RecommendedNumber a n) := by
  unfold RecommendedNumber; dsimp only; infer_instance
instance {n} (P A) : Decidable (PermittedPlaintext (α := Fin n) P A) := by unfold PermittedPlaintext; infer_instance
instance (X : AEAD) : Decidable X.RecommendedStateful := by unfold AEAD.RecommendedStateful; infer_instance
instance (u x) : Decidable (PermittedEmpty u x) := by unfold PermittedEmpty; infer_instance
instance (s x) : Decidable (RecommendedCheckpoint s x) := by unfold RecommendedCheckpoint; infer_instance

def naturals (x : List Value) : Option (List Nat) := x.mapM fun | .int (.ofNat n) => some n | _ => none

def ops : List Op := Basic.ops ++ aead (fun id => if id = 32768 then small else registry id) ++ [
  ("aead-nonces", fun nonces => do
    some [.bits [PermittedNonces (← nonces.mapM fun | .bytes N => some N | _ => none)]]),
  ("aead-recommended", fun
    | [.int (.ofNat p), .int (.ofNat a), .int (.ofNat n), .int (.ofNat m)] =>
      if h : _ then some [.bits [(limited p a n m h).Recommended]] else none
    | _ => none),
  ("aead-nonce-length", fun | [.int (.ofNat n)] => some [.bits [RecommendedLength n]] | _ => none),
  -- Counters of two octets, by the requirement and by the recommendation.
  ("aead-counters", fun x => do
    let x ← x.mapM fun | .int (.ofNat c) => if h : _ then some (BitVec.ofNatLT (w := 16) c h) else none | _ => none
    some [.bits [PermittedCounters (C := 2) x, RecommendedCounters (C := 2) x]]),
  ("aead-fixed", fun x => do some [.bits [PermittedFixed (← x.mapM fun | .bytes F => vector? 2 F | _ => none)]]),
  ("aead-private", fun | [.int (.ofNat n)] => some [.bits [PrivateUse n]] | _ => none),
  ("aead-position", fun | .int (.ofNat C) :: x => do some [.bits [RecommendedPosition C (← naturals x)]] | _ => none),
  -- An implementation that supports one pair of lengths.
  ("aead-support", fun
    | [.int (.ofNat F), .int (.ofNat C)] => some [.bits [RecommendedSupport fun f c => f = F ∧ c = C]]
    | _ => none),
  ("aead-common", fun x => do some [.bits [PermittedCommon (← x.mapM fun | .bytes F => vector? 2 F | _ => none)]]),
  -- The AD input for each value of the data elements.
  ("aead-ad", fun x => do
    let x ← x.mapM fun | .bytes A => some A | _ => none
    some [.bits [PermittedAD fun i : Fin x.length => x[i]]]),
  -- The plaintext and the AD input for each of two values.
  ("aead-plaintext", fun
    | [.bytes P, .bytes A, .bytes P', .bytes A'] =>
      some [.bits [PermittedPlaintext (fun i : Fin 2 => #v[P, P'][i]) fun i => #v[A, A'][i]]]
    | _ => none),
  ("aead-entry", fun
    | [.bytes name, .int (.ofNat n)] => some [.bits [PermittedEntry (.ofList (name.map (Char.ofNat ·.toNat))) n]]
    | _ => none),
  -- A number, then those that are assigned, and the same where all below a bound are assigned.
  ("aead-number", fun
    | .int (.ofNat n) :: x => do let x ← naturals x; some [.bits [RecommendedNumber (· ∈ x) n]]
    | _ => none),
  ("aead-number-below", fun
    | [.int (.ofNat n), .int (.ofNat bound)] => some [.bits [RecommendedNumber (· < bound) n]]
    | _ => none),
  ("aead-stateful", fun
    | [.int (.ofNat p), .int (.ofNat a), .int (.ofNat n), .int (.ofNat m)] =>
      if h : _ then some [.bits [(limited p a n m h).RecommendedStateful]] else none
    | _ => none),
  -- An application that cannot make nonces unique, and one that can.
  ("aead-empty", fun x => do
    let x ← x.mapM fun | .bytes N => some N | _ => none
    some [.bits [PermittedEmpty false x, PermittedEmpty true x]]),
  ("aead-checkpoint", fun
    | .int (.ofNat stored) :: x => do some [.bits [RecommendedCheckpoint stored (← naturals x)]]
    | _ => none),
  ("aead-esp", fun
    | [.int (.ofNat id), .bytes K, .bytes SPI, .bytes number, .bytes salt, .bytes IV, .bytes rest, .bytes TFC,
        .bytes padding, .bytes length, .bytes next] => do
      let X ← registry id
      some (result (ESP X (← vector? _ K) SPI number salt IV rest TFC padding length next))
    | _ => none),
  ("aead-nonce", fun
    | [.bytes fixed, .int (.ofNat C), .int (.ofNat counter)] => do
      if h : _ then some [.bytes (nonce (← vector? fixed.length fixed) (C := C) (.ofNatLT counter h))] else none
    | _ => none),
  -- The explicit part and the nonce.
  ("aead-implicit", fun
    | [.bytes common, .bytes distinct, .int (.ofNat C), .int (.ofNat counter)] => do
      if h : _ then
        let e := explicit (← vector? distinct.length distinct) (C := C) (.ofNatLT counter h)
        some [.bytes e, .bytes (reconstruct (← vector? common.length common) e)]
      else none
    | _ => none),
  ("aead-lengthsGCM", fun
    | [.int (.ofNat n)] => some [.bits [lengthsGCM.P n, lengthsGCM.A n, lengthsGCM.IV n]]
    | _ => none),
  -- GCM and CCM on octets with AES-192, and CCM with other parameters.
  ("aead-gcm-192", fun
    | [.bytes K, .bytes N, .bytes P, .bytes A] => do
      let K ← vector? 24 K
      if h : _ then
        let C := encryptGCM (Fips197.AES_192 · K) N P A h
        some (.bytes C :: result (decryptGCM (Fips197.AES_192 · K) N A C))
      else some [.fail]
    | _ => none),
  ("aead-ccm-192-8-2", fun
    | [.bytes K, .bytes N, .bytes P, .bytes A] => do
      let K ← vector? 24 K
      have : Sp80038c.Parameters 8 2 := ⟨by decide, by decide⟩
      if h : _ then
        let C := encryptCCM (Fips197.AES_192 · K) 8 2 N P A h
        some (.bytes C :: result (decryptCCM (Fips197.AES_192 · K) 8 2 N A C))
      else some [.fail]
    | _ => none)]

end Run.Rfc5116
