import Run.Rfc5116
import Standards.Fips180.Fast
import Standards.Rfc10032

/-! A variant is given by the length of its key in bits and its degree, which is 0 for AEGIS-128L and AEGIS-256.
A string is given as bytes or as bits, and a result of whole bytes is shown as bytes. -/
namespace Run.Rfc10032
open Standards Standards.Rfc10032

def bits? : Value → Option Bits
  | .bytes x => some (bitsOfBytesMsb x)
  | .bits x => some x
  | _ => none

def sized? (n : Nat) (x : Value) : Option (Vector Bool n) := do vector? n (← bits? x)

def value (x : Bits) : Value :=
  match vector? (8 * (x.length / 8)) x with
  | some v => .bytes (bytesOfBitsMsb v)
  | none => .bits x

def withDegree (D : Nat) (f : [Degree D] → Option (List Value)) : Option (List Value) :=
  if h : _ then @f ⟨h⟩ else some [.fail]

def withTag (t : Nat) (f : [TagLength t] → Option (List Value)) : Option (List Value) :=
  if h : _ then @f ⟨h⟩ else some [.fail]

/-- A variant with the blocks of its state, in the order of Appendix A, and its MAC with the intermediate tags. -/
structure Case where
  X : Variant
  blocks : X.State → List Block
  update : List Value → Option X.State
  mac : (t : Nat) → [TagLength t] → (data : Bits) → (key nonce : Vector Bool (8 * X.K_LEN)) → data.length ≤ 8 * A_MAX →
    Vector Bool t
  tags : (t : Nat) → [TagLength t] → X.State → (len : Nat) → len < 2 ^ 64 → Bits

def state? (n : Nat) (x : List Value) : Option (Vector Block n) := do vector? n (← x.mapM (sized? 128))

def lanes {n D : Nat} (V : Vector (Vector Block n) D) : List Block :=
  (List.finRange n).flatMap fun j => (List.finRange D).map fun i => V[i][j]

def lanes? (n D : Nat) (x : List Value) : Option (Vector (Vector Block n) D) := do
  let S ← state? (n * D) x
  some (.ofFn fun i => .ofFn fun j => S[j.val * D + i.val]'(by
    have := Nat.mul_le_mul_right D j.isLt; rw [Nat.succ_mul] at this; omega))

def withCase (k D : Nat) (f : Case → Option (List Value)) : Option (List Value) :=
  match k, D with
  | 128, 0 => f ⟨AEGIS128L, (·.toList), fun
      | M0 :: M1 :: S => do some (AEGIS128L.Update (← state? 8 S) (← sized? _ M0) (← sized? _ M1))
      | _ => none, @AEGISMAC128L.Mac, fun _ _ _ _ _ => []⟩
  | 256, 0 => f ⟨AEGIS256, (·.toList), fun
      | M :: S => do some (AEGIS256.Update (← state? 6 S) (← sized? _ M))
      | _ => none, @AEGISMAC256.Mac, fun _ _ _ _ _ => []⟩
  | 128, D => withDegree D (f ⟨AEGIS128X D, lanes, fun
      | M0 :: M1 :: V => do some (AEGIS128X.Update (← lanes? 8 D V) (← sized? _ M0) (← sized? _ M1))
      | _ => none, fun t _ => @AEGISMAC128X.Mac t _ D _,
      fun t _ V len h => (AEGISMAC128X.finalizeInstances t V len h).2⟩)
  | 256, D => withDegree D (f ⟨AEGIS256X D, lanes, fun
      | M :: V => do some (AEGIS256X.Update (← lanes? 6 D V) (← sized? _ M))
      | _ => none, fun t _ => @AEGISMAC256X.Mac t _ D _,
      fun t _ V len h => (AEGISMAC256X.finalizeInstances t V len h).2⟩)
  | _, _ => none

/-- The number in the registry stands for a tag of 128 bits, and 100 more for one of 256 bits. The numbers from 200
are the constructions of 9.1.2. -/
def find : Nat → Option Rfc5116.AEAD
  | 200 => AEGIS128L.hashedAD 128 Fips180.SHA256.bytes
  | 201 => AEGIS256X2.hashedAD 256 Fips180.SHA512.bytes
  | 202 => AEGIS128L.derivedKey 128 Fips180.SHA256.bytes
  | 203 => AEGIS256X2.derivedKey 256 Fips180.SHA1.bytes
  | id => if id < 100 then registry 128 id else registry 256 (id - 100)

instance (X : Variant) (x) : Decidable (X.PermittedNonces x) := by unfold Variant.PermittedNonces; infer_instance
instance (D) : Decidable (RecommendedDegree D) := by unfold RecommendedDegree; infer_instance
instance (c x) : Decidable (RecommendedChoice c x) := by unfold RecommendedChoice; infer_instance
instance (X : Variant) (q) : Decidable (X.RecommendedMessages q) := by
  unfold Variant.RecommendedMessages; infer_instance
instance (H) : Decidable (PermittedHash H) := by unfold PermittedHash; infer_instance

def ops : List Op := Rfc5116.aead find ++ [
  ("aegis-nonces", fun x => do some [.bits [AEGIS128L.PermittedNonces (← x.mapM (sized? _))]]),
  ("aegis-degree", fun | [.int (.ofNat D)] => some [.bits [RecommendedDegree D]] | _ => none),
  ("aegis-choice", fun
    | .int (.ofNat c) :: x => do
      some [.bits [RecommendedChoice c (← x.mapM fun | .int (.ofNat id) => some id | _ => none)]]
    | _ => none),
  ("aegis-messages", fun
    | [.int (.ofNat k), .int (.ofNat D), .int (.ofNat q)] => withCase k D fun c =>
      some [.bits [c.X.RecommendedMessages q]]
    | _ => none),
  -- A hash function with outputs of `L` bytes.
  ("aegis-hash", fun
    | [.int (.ofNat L)] =>
      if h : _ then some [.bits [PermittedHash ⟨64, L, 1000, fun _ _ => .replicate L 0, h⟩]] else none
    | _ => none),
  ("aegis-LE64", fun
    | [.int (.ofNat x)] => some [if h : _ then value (LE64 x h) else .fail]
    | _ => none),
  ("aegis-Byte", fun
    | [.int (.ofNat x)] => some [if h : _ then .bits (Rfc10032.Byte x h) else .fail]
    | _ => none),
  ("aegis-and", fun
    | [.bits x, .bits y] => do some [.bits ((← vector? x.length x) &&& (← vector? x.length y)).toList]
    | _ => none),
  ("aegis-ZeroPad", fun
    | [.bits x, .int (.ofNat (n + 1))] => some [.bits (ZeroPad x (n + 1))]
    | _ => none),
  ("aegis-Truncate", fun
    | [.bits x, .int (.ofNat n)] => some [if h : _ then .bits (Truncate x n h) else .fail]
    | _ => none),
  ("aegis-Split", fun
    | [.bits x, .int (.ofNat n)] => some ((Split x n).toList.map (.bits ·.toList))
    | _ => none),
  ("aegis-Tail", fun
    | [.bits x, .int (.ofNat n)] => some [if h : _ then .bits (Tail x n h) else .fail]
    | _ => none),
  ("aegis-CtEq", fun
    | [.bits x, .bits y] => do some [.bits [CtEq (← vector? x.length x) (← vector? x.length y)]]
    | _ => none),
  ("aegis-AESRound", fun
    | [x, rk] => do some [value (AESRound (← sized? _ x) (← sized? _ rk))]
    | _ => none),
  ("aegis-constants", fun
    | [] => some [value C0, value C1]
    | _ => none),
  ("aegis-ctx", fun
    | [.int (.ofNat D)] => withDegree D (some ((List.finRange D).map (value <| ctx ·)))
    | _ => none),
  -- The rate and the size of the state in bits.
  ("aegis-sizes", fun
    | [.int (.ofNat k), .int (.ofNat D)] => withCase k D fun c =>
      some [.int c.X.R, .int (128 * (c.blocks (c.X.Init (zeros _) (zeros _))).length)]
    | _ => none),
  ("aegis-Update", fun
    | .int (.ofNat k) :: .int (.ofNat D) :: x => withCase k D fun c => do
      some ((c.blocks (← c.update x)).map (value ·.toList))
    | _ => none),
  ("aegis-Init", fun
    | [.int (.ofNat k), .int (.ofNat D), key, nonce] => withCase k D fun c => do
      some ((c.blocks (c.X.Init (← sized? _ key) (← sized? _ nonce))).map (value ·.toList))
    | _ => none),
  -- On the initial state: the output, and the state after it.
  ("aegis-DecPartial", fun
    | [.int (.ofNat k), .int (.ofNat D), key, nonce, cn] => withCase k D fun c => do
      let (S, cn) := (c.X.Init (← sized? _ key) (← sized? _ nonce), ← bits? cn)
      if h : _ then
        let (S, xn) := c.X.DecPartial S cn h
        some (value xn :: (c.blocks S).map fun b : Block => value b)
      else some [.fail]
    | _ => none),
  -- On the initial state, for lengths that no message in a file has.
  ("aegis-Finalize", fun
    | [.int (.ofNat k), .int (.ofNat D), .int (.ofNat t), key, nonce, .int (.ofNat a), .int (.ofNat m)] =>
      withCase k D fun c => withTag t do
        let S := c.X.Init (← sized? _ key) (← sized? _ nonce)
        some [if h : _ then value (c.X.Finalize S t a m h) else .fail]
    | _ => none),
  ("aegis-Encrypt", fun
    | [.int (.ofNat k), .int (.ofNat D), .int (.ofNat t), msg, ad, key, nonce] => withCase k D fun c => withTag t do
      let (msg, ad) := (← bits? msg, ← bits? ad)
      if h : _ then
        let (ct, tag) := c.X.Encrypt t msg ad (← sized? _ key) (← sized? _ nonce) h
        some [value ct, value tag]
      else none
    | _ => none),
  ("aegis-Decrypt", fun
    | [.int (.ofNat k), .int (.ofNat D), .int (.ofNat t), ct, tag, ad, key, nonce] => withCase k D fun c => withTag t do
      let (ct, ad) := (← bits? ct, ← bits? ad)
      if h : _ then
        some [match c.X.Decrypt t ct (← sized? _ tag) ad (← sized? _ key) (← sized? _ nonce) h with
          | some msg => value msg
          | none => .fail]
      else none
    | _ => none),
  ("aegis-Stream", fun
    | [.int (.ofNat k), .int (.ofNat D), .int (.ofNat len), key] => withCase k D fun c => do
      if h : _ then some [value (c.X.Stream len (← sized? _ key) (h := h))] else some [.fail]
    | [.int (.ofNat k), .int (.ofNat D), .int (.ofNat len), key, nonce] => withCase k D fun c => do
      if h : _ then some [value (c.X.Stream len (← sized? _ key) (← sized? _ nonce) h)] else some [.fail]
    | _ => none),
  ("aegis-Mac", fun
    | [.int (.ofNat k), .int (.ofNat D), .int (.ofNat t), data, key, nonce] => withCase k D fun c => withTag t do
      let data ← bits? data
      if h : _ then some [value (c.mac t data (← sized? _ key) (← sized? _ nonce) h)] else none
    | _ => none),
  ("aegis-tags", fun
    | [.int (.ofNat k), .int (.ofNat D), .int (.ofNat t), data, key, nonce] => withCase k D fun c => withTag t do
      let data ← bits? data
      let S := (Split (ZeroPad data c.X.R) c.X.R).foldl c.X.Absorb (c.X.Init (← sized? _ key) (← sized? _ nonce))
      if h : _ then some [value (c.tags t S data.length h)] else none
    | _ => none)]

end Run.Rfc10032
