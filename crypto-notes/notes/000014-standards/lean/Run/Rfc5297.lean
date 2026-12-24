import Run.Modes
import Run.Rfc5116
import Standards.Rfc5297

/-! Strings may be given as bits or as bytes, and a result has the form of the first string that is not a key.
The unlimited lengths are 1000 and 2000 octets. Where the text has a function in a figure and in pseudocode, an
operation runs both. -/
namespace Run.Rfc5297
open Standards Standards.Rfc5297 Standards.Rfc5297.Figures Run.Modes
open Standards.Fips197 (Combination)

/-- Applies `f` to a key of `w * Nk` bytes. -/
def withKey (w : Nat) (K : Value) (f : (Nk : Nat) → {Nr : Nat} → [Combination Nk Nr] → Vector Bool (8 * (w * Nk)) →
    Option (List Value)) : Option (List Value) := do
  let K ← bits K
  (vector? _ K >>= f 4) <|> (vector? _ K >>= f 6) <|> (vector? _ K >>= f 8)

def strings (S : List Value) : Option (Vector Bits S.length) := do vector? _ (← S.mapM bits)

def blockOf (x : Value) : Option (Vector Bool 128) := do vector? 128 (← bits x)

/-- One value if the two agree. -/
def both (form : Value) (x y : Option Bits) : Option (List Value) :=
  (if x = y then [x] else [x, y]).mapM fun | some x => like form x | none => some .fail

instance (n) : Decidable (PermittedLength32 n) := by unfold PermittedLength32; infer_instance
instance (n) : Decidable (PermittedLength64 n) := by unfold PermittedLength64; infer_instance
instance (r n) : Decidable (RecommendedNonce r n) := by unfold RecommendedNonce; infer_instance
instance (r n) : Decidable (RecommendedPool r n) := by unfold RecommendedPool; infer_instance
instance (n) : Decidable (PermittedLength128 n) := by unfold PermittedLength128; infer_instance
instance (n) : Decidable (RecommendedCMACInvocations n) := by unfold RecommendedCMACInvocations; infer_instance
instance (x) : Decidable (DistinctNonces x) := by unfold DistinctNonces; infer_instance
instance (n) : Decidable (RecommendedInvocations n) := by unfold RecommendedInvocations; infer_instance

def ops : List Op := Basic.ops ++ Rfc5116.aead (registry 1000 2000) ++ [
  ("siv-pad", fun | [x] => do let X ← bits x; if h : _ then some [← like x (pad X h)] else some [.fail] | _ => none),
  ("leftmost", fun
    | [.bits A, .int (.ofNat n)] => if h : _ then some [.bits (leftmost A n h)] else some [.fail]
    | _ => none),
  ("rightmost", fun
    | [.bits A, .int (.ofNat n)] => if h : _ then some [.bits (rightmost A n h)] else some [.fail]
    | _ => none),
  ("xorend", fun
    | [a, B] => do
      let (A, B) := (← bits a, ← bits B)
      if h : _ then some [← like a (xorend A (← vector? len(B) B) h)] else some [.fail]
    | _ => none),
  ("bitand", fun
    | [.bits A, .bits B] => do some [.bits (bitand (← vector? len(A) A) (← vector? len(A) B))]
    | _ => none),
  ("siv-constants", fun | [] => [zero, one, mask].mapM (like (.bytes []) ·.toList) | _ => none),
  ("dbl", fun | [S] => do some [← like S (dbl (← blockOf S))] | _ => none),
  ("siv-E", fun | [K, X] => withKey 4 K fun _ _ _ K => do some [← like X (E K (← blockOf X))] | _ => none),
  ("siv-CMAC", fun | [K, M] => withKey 4 K fun _ _ _ K => do some [← like M (AES_CMAC K (← bits M))] | _ => none),
  ("S2V", fun
    | K :: S => withKey 4 K fun _ _ _ K => do
      if h : _ then some [← like (.bytes []) (S2V K (← strings S) h)] else some [.fail]
    | _ => none),
  -- The figures, each on the last string and then the others.
  ("S2V-long", fun
    | K :: Sn :: S => withKey 4 K fun _ _ _ K => do
      let (Sn, S) := (← bits Sn, ← S.mapM bits)
      if h : _ then some [← like (.bytes []) (S2V_long K S Sn h)] else some [.fail]
    | _ => none),
  ("S2V-short", fun
    | K :: Sn :: S => withKey 4 K fun _ _ _ K => do
      let (Sn, S) := (← bits Sn, ← S.mapM bits)
      if h : _ then some [← like (.bytes []) (S2V_short K S Sn h)] else some [.fail]
    | _ => none),
  -- A nonce that is not random, and one that is.
  ("siv-nonce", fun | [.int (.ofNat n)] => some [.bits [RecommendedNonce false n, RecommendedNonce true n]] | _ => none),
  ("siv-pool", fun | [.int (.ofNat n)] => some [.bits [RecommendedPool false n, RecommendedPool true n]] | _ => none),
  ("siv-nonces", fun x => do some [.bits [DistinctNonces (← x.mapM bits)]]),
  ("siv-length128", fun | [.int (.ofNat n)] => some [.bits [PermittedLength128 n]] | _ => none),
  ("siv-cmac-invocations", fun | [.int (.ofNat n)] => some [.bits [RecommendedCMACInvocations n]] | _ => none),
  ("siv-invocations", fun | [.int (.ofNat n)] => some [.bits [RecommendedInvocations n]] | _ => none),
  ("siv-add", fun
    | [x, .int (.ofNat i)] => do let X ← blockOf x; [add X i, add32 X i, add64 X i].mapM (like x ·.toList)
    | _ => none),
  ("siv-length", fun | [.int (.ofNat n)] => some [.bits [PermittedLength32 n, PermittedLength64 n]] | _ => none),
  ("siv-clear", fun | [X] => do some [← like X (clear (← blockOf X))] | _ => none),
  ("siv-CTR", fun
    | [P, K, X] => withKey 4 K fun _ _ _ K => do some [← like P (CTR (← bits P) K (← blockOf X))]
    | _ => none),
  ("siv-CTR-narrow", fun
    | [p, K, X] => withKey 4 K fun _ _ _ K => do
      let (P, X) := (← bits p, ← blockOf X)
      if h : _ ∧ _ then [CTR32 P K X h.1, CTR64 P K X h.2].mapM (like p ·.toList) else some [.fail]
    | _ => none),
  -- The nonce comes before the other components.
  ("siv-nonceEncrypt", fun
    | K :: p :: N :: AD => withKey 8 K fun Nk _ _ K => do
      let (P, N, AD) := (← bits p, ← bits N, ← strings AD)
      if h : _ then some [← like p (nonceEncrypt (Nk := Nk) K P AD N h)] else some [.fail]
    | _ => none),
  ("siv-nonceDecrypt", fun
    | K :: z :: N :: AD => withKey 8 K fun Nk _ _ K => do
      let (Z, N, AD) := (← bits z, ← bits N, ← strings AD)
      match if h : _ then Vector.toList <$> nonceDecrypt (Nk := Nk) K Z AD N h else none with
      | some P => some [← like z P]
      | none => some [.fail]
    | _ => none),
  ("SIV-ENCRYPT", fun
    | K :: p :: AD => withKey 8 K fun Nk _ _ K => do
      let (P, AD) := (← bits p, ← strings AD)
      both p (if h : _ then some (SIV_ENCRYPT (Nk := Nk) K P AD h) else none)
        (if h : _ then some (SIV_encrypt (Nk := Nk) K P AD h) else none)
    | _ => none),
  ("SIV-DECRYPT", fun
    | K :: z :: AD => withKey 8 K fun Nk _ _ K => do
      let (Z, AD) := (← bits z, ← strings AD)
      both z (if h : _ then Vector.toList <$> SIV_DECRYPT (Nk := Nk) K Z AD h else none)
        (if h : _ then Vector.toList <$> SIV_decrypt (Nk := Nk) K Z AD h else none)
    | _ => none)]

end Run.Rfc5297
