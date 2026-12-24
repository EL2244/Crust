import Run.Modes
import Run.Rfc5116
import Standards.Rfc7253

/-! Strings may be given as bits or as bytes, and a result has the form of the last argument. The cipher is AES.
The unbounded lengths are 1000 and 2000 bytes. -/
namespace Run.Rfc7253
open Standards Standards.Rfc7253 Run.Modes

/-- Applies `f` to the parameters with this key and this length of tag. -/
def withKey (K : Value) (TAGLEN : Nat) (f : (G : Parameters) → Vector Bool G.KEYLEN → Option (List Value)) :
    Option (List Value) := do
  let K ← bits K
  if h : TAGLEN ≤ 128 then
    (vector? _ K >>= f (AES 4 TAGLEN)) <|> (vector? _ K >>= f (AES 6 TAGLEN)) <|> (vector? _ K >>= f (AES 8 TAGLEN))
  else some [.fail]

instance (n) : Decidable (RecommendedLength n) := by unfold RecommendedLength; infer_instance
instance (x) : Decidable (PermittedNonces x) := by unfold PermittedNonces; infer_instance
instance (n) : Decidable (RecommendedBlocks n) := by unfold RecommendedBlocks; infer_instance
instance (x) : Decidable (RecommendedTagLengths x) := by unfold RecommendedTagLengths; infer_instance
instance (x y) : Decidable (PermittedSpaces x y) := by unfold PermittedSpaces; infer_instance

def pairs : List Bits → Option (List (Bits × Bits))
  | [] => some []
  | A :: P :: rest => do some ((A, P) :: (← pairs rest))
  | _ => none

def ops : List Op := Basic.ops ++ Rfc5116.aead (registry 1000 2000) ++ [
  ("ocb-length", fun | [.int (.ofNat n)] => some [.bits [RecommendedLength n]] | _ => none),
  ("ocb-nonces", fun x => do some [.bits [PermittedNonces (← x.mapM bits)]]),
  -- A and P of each invocation in turn.
  ("ocb-total", fun x => do some [.int (totalBlocks (← pairs (← x.mapM bits)))]),
  ("ocb-blocks", fun | [.int (.ofNat n)] => some [.bits [RecommendedBlocks n]] | _ => none),
  ("ocb-tag-lengths", fun x => do some [.bits [RecommendedTagLengths (← x.mapM fun | .int (.ofNat n) => some n | _ => none)]]),
  -- The first `n` nonces are those of one party.
  ("ocb-spaces", fun
    | .int (.ofNat n) :: x => do let x ← x.mapM bits; some [.bits [PermittedSpaces (x.take n) (x.drop n)]]
    | _ => none),
  ("ocb-pair", fun
    | [K, .int (.ofNat t), c] => withKey K t fun G _ => do
      let C ← bits c
      if h : _ then some [← like c (pair G C h).1, ← like c (pair G C h).2] else some [.fail]
    | _ => none),
  ("ntz", fun | [.int (.ofNat n)] => if h : _ then some [.int (ntz n h)] else some [.fail] | _ => none),
  ("substring", fun
    | [.bits S, .int (.ofNat i), .int (.ofNat j), .int (.ofNat s)] =>
      if h : _ then some [.bits (substring S i j (s := s) h)] else some [.fail]
    | _ => none),
  ("str2num", fun | [.bits S] => some [.int (str2num S)] | _ => none),
  ("num2str", fun
    | [.int (.ofNat i), .int (.ofNat n)] => if h : _ then some [.bits (num2str i n h)] else some [.fail]
    | _ => none),
  ("double", fun | [S] => do some [← like S (double (← vector? 128 (← bits S)))] | _ => none),
  -- L_*, L_$ and L_i.
  ("ocb-keyDependent", fun
    | [K, .int (.ofNat i)] => withKey K 0 fun G K =>
      let (L_star, L_dollar, L) := keyDependent G K
      [L_star, L_dollar, L i].mapM (like (.bytes []) ·.toList)
    | _ => none),
  -- Nonce, bottom, Ktop, Stretch and Offset_0.
  ("ocb-nonceDependent", fun
    | [K, .int (.ofNat t), N] => withKey K t fun G K => do
      let N ← bits N
      if h : _ then
        let nonce := Nonce G N h
        let hex := like (.bytes [])
        some [← hex nonce, .int (bottom nonce), ← hex (Ktop G K nonce), ← hex (Stretch (Ktop G K nonce)),
          ← hex (Offset_0 G K N h)]
      else some [.fail]
    | _ => none),
  ("ocb-HASH", fun
    | [K, A] => withKey K 0 fun G K => do some [← like A (HASH G K (← bits A))]
    | _ => none),
  ("OCB-ENCRYPT", fun
    | [K, .int (.ofNat t), N, A, P] => withKey K t fun G K => do
      let N ← bits N
      if h : _ then some [← like P (OCB_ENCRYPT G K N (← bits A) (← bits P) h)] else some [.fail]
    | _ => none),
  ("OCB-DECRYPT", fun
    | [K, .int (.ofNat t), N, A, c] => withKey K t fun G K => do
      let (N, C) := (← bits N, ← bits c)
      if h : _ then
        match OCB_DECRYPT G K N (← bits A) C h with
        | some P => some [← like c P]
        | none => some [.fail]
      else some [.fail]
    | _ => none),
  -- The parameters are those of the first argument, which is the expected key.
  ("ocb-sample", fun
    | [k, .int (.ofNat t)] => withKey k t fun G _ => do
      if h : _ then some [← like k (sampleK G h), ← like k (sampleOutput G h)] else none
    | _ => none)]

end Run.Rfc7253
