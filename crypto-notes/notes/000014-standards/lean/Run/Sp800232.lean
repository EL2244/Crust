import Run.Value
import Standards.Sp800232
import Standards.Sp800232.Requirements

/-! A string of `n` bits is given as `x n`, where `x` holds at least `n` bits in the order of Appendix A. A result
is extended with zeros to whole bytes. -/
namespace Run.Sp800232
open Standards Standards.Sp800232

def input (x : Bytes) (n : Nat) : Option Bits :=
  if h : n ≤ 8 * x.length then some (first n (bitsOfBytesLsb x)) else none

def exactly (n : Nat) (x : Bytes) : Option (Vector Bool n) := vector? n (bitsOfBytesLsb x)

def output (X : Bits) : Value :=
  .bytes (bytesOfBitsLsb (first (8 * ceilDiv X.length 8) (X ++ zeros 7) (by simp [ceilDiv]; omega)))

instance (lam : Nat) : Decidable (TagLength lam) := decidable_of_iff _ ⟨TagLength.mk, fun h => h.bounds⟩
instance (c r) : Decidable (RecommendedMasking c r) := by unfold RecommendedMasking; infer_instance
instance (a n) : Decidable (PermittedGenerator a n) := by unfold PermittedGenerator; infer_instance
instance (K x) : Decidable (PermittedKey K x) := by unfold PermittedKey; infer_instance
instance (x) : Decidable (PermittedNonces x) := by unfold PermittedNonces; infer_instance
instance (a l) [TagLength l] : Decidable (PermittedTruncation a l) := by unfold PermittedTruncation; infer_instance
instance (x) : Decidable (PermittedTagLengths x) := by unfold PermittedTagLengths; infer_instance
instance (l n) : Decidable (PermittedFailures l n) := by unfold PermittedFailures; infer_instance
instance (a l) [TagLength l] (n) : Decidable (RecommendedFailures a l n) := by
  unfold RecommendedFailures; infer_instance
instance (n) : Decidable (PermittedData n) := by unfold PermittedData; infer_instance
instance (n) : Decidable (PermittedUse n) := by unfold PermittedUse; infer_instance
instance (a l) [TagLength l] (n) : Decidable (RecommendedUse a l n) := by unfold RecommendedUse; infer_instance
instance (x) : Decidable (Table7.Assumed x) := by unfold Table7.Assumed; infer_instance
instance (x) : Decidable (Table8.Assumed x) := by unfold Table8.Assumed; infer_instance
instance (x) : Decidable (PermittedCalls x) := by unfold PermittedCalls; infer_instance
instance (f r) : Decidable (PermittedRole f r) := by cases r <;> unfold PermittedRole <;> infer_instance

/-- The algorithms, numbered as in 1. -/
def algorithm : Int → Option Algorithm
  | 1 => some .AEAD128 | 2 => some .Hash256 | 3 => some .XOF128 | 4 => some .CXOF128 | _ => none

/-- An operation on the five words, given as integers. -/
def onWords (f : Words → Words) (S : List Value) : Option (List Value) := do
  let S ← vector? 5 (← S.mapM fun | .int (.ofNat x) => some (BitVec.ofNat 64 x) | _ => none)
  some ((f S).toList.map fun x => .int x.toNat)

/-- Encryption and decryption under keys of `k` bits. -/
def aead (k : Nat) (enc dec : String)
    (E : Vector Bool k → Vector Bool 128 → Bits → (P : Bits) → Vector Bool P.length × Vector Bool 128)
    (D : {lam : Nat} → [TagLength lam] → Vector Bool k → Vector Bool 128 → Bits → (C : Bits) → Vector Bool lam →
      Option (Vector Bool C.length)) : List Op := [
  (enc, fun
    | [.bytes K, .bytes N, .bytes A, .int (.ofNat a), .bytes P, .int (.ofNat p), .int (.ofNat lam)] => do
      let P ← input P p
      let (C, T) := E (← exactly k K) (← exactly 128 N) (← input A a) P
      if _ : TagLength lam then some [output C, output (truncate lam T)] else some [.fail]
    | _ => none),
  (dec, fun
    | [.bytes K, .bytes N, .bytes A, .int (.ofNat a), .bytes C, .int (.ofNat c), .bytes T, .int (.ofNat lam)] => do
      let C ← input C c
      if _ : TagLength lam then
        match D (← exactly k K) (← exactly 128 N) (← input A a) C (← vector? lam (← input T lam)) with
        | some P => some [output P]
        | none => some [.fail]
      else some [.fail]
    | _ => none)]

/-- Strings are absorbed, and then lengths are squeezed. -/
def stream (ctx : Absorbing) : List Value → Option (List Value)
  | .bits str :: rest => stream (Ascon_XOF128.Absorb ctx str) rest
  | Ls => Prod.snd <$> Ls.foldlM (init := ((ctx : Squeezing), ([] : List Value))) fun
    | (ctx, outs), .int (.ofNat L) =>
      if h : _ then let (ctx, out) := Ascon_XOF128.Squeeze ctx L h; some (ctx, outs ++ [Value.bits out])
      else some (ctx, outs ++ [Value.fail])
    | _, _ => none

/-- Invocations, each given by three strings. -/
def calls : List Value → Option (List (Vector Bool 128 × Bits × Bits))
  | .bytes N :: .bits A :: .bits X :: rest => do some ((← exactly 128 N, A, X) :: (← calls rest))
  | [] => some []
  | _ => none

/-- Pairs, where `N k r` stands for the nonce `N` with `0^a` for each `a < k`, each pair `r` times. -/
def pairs : List Value → Option (List (Vector Bool 128 × Bits))
  | .bytes N :: .int (.ofNat k) :: .int (.ofNat r) :: rest => do
    let N ← exactly 128 N
    some (((List.range k).flatMap fun a => .replicate r (N, zeros a)) ++ (← pairs rest))
  | [] => some []
  | _ => none

def ops : List Op :=
  aead 128 "Ascon-AEAD128.enc" "Ascon-AEAD128.dec" Ascon_AEAD128.enc Ascon_AEAD128.dec ++
  aead 256 "ascon-E" "ascon-D" E D ++
  aead 128 "ascon-steps-enc" "ascon-steps-dec" Steps.enc
    (fun K N A C T => do Steps.dec K N A C (← vector? 128 T)) ++ [
  ("Ascon-Hash256", fun
    | [.bytes M, .int (.ofNat n)] => do some [output (Ascon_Hash256 (← input M n))]
    | _ => none),
  ("Ascon-XOF128", fun
    | [.bytes M, .int (.ofNat n), .int (.ofNat L)] => do
      if h : _ then some [output (Ascon_XOF128 (← input M n) L h)] else some [.fail]
    | _ => none),
  ("Ascon-CXOF128", fun
    | [.bytes M, .int (.ofNat n), .int (.ofNat L), .bytes Z, .int (.ofNat z)] => do
      let Z ← input Z z
      if h : _ then some [output (Ascon_CXOF128 (← input M n) L Z h)] else some [.fail]
    | _ => none),
  ("ascon-steps-Hash256", fun
    | [.bytes M, .int (.ofNat n)] => do some [output (Steps.Ascon_Hash256 (← input M n))]
    | _ => none),
  ("ascon-steps-XOF128", fun
    | [.bytes M, .int (.ofNat n), .int (.ofNat L)] => do
      if h : _ then some [output (Steps.Ascon_XOF128 (← input M n) L h)] else some [.fail]
    | _ => none),
  ("ascon-steps-CXOF128", fun
    | [.bytes M, .int (.ofNat n), .int (.ofNat L), .bytes Z, .int (.ofNat z)] => do
      let Z ← input Z z
      if h : _ then some [output (Steps.Ascon_CXOF128 (← input M n) L Z h)] else some [.fail]
    | _ => none),
  ("ascon-stream", stream Ascon_XOF128.Init),
  ("ascon-slice", fun
    | [.bits X, .int (.ofNat i), .int j] =>
      if h : j < X.length then some [.bits (slice X i j ⟨rfl, h⟩)] else some [.fail]
    | _ => none),
  ("ascon-assign", fun
    | [.bits X, .int (.ofNat i), .int j, .bits Y] =>
      if h : _ then some [.bits (assign (first X.length X) i j (first Y.length Y) h)] else some [.fail]
    | _ => none),
  ("int64", fun | [.int (.ofNat x)] => if h : _ then some [.bits (int64 x h)] else some [.fail] | _ => none),
  ("ascon-parse", fun
    | [.bits X, .int (.ofNat (r + 1))] =>
      let (blocks, X') := parse X (r + 1)
      some (blocks.toList.map (.bits ·) ++ [.bits X'])
    | _ => none),
  ("ascon-pad", fun | [.bits X, .int (.ofNat (r + 1))] => some [.bits (pad X (r + 1) rfl)] | _ => none),
  ("ascon-words", fun | [.bytes S] => do some ((words (← exactly 320 S)).toList.map fun x => .int x.toNat) | _ => none),
  ("ascon-c", fun
    | [.int (.ofNat rnd)] =>
      if h : _ then some ((List.finRange rnd).map fun i => .int (c rnd i h).toNat) else some [.fail]
    | _ => none),
  ("ascon-pC", fun | .int (.ofNat cᵢ) :: S => onWords (p_C (.ofNat 64 cᵢ)) S | _ => none),
  ("ascon-SBOX", fun | [.bits x] => do some [.bits (SBOX (← vector? 5 x))] | _ => none),
  ("ascon-Table6", fun | [.bits x] => do some [.bits (Table6.SBOX (← vector? 5 x))] | _ => none),
  ("ascon-pS", onWords p_S),
  ("ascon-pL", onWords p_L),
  ("ascon-p", fun | .int (.ofNat cᵢ) :: S => onWords (p (.ofNat 64 cᵢ)) S | _ => none),
  ("Ascon-p", fun
    | .int (.ofNat rnd) :: S =>
      if h : _ then onWords (fun S => words (Ascon_p rnd (state S) h)) S else some [.fail]
    | _ => none),
  ("ascon-capacity", fun | [.int (.ofNat r)] => if h : _ then some [.int (capacity r h)] else some [.fail] | _ => none),
  ("ascon-rate", fun | [.int f] => do some [.int (rate (← algorithm f))] | _ => none),
  ("ascon-masking", fun | [.bits [c, r]] => some [.bits [RecommendedMasking c r]] | _ => none),
  ("ascon-generator", fun | [.bits [a], .int (.ofNat n)] => some [.bits [PermittedGenerator a n]] | _ => none),
  ("ascon-key", fun
    | .bytes K :: x => do
      some [.bits [PermittedKey (← exactly 128 K) (← x.mapM fun | .bytes X => some (bitsOfBytesLsb X) | _ => none)]]
    | _ => none),
  ("ascon-TagLength", fun | [.int (.ofNat lam)] => some [.bits [TagLength lam]] | _ => none),
  ("ascon-nonces", fun x => do some [.bits [PermittedNonces (← x.mapM fun | .bytes N => exactly 128 N | _ => none)]]),
  -- Without and after an analysis.
  ("ascon-truncation", fun
    | [.int (.ofNat lam)] =>
      if _ : TagLength lam then some [.bits [PermittedTruncation false lam, PermittedTruncation true lam]] else none
    | _ => none),
  ("ascon-tag-lengths", fun x => do some [.bits [PermittedTagLengths (← x.mapM fun | .int (.ofNat n) => some n | _ => none)]]),
  -- The requirement of R5, then the recommendations of R5 and of R7, each without and after an analysis.
  ("ascon-failures", fun
    | [.int (.ofNat lam), .int (.ofNat n)] =>
      if _ : TagLength lam then
        some [.bits [PermittedFailures lam n], .bits [RecommendedFailures false lam n, RecommendedFailures true lam n],
          .bits [RecommendedUse false lam n, RecommendedUse true lam n]]
      else none
    | _ => none),
  -- R6 and R7.
  ("ascon-processed", fun x => do some [.int (processed (← calls x))]),
  ("ascon-data", fun | [.int (.ofNat n)] => some [.bits [PermittedData n, PermittedUse n]] | _ => none),
  -- Table 7, then Table 8.
  ("ascon-pairs", fun x => do let x ← pairs x; some [.bits [Table7.Assumed x, Table8.Assumed x]]),
  -- Init, Absorb and Squeeze are 0, 1 and 2.
  ("ascon-calls", fun x => do
    some [.bits [PermittedCalls (← x.mapM fun
      | .int 0 => some .Init | .int 1 => some .Absorb | .int 2 => some .Squeeze | _ => none)]]),
  ("ascon-role", fun
    | [.int f] => do
      let f ← algorithm f
      some [.bits [PermittedRole f .hashFunction, PermittedRole f .XOF, PermittedRole f .withinHMAC]]
    | _ => none),
  ("ascon-Table13", fun
    | [.int f] => do
      let (v, a, b, t, r8) := Table13 (← algorithm f)
      some [.int v.toNat, .int a.toNat, .int b.toNat, .int t.toNat, .int r8.toNat,
        .int (word (initialValue v a b t r8)).toNat]
    | _ => none),
  ("ascon-initialValue", fun
    | [.int (.ofNat v), .int (.ofNat a), .int (.ofNat b), .int (.ofNat t), .int (.ofNat r8)] =>
      some [.int (word (initialValue (.ofNat 8 v) (.ofNat 4 a) (.ofNat 4 b) (.ofNat 16 t) (.ofNat 8 r8))).toNat]
    | _ => none)]

end Run.Sp800232
