import Run.Value
import Standards.Sp80090bSecond

/-!
A rational number is two integers. A sequence of samples is a string of bytes, and a test gives one bit for each
sample or window. A hash function is its place in `approved`, after 0 for the bitwise or 1 for the bytewise reading.
-/
namespace Run.Sp80090bSecond
open Standards Standards.Sp80090bSecond

def bits? : Value → Option Bits
  | .bits x => some x
  | .bytes x => some (bitsOfBytesMsb x)
  | _ => none

def out (x : Bits) : Value :=
  if h : x.length = 8 * (x.length / 8) then .bytes (bytesOfBitsMsb (first (8 * (x.length / 8)) x)) else .bits x

def rat (q : Rat) : List Value := [.int q.num, .int q.den]
def yes (p : Prop) [Decidable p] : Value := .bits [decide p]

def rats : List Value → Option (List Rat)
  | [] => some []
  | .int a :: .int b :: rest => (a / b :: ·) <$> rats rest
  | _ => none

def nats (xs : List Value) : Option (List Nat) := xs.mapM fun | .int (.ofNat x) => some x | _ => none

/-- No test reads a sample after the last. -/
def samples (x : Array Byte) : Samples Byte := fun t => x[t]?.getD 0

def matrix? (r c : Nat) (x : Bytes) : Option (Matrix Byte r c) :=
  if h : x.length = r * c then
    let v := first (r * c) x
    some (.ofFn fun i => .ofFn fun j => v[c * i.val + j.val]'(by
      have := Nat.mul_le_mul_left c i.isLt; rw [Nat.mul_succ, Nat.mul_comm c r] at this; omega))
  else none

/-- The samples are `(7 * i + 13 * j) mod 251 mod k`, but for the first `a` of row 3 and `b` of column 5, which are 255. -/
def planted (k a b : Nat) : Matrix Byte 1000 1000 :=
  .ofFn fun i => .ofFn fun j =>
    if i.val = 3 ∧ j.val < a ∨ j.val = 5 ∧ i.val < b then 255 else .ofNat 8 ((7 * i + 13 * j : Nat) % 251 % k)

def aes? : Nat → Option Aes
  | 128 => some .AES_128
  | 192 => some .AES_192
  | 256 => some .AES_256
  | _ => none

def hash? (reading i : Nat) : Option HashFunction := (approved (if reading = 0 then .bitwise else .bytewise))[i]?

def vetted? : List Value → Option (Vetted × List Value)
  | .int 1 :: .int (.ofNat r) :: .int (.ofNat i) :: k :: rest => do some (.HMAC (← hash? r i) (← bits? k), rest)
  | .int 2 :: k :: rest => do let k ← bits? k; some (.CMAC (← aes? k.length) (← vector? _ k), rest)
  | .int 3 :: k :: rest => do let k ← bits? k; some (.CBC_MAC (← aes? k.length) (← vector? _ k), rest)
  | .int 4 :: .int (.ofNat r) :: .int (.ofNat i) :: rest => do some (.Hash (← hash? r i), rest)
  | .int 5 :: .int (.ofNat r) :: .int (.ofNat i) :: rest => do some (.Hash_df (← hash? r i), rest)
  | .int 6 :: .int (.ofNat k) :: rest => do some (.Block_Cipher_df (← aes? k), rest)
  | _ => none

instance (n : Nat) (f : Vetted) : Decidable (f.Takes n) := by cases f <;> unfold Vetted.Takes <;> infer_instance
instance (e : Evidence) (t : Track) : Decidable (e.Permits t) := by
  cases t <;> unfold Evidence.Permits <;> infer_instance
instance (C : Nat) (s : Samples Byte) (t : Nat) : Decidable (RepetitionCount.Signals C s t) := by
  unfold RepetitionCount.Signals; infer_instance
open AdaptiveProportion in
instance (W C : Nat) (s : Samples Byte) (t : Nat) : Decidable (Signals W C s t) := by unfold Signals; infer_instance
open AdaptiveProportion in
instance (W C : Nat) (s : Samples Byte) (m : Nat) : Decidable (WindowFails W C s m) := by
  unfold WindowFails; infer_instance
instance (P : Cutoffs) (s : Samples Byte) (L : Nat) : Decidable (P.Pass s L) := by unfold Cutoffs.Pass; infer_instance

def each (n : Nat) (p : Nat → Prop) [DecidablePred p] : Value := .bits ((List.range n).map (decide <| p ·))

open AdaptiveProportion in
def ops : List Op := [
  ("interval", fun xs => do
      let [a, b] ← nats xs | none
      some ((interval a b).map fun i : Nat => .int i)),
  ("EnoughSamples", fun xs => do
    let xs ← nats xs; some [@yes (EnoughSamples xs) (by unfold EnoughSamples; infer_instance)]),
  ("Permits", fun
    | [.bits [a, b, c, d], .bits e] => some [yes (Evidence.Permits ⟨a, b, c, d, e.head?⟩ .iid),
      yes (Evidence.Permits ⟨a, b, c, d, e.head?⟩ .nonIid)]
    | _ => none),
  ("bitstring", fun
    | .int (.ofNat n) :: .int (.ofNat copies) :: xs => do
      let S := (List.replicate copies (← xs.mapM fun x => do vector? n (← bits? x))).flatten
      some [.int (bitstring S).length, .int (bitstring.needed S).length, .bits ((bitstring.needed S).take 40)]
    | _ => none),
  ("initialEstimate", fun
    | .int (.ofNat n) :: xs => do
      let a :: b :: c ← rats xs | none
      some (rat (initialEstimate n a b c.head?))
    | _ => none),
  ("datasets", fun
    | [.int (.ofNat r), .int (.ofNat c), .bytes x] => do
      let M ← matrix? r c x; some [.bytes (rowDataset M), .bytes (columnDataset M), .int (X_max M)]
    | _ => none),
  ("restartEstimate", fun xs => do
    let [a, b, c] ← rats xs | none
    some ((restartEstimate a b c).elim [.fail] rat)),
  ("binomial", fun
    | .int (.ofNat n) :: .int (.ofNat j) :: xs => do
      let [p] ← rats xs | none
      some (rat (exactly n p j) ++ rat (atLeast n p j))
    | _ => none),
  ("SanityCheck", fun
    | .int (.ofNat k) :: .int (.ofNat a) :: .int (.ofNat b) :: xs => do
      let [p] ← rats xs | none
      let M := planted k a b
      some [.int (X_max M), @yes (SanityCheck.Fails p M) (by unfold SanityCheck.Fails; infer_instance)]
    | _ => none),
  ("CRITBINOM", fun
    | .int (.ofNat n) :: xs => do
      let [p, β] ← rats xs | none
      some [.int (CRITBINOM n p β)]
    | _ => none),
  ("conditionerInput", fun
    | .int (.ofNat n) :: more :: xs => do
      let S ← xs.mapM fun x => do vector? n (← bits? x)
      some [.bits (conditionerInput S.toArray.toVector (← bits? more)), .int (n_in S.length n)]
    | _ => none),
  ("h_in", fun
    | .int (.ofNat w) :: xs => do
      let [h] ← rats xs | none
      some (rat (h_in w h))
    | _ => none),
  ("regroup", fun | [.bits x] => some [.bits (regroup x.toArray.toVector)] | _ => none),
  ("condition", fun xs => do
    let (f, [x]) ← vetted? xs | none
    let x ← bits? x
    some (if h : _ then [.int f.nw, .int f.n_out, out (f.condition x h)] else [.fail])),
  ("truncated", fun xs => do
    let (f, [x, .int (.ofNat m)]) ← vetted? xs | none
    let x ← bits? x
    some [if h : _ then out (f.truncated x m h) else .fail]),
  ("Takes", fun xs => do
    let (f, [.int (.ofNat n)]) ← vetted? xs | none
    some [yes (f.Takes n)]),
  ("truncatedEntropy", fun
    | .int (.ofNat n) :: .int (.ofNat m) :: xs => do
      let [h] ← rats xs | none
      some (rat (truncatedEntropy h n m))
    | _ => none),
  ("nonVettedEntropy", fun
    | .int (.ofNat n) :: xs => do
      let [e, h] ← rats xs | none
      some (rat (nonVettedEntropy e n h))
    | _ => none),
  ("F", fun | [x] => do let x ← bits? x; if h : _ then some [out (Example.F x h)] else none | _ => none),
  ("f", fun | [x] => do some [out (Example.f (← vector? _ (← bits? x)))] | _ => none),
  ("RepetitionCount.cutoff", fun xs => do
    let [a, H] ← rats xs | none
    some (if h : _ then [.int (RepetitionCount.cutoff a H h), .int (stuckLength H h)] else [.fail])),
  ("RepetitionCount", fun
    | [.int (.ofNat C), .bytes x] => some [each x.length (RepetitionCount.Signals C (samples x.toArray))]
    | _ => none),
  ("windowSize", fun
    | [.int (.ofNat k)] => some [if h : _ then .int (windowSize k h) else .fail]
    | _ => none),
  ("AdaptiveProportion", fun
    | [.int (.ofNat W), .int (.ofNat C), .bytes x] =>
      let s := samples x.toArray
      some [each x.length (Signals W C s),
        @each x.length (SignalsOnMatch W C s) fun _ => by unfold SignalsOnMatch; infer_instance,
        each (x.length / W) (WindowFails W C s),
        @each (x.length / W) (WindowFailsInProse W C s) fun _ => by unfold WindowFailsInProse; infer_instance,
        @each (x.length / W) (WindowFailsExtended W C s) fun _ => by unfold WindowFailsExtended; infer_instance]
    | _ => none),
  -- A row of Table 2, with numbers on both sides of 2^(-H).
  ("Table2", fun
    | .int (.ofNat i) :: xs => do
      let [lo, hi] ← rats xs | none
      let (W, H, C) ← Table2[i]?
      some [yes (lo ^ H.den * 2 ^ H.num.toNat ≤ 1 ∧ 1 ≤ hi ^ H.den * 2 ^ H.num.toNat), .int W, .int C,
        .int (cutoff W lo (1 / 2 ^ 20)), .int (cutoff W hi (1 / 2 ^ 20))]
    | _ => none),
  ("Pass", fun
    | [.int (.ofNat a), .int (.ofNat W), .int (.ofNat b), .bytes x] =>
      some [yes (Cutoffs.Pass ⟨a, W, b⟩ (samples x.toArray) x.length), @yes (Cutoffs.PassStartUp ⟨a, W, b⟩ (samples x.toArray) x.length)
        (by unfold Cutoffs.PassStartUp; infer_instance)]
    | _ => none),
  ("Recommended", fun xs => do
    let [α] ← rats xs | none
    some [@yes (Recommended α) (by unfold Recommended; infer_instance)]),
  ("reduce", fun
    | .int (.ofNat m) :: .bits x :: xs => do
      let n := x.length
      let all ← nats xs
      let place ← vector? n (← (all.take n).mapM fun i => if h : i < n then some (⟨i, h⟩ : Fin n) else none)
      some [@yes (IsRanking (← vector? n (all.drop n)) place) (by unfold IsRanking; infer_instance),
        if h : _ then .bits (reduce place m (first n x) h) else .fail]
    | _ => none)]

end Run.Sp80090bSecond
