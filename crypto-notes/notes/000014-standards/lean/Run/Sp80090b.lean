import Run.Sp80090a
import Standards.Sp80090b

/-!
The real numbers are rationals here. The functions of 1.3 are exact where the result is rational for a plain reason
(powers of two, squares), and otherwise good to about 90 binary digits. A rational argument is a numerator and a
denominator, and a real result is shown as the nearest multiple of `10⁻⁹`.
-/
namespace Run.Sp80090b
open Standards Standards.Sp80090a Standards.Sp80090b Run.Sp80090a
open Modes (bits)

def two (e : Int) : Rat := (2 : Rat) ^ e

/-- `x` rounded down to a multiple of `2⁻⁹⁶`. -/
def cut (x : Rat) : Rat := (x * two 96).floor / two 96

/-- `2 artanh z = ln ((1 + z) / (1 - z))` for `0 ≤ z ≤ 1/3`. -/
def artanh2 (z : Rat) : Rat := (List.range 40).foldl (fun s k => s + cut (2 * z ^ (2 * k + 1) / (2 * k + 1 : Nat))) 0

/-- `e` and `m` with `x = 2^e m` and `1 ≤ m < 2`. -/
def scaled (x : Rat) : Int × Rat :=
  let e : Int := x.num.toNat.log2 - x.den.log2
  let e := if x < two e then e - 1 else e
  (e, x / two e)

def lnMantissa (x : Rat) : Rat := let m := cut (scaled x).2; artanh2 ((m - 1) / (m + 1))

instance : Functions Rat where
  exp2 x :=
    let y := cut ((x - x.floor) * artanh2 (1 / 3))
    two x.floor * ((List.range 40).foldl (fun (s, t) k => (s + t, cut (t * y / (k + 1 : Nat)))) (0, 1)).1
  log2 x := (scaled x).1 + lnMantissa x / artanh2 (1 / 3)
  ln x := (scaled x).1 * artanh2 (1 / 3) + lnMantissa x
  sqrt x := (Nat.sqrt (x.num.toNat * x.den * 2 ^ 192) : Rat) / (x.den * two 96)
  ceil := Rat.ceil

def real (x : Rat) : Value := .int (x * 10 ^ 9 + 1 / 2).floor

/-- An operation on `k` natural numbers and then on rationals. -/
def numeric (name : String) (k : Nat) (f : List Nat → List Rat → Option Value) : Op :=
  let rec pairs : List Int → List Rat
    | a :: b :: r => a / b :: pairs r
    | _ => []
  (name, fun args => do
    let x ← args.mapM fun | .int i => some i | _ => none
    some [← f ((x.take k).map (·.toNat)) (pairs (x.drop k))])

def given {p : Prop} [Decidable p] (f : p → Value) : Option Value := some (if h : p then f h else .fail)

/-- The matrix with `(i + j) mod k` in row `i` and column `j`, but `k` in the first `x` places of row `a` and in the
last `y` places of column `b`. -/
def matrix (k a x b y : Nat) : RestartMatrix Nat :=
  .ofFn fun i => .ofFn fun j => if i = a ∧ j < x ∨ j = b ∧ 1000 ≤ i + y then k else (i + j) % k

/-- The samples on which a test signals a failure. -/
def signals (L : Nat) (test : Nat → Bool) : List Value := ((List.range L).filter test).map fun i : Nat => .int i

/-- Whether a test signals on any of the samples, which are numbers. -/
def ever (test : (Nat → Int) → Nat → Bool) (x : List Value) : Option (List Value) := do
  let x := (← x.mapM fun | .int i => some i | _ => none).toArray
  some [.bits [(List.range x.size).any (test (x[·]?.getD 0))]]

def stream (x : Bytes) : Nat → Byte := let a := x.toArray; (a[·]?.getD 0)

def triple (s : Byte × Nat × Bool) : List Value := [.bytes [s.1], .int s.2.1, .bits [s.2.2]]

/-- The widths of a conditioning function, and its output if it takes the input. -/
def condition (C : Conditioning) [DecidablePred C.takes] (x : Value) : Option (List Value) := do
  let x ← bits x
  some [.int C.nw, .int C.n_out, if h : _ then string (C.function x h) else .fail]

/-- AES, by its key length. -/
def aes : Value → Option {E : BlockCipher // IsAES E}
  | .int 128 => some ⟨AES_128, by simp [IsAES]⟩
  | .int 192 => some ⟨AES_192, by simp [IsAES]⟩
  | .int 256 => some ⟨AES_256, by simp [IsAES]⟩
  | _ => none

/-- A vetted function, by its place in 3.1.5.1.1, the place of its hash function or its key length, and its key. -/
def vetted {α : Type} (f : (C : Conditioning) → [DecidablePred C.takes] → Option α) : Value → Value → Value → Option α
  | .int (.ofNat c), .int (.ofNat p), key => do
    let key ← bits key
    if c = 1 ∨ c = 4 ∨ c = 5 then
      let H := (← hashes[p]?).2
      match c with
      | 1 => if h : _ then @f (Vetted.HMAC H bitsMsb key h) fun _ => Nat.decLt .. else none
      | 4 => @f (Vetted.Hash H) fun _ => Nat.decLt ..
      | _ => @f (Vetted.Hash_df H) fun _ => Nat.decLt ..
    else
      let ⟨E, h⟩ ← aes (.int p)
      match c with
      | 2 => @f (Vetted.CMAC E (← vector? _ key) h) fun _ => instDecidableTrue
      | 3 => @f (Vetted.CBC_MAC E (← vector? _ key) h) fun _ => Nat.decidable_dvd ..
      | _ => @f (Vetted.Block_Cipher_df E h) fun _ => instDecidableAnd
  | _, _, _ => none

instance {n : Nat} {c : Fin n → Rat} : DecidablePred (IsRanking c) := fun _ => instDecidableAnd
instance (x y) : Decidable (PermittedDatasets x y) := by unfold PermittedDatasets; infer_instance
instance (k) : Decidable (PermittedAlphabet k) := inferInstanceAs (Decidable (_ ≤ _))
instance (x) : Decidable (CBC_MAC.PermittedInputs x) := by unfold CBC_MAC.PermittedInputs; infer_instance
instance (v m n) : Decidable (PermittedTruncation v m n) := by unfold PermittedTruncation; infer_instance
instance (α : Rat) : Decidable (RecommendedFalsePositive α) := instDecidableAnd
instance (m) (H : Rat) : Decidable (PermittedReduced m H) := inferInstanceAs (Decidable (_ ≤ _))
instance (v x) : Decidable (PermittedAdditional v x) := by unfold PermittedAdditional; infer_instance
instance (x y) : Decidable (PermittedConditioned x y) := by unfold PermittedConditioned; infer_instance
instance (x y) : Decidable (PermittedKeySamples x y) := by unfold PermittedKeySamples; infer_instance
instance (a b c d) : Decidable (PermittedTests a b c d) := by unfold PermittedTests; infer_instance
instance (x y) : Decidable (PermittedOutputs x y) := by unfold PermittedOutputs; infer_instance
instance (W C) (α H : Rat) : Decidable (AdaptiveProportion.IsCutoff W C α H) := inferInstanceAs (Decidable (_ ≤ _))
instance (k) : Decidable (IsAlphabet k) := by unfold IsAlphabet; infer_instance
instance (p : List Rat) : Decidable (Biased p) := by unfold Biased; infer_instance
instance (p : List Rat) : Decidable (Unbiased p) := by unfold Unbiased; infer_instance
instance (x : Bytes) : Decidable (HasCollision x) := by unfold HasCollision; infer_instance
instance (x : Bytes) : Decidable (IsRun x) := by unfold IsRun; infer_instance

/-- The approved tests are 0 and 1. -/
def names (x : Bytes) : List TestName :=
  x.map fun b => match b.toNat with | 0 => .repetitionCount | 1 => .adaptiveProportion | n => .developer n

/-- The estimator of 6.3.i has the number `i`. -/
def number : Estimator → Nat
  | .mostCommonValue => 1 | .collision => 2 | .markov => 3 | .compression => 4 | .tTuple => 5
  | .LRS => 6 | .multiMCW => 7 | .lag => 8 | .multiMMC => 9 | .LZ78Y => 10

def places (n : Nat) (x : Bytes) : Option (Vector (Fin n) n) := do
  vector? n (← x.mapM fun b => if h : _ then some ⟨b.toNat, h⟩ else none)

def ops : List Op := [
  numeric "min-entropy" 0 fun _ p => given fun h => real (minEntropy p h),
  -- The conditioned outputs, or -1, and then the sets.
  ("data-sizes", fun
    | .int c :: sets => do
      let sets ← sets.mapM fun | .int (.ofNat L) => some L | _ => none
      some [.bits [PermittedDatasets sets (if c < 0 then none else some c.toNat)]]
    | _ => none),
  ("sequential", fun sets => do
    some [.bytes (sequentialDataset (← sets.mapM fun | .bytes x => some x | _ => none))]),
  ("conditioned", fun
    | .int (.ofNat n) :: x => do some [.bits (conditionedDataset (← x.mapM fun v => do vector? n (← bits v)))]
    | _ => none),
  -- Sample `i` is `i mod 2^n`. The result is the length, the first 12 bits and the last 12.
  ("bitstring", fun
    | [.int (.ofNat n), .int (.ofNat L), .int (.ofNat m)] =>
      if h : _ then
        let X : Bits := bitstring (.ofFn fun i : Fin L => bitsMsb (.ofNat n i)) m h
        some [.int X.length, .bits (X.take 12), .bits (X.drop (X.length - 12))]
      else some [.fail]
    | _ => none),
  ("IID", fun
    | [.bits [a, b, c, d], .bits e] => some [.bits [mayUseIID a b c d e.head?]]
    | _ => none),
  numeric "alphabet" 1 fun | [k], [] => some (.bits [PermittedAlphabet k]) | _, _ => none,
  numeric "H_I" 2 fun | [b, n], [x, y, z] => real (H_I (b = 1) n x y z) | _, _ => none,
  ("datasets", fun
    | [.int (.ofNat r), .int (.ofNat c), .bytes x] => do
      let M ← vector? r ((List.finRange _).map (block c x))
      some [.bytes (rowDataset M), .bytes (columnDataset M)]
    | _ => none),
  ("restart-size", fun | [] => let M := matrix 1 0 0 0 0; some [.int M.size, .int (columns M).size] | _ => none),
  ("highest-count", fun | [.bytes x] => some [.int (highestCount x)] | _ => none),
  numeric "choose" 2 fun | [n, j], [] => some (.int (choose n j)) | _, _ => none,
  numeric "binomial" 2 fun | [n, j], [p] => real (binomial n p j) | _, _ => none,
  numeric "tail" 2 fun | [n, x], [p] => real (tail n p x) | _, _ => none,
  numeric "sanity" 5 fun | [k, a, x, b, y], [H] => some (.bits [sanityCheck (matrix k a x b y) H]) | _, _ => none,
  numeric "restart" 5 fun
    | [k, a, x, b, y], [H, r, c] => some ((restartTests (matrix k a x b y) H r c).elim .fail real)
    | _, _ => none,
  ("CBC-MAC", fun
    | [E, K, x] => do
      let (E, x) := (← cipher E, ← bits x)
      let K ← vec _ K
      some [← given fun h => string (CBC_MAC E K x h)]
    | _ => none),
  ("CBC-MAC-inputs", fun inputs => do some [.bits [CBC_MAC.PermittedInputs (← inputs.mapM bits)]]),
  ("vetted", fun | [c, p, key, x] => vetted (condition · x) c p key | _ => none),
  ("takes", fun | [c, p, key, .int (.ofNat n)] => vetted (fun C _ => some [Value.bits [C.takes n]]) c p key | _ => none),
  ("returning", fun
    | [E, .int (.ofNat n), x] => do
      let E ← cipher E
      if h : _ then @condition (Vetted.Block_Cipher_df.returning E n h) (fun _ => instDecidableAnd) x else some [.fail]
    | _ => none),
  ("input", fun
    | [.int (.ofNat n), .bits x, .bits y] => do
      let samples ← vector? (x.length / n) ((List.finRange _).map (block n x))
      some [.bits (conditioningInput samples), .bits (extendedInput samples y)]
    | _ => none),
  numeric "h_in" 1 fun | [w], [h] => real (h_in w h) | _, _ => none,
  numeric "Output_Entropy" 3 fun | [a, b, c], [h] => given fun e => real (Output_Entropy a b c h e) | _, _ => none,
  numeric "h_vetted" 4 fun
    | [nw, n_out, w, n], [h] => given fun e => real (h_vetted ⟨nw, n_out, fun _ => False, nofun⟩ w n h e)
    | _, _ => none,
  numeric "truncated" 2 fun | [m, n], [h] => given fun e => real (h_truncated m n h e) | _, _ => none,
  numeric "non-vetted" 3 fun | [a, b, c], [h, h'] => given fun e => real (h_nonVetted a b c h h' e) | _, _ => none,
  numeric "truncation" 3 fun | [v, m, n], [] => some (.bits [PermittedTruncation (v = 1) m n]) | _, _ => none,
  numeric "assessment" 5 fun
    | [c, nw, n_out, w, n], [H, h'] =>
      let C : Conditioning := ⟨nw, n_out, fun _ => False, nofun⟩
      let component : Component Rat := match c with | 0 => .absent | 1 => .vetted C | _ => .nonVetted C h'
      given fun e => real (component.assessment w n H e)
    | _, _ => none,
  ("additional", fun | [.bits [v], .bits x] => some [.bits [PermittedAdditional v x]] | _ => none),
  ("output", fun
    | [x] => do some [string (sourceOutput none (← bits x) nofun)]
    | [c, p, key, x] => do
      let x ← bits x
      vetted (fun C _ => some [if h : C.takes x.length then string (sourceOutput (some C) x (by simpa)) else .fail])
        c p key
    | _ => none),
  ("conditioned-samples", fun
    | [.bytes x, .bytes y] => some [.bits [PermittedConditioned (x.map (·.toNat)) (y.map (·.toNat))]]
    | _ => none),
  ("key-samples", fun
    | [.bytes x, .bytes y] => some [.bits [PermittedKeySamples (x.map (·.toNat)) (y.map (·.toNat))]]
    | _ => none),
  ("tested", fun | [.bits x] => some [.bits [mayUseTested x.head?]] | _ => none),
  numeric "reasonable" 0 fun | [], [] => real (reasonableFalsePositive * two 40) | _, _ => none,
  numeric "RCT-cutoff" 0 fun | [], [α, H] => given fun h => .int (RepetitionCount.cutoff α H h) | _, _ => none,
  ("RCT", fun
    | [.int (.ofNat C), .bytes x] => some (triple (RepetitionCount.state C (stream x) (x.length - 1)) ++
      signals x.length (RepetitionCount.test C (stream x)))
    | _ => none),
  numeric "window" 1 fun | [k], [] => given fun h => .int (AdaptiveProportion.windowSize k h) | _, _ => none,
  numeric "CRITBINOM" 1 fun | [n], [p, x] => given fun h => .int (AdaptiveProportion.CRITBINOM n p x h) | _, _ => none,
  numeric "CRITBINOM-entropy" 1 fun
    | [n], [α, H] => given fun h => .int (AdaptiveProportion.CRITBINOM n (Functions.exp2 (-H)) (1 - α) h)
    | _, _ => none,
  numeric "APT-cutoff" 1 fun | [W], [α, H] => given fun h => .int (AdaptiveProportion.cutoff W α H h) | _, _ => none,
  numeric "APT-permitted" 2 fun
    | [W, C], [α, H] => some (.bits [AdaptiveProportion.IsCutoff W C α H])
    | _, _ => none,
  ("APT", fun
    | [.int (.ofNat C), .int (.ofNat (W + 1)), .bytes x] =>
      some (triple (AdaptiveProportion.current C (W + 1) (stream x) (x.length - 1)) ++
        signals x.length (AdaptiveProportion.test C (W + 1) (stream x)))
    | [.int (.ofNat C), .int (.ofNat (W + 1)), .bits x] =>
      some (signals x.length (AdaptiveProportion.extendedTest C (W + 1) (x[·]?.getD false)))
    | _ => none),
  ("RCT-signals", fun | .int (.ofNat C) :: x => ever (RepetitionCount.test C) x | _ => none),
  ("APT-signals", fun
    | .int (.ofNat C) :: .int (.ofNat (W + 1)) :: x => ever (AdaptiveProportion.test C (W + 1)) x
    | _ => none),
  ("tests", fun
    | [.bytes a, .bytes b, .bytes c, .bytes d, .bytes e] =>
      some [.bits [PermittedTests (names a) (names b) (names c) ((names d).zip (e.map (·.toNat)))]]
    | _ => none),
  ("outputs", fun
    | [.bytes x, .bytes y] => some [.bits [PermittedOutputs (x.head?.map (·.toNat)) (y.map (·.toNat))]]
    | _ => none),
  numeric "false-positive" 0 fun | [], [α] => some (.bits [RecommendedFalsePositive α]) | _, _ => none,
  -- Two tests, each given by the one sample on which it signals.
  numeric "start-up" 3 fun | [L, a, b], [] => given fun h => .bits [startupTests [(· = a), (· = b)] L h] | _, _ => none,
  ("assumed-IID", fun | [.bits x] => some [.bits [assumedIID x]] | _ => none),
  ("estimators", fun | [.bits [b]] => some ((estimators b).map fun e => .int (number e)) | _ => none),
  -- The ten estimates are bytes.
  ("estimate", fun
    | [.bits [iid, b], .bytes x] =>
      let H (e : Estimator) : Rat := (stream x (number e - 1)).toNat
      some [real (estimateIID H), real (estimateNonIID b H), real (estimate iid b H)]
    | _ => none),
  ("ranking", fun
    | [.bytes c, .bytes r] => do
      some [.bits [IsRanking (fun a : Fin c.length => (c[a].toNat : Rat)) (← places _ r)]]
    | _ => none),
  ("reduce", fun
    | [.bytes r, .int (.ofNat m), .bits x] => do
      let (r, X) := (← places x.length r, ← vector? x.length x)
      some [← given fun h => .bits (reduce r m X h)]
    | _ => none),
  numeric "reduced" 1 fun | [m], [H] => some (.bits [PermittedReduced m H]) | _, _ => none,
  numeric "is-alphabet" 1 fun | [k], [] => some (.bits [IsAlphabet k]) | _, _ => none,
  numeric "biased" 0 fun _ p => some (.bits [Biased p, Unbiased p]),
  ("repeated", fun | [.bytes x] => some [.bits [HasCollision x, IsRun x]] | _ => none),
  numeric "rate" 1 fun | [n], [H] => given fun h => real (entropyRate H n h) | _, _ => none]

end Run.Sp80090b
