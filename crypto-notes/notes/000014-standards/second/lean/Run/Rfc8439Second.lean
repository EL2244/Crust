import Run.Value
import Standards.Rfc8439Second

/-! Words and states are given as numbers, and an input that a precondition excludes gives `fail`. -/
namespace Run.Rfc8439Second
open Standards Standards.Rfc8439Second

def below (n : Nat) : Value → Option (Fin n)
  | .int (.ofNat x) => if h : x < n then some ⟨x, h⟩ else none
  | _ => none

def many (n k : Nat) (x : List Value) : Option (Vector (Fin n) k) := do vector? k (← x.mapM (below n))

def numbers {n k : Nat} (x : Vector (Fin n) k) : List Value := x.toList.map (.int ·.val)

instance (r) : Decidable (Clamped r) := by unfold Clamped; infer_instance

def ops : List Op := [
  ("digit", fun
    | [.int (.ofNat (β + 1)), .int (.ofNat x), .int (.ofNat i)] => some [.int (digit (β + 1) x i).val]
    | _ => none),
  ("cell", fun
    | [r, c] => do
      let i := cell (← below 4 r) (← below 4 c)
      some [.int i.val, .int (row i).val, .int (column i).val]
    | _ => none),
  ("add", fun | [x, y] => do some [.int ((← below (2 ^ 32) x) + (← below (2 ^ 32) y)).val] | _ => none),
  ("xor", fun | [x, y] => do some [.int (xor (← below _ x) (← below _ y)).val] | _ => none),
  ("roll", fun | [n, x] => do some [.int (roll (← below _ n) (← below _ x)).val] | _ => none),
  ("quarter", fun v => do some (numbers (quarter (← many _ 4 v)))),
  ("QUARTERROUND", fun v => do
    let (i, s) := (← many 16 4 (v.take 4), ← many _ 16 (v.drop 4))
    if h : _ then some (numbers (QUARTERROUND i s h)) else some [.fail]),
  ("round", fun | m :: s => do some (numbers (round (← below 4 m) (← many _ 16 s))) | _ => none),
  ("rounds", fun s => do some (numbers (rounds (← many _ 16 s)))),
  ("final", fun s => do some (numbers (final (← many _ 16 s)))),
  ("initial", fun
    | [.bytes k, c, .bytes n] => do some (numbers (initial (← vector? _ k) (← below _ c) (← vector? _ n)))
    | _ => none),
  ("block", fun
    | [.bytes k, c, .bytes n] => do some [.bytes (block (← vector? _ k) (← below _ c) (← vector? _ n))]
    | _ => none),
  ("original", fun
    | [.bytes k, c, .bytes n] => do some [.bytes (originalBlock (← vector? _ k) (← below _ c) (← vector? _ n))]
    | _ => none),
  ("chacha20", fun
    | [.bytes k, c, .bytes n, .bytes x] => do
      let (k, c, n, x) := (← vector? _ k, ← below _ c, ← vector? _ n, ← vector? x.length x)
      if h : _ then some [.bytes (chacha20 k c n x h)] else some [.fail]
    | _ => none),
  ("clamp", fun
    | [.bytes r] => do
      let r := (← vector? 16 r).map (·.toFin)
      some [.bits [decide (Clamped r)], .bytes ((clamp r).toList.map (BitVec.ofFin (w := 8)))]
    | _ => none),
  ("parts", fun
    | [.bytes k] => do let k := OneTimeKey.ofOctets (← vector? _ k); some [.int k.r, .int k.s, .int P]
    | _ => none),
  ("accumulator", fun
    | [.int (.ofNat r), .bytes m, .int (.ofNat i)] => some [.int (coefficient m i), .int (accumulator r m (i + 1))]
    | _ => none),
  ("poly1305", fun | [.bytes k, .bytes m] => do some [.bytes (poly1305 (.ofOctets (← vector? _ k)) m)] | _ => none),
  ("oneTimeKey", fun
    | [.bytes k, .bytes n] => do some [.bytes (oneTimeKey (← vector? _ k) (← vector? _ n))]
    | [.bytes k, .bytes c, .bytes n] => do
      some [.bytes (oneTimeKey (← vector? _ k) (widen (← vector? _ c) (← vector? _ n)))]
    | _ => none),
  ("authenticated", fun | [.bytes a, .bytes c] => some [.bytes (authenticated a c)] | _ => none),
  ("joined", fun parts => do some [.bytes (joined (← parts.mapM fun | .bytes x => some x | _ => none))]),
  ("seal", fun
    | [.bytes k, .bytes n, .bytes p, .bytes a] => do
      some [(AEAD_CHACHA20_POLY1305.tryEncrypt (← vector? _ k) n p a).elim .fail (.bytes ·)]
    | _ => none),
  ("unseal", fun
    | [.bytes k, .bytes n, .bytes a, .bytes c] => do
      some [(AEAD_CHACHA20_POLY1305.tryDecrypt (← vector? _ k) n a c).elim .fail .bytes]
    | _ => none),
  -- 0, 1 or 2 for the refusals, in their order.
  ("refusal", fun
    | [.bytes k, .bytes n, .bytes c] => do
      match Context.unseal ⟨← vector? _ k, ← vector? _ n, ⟨[], Nat.zero_le _⟩⟩ c with
      | .error e => some [.int e.ctorIdx]
      | .ok x => some [.bytes x]
    | _ => none),
  ("entry", fun
    | [] => let X := entry.2
      some ([entry.1, X.K_LEN, X.P_MAX, X.A_MAX, X.N_MIN, X.N_MAX, X.C_MAX].map fun n : Nat => .int n)
    | _ => none)]

end Run.Rfc8439Second
