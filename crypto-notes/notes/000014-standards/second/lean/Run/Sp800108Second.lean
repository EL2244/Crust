import Run.Modes
import Run.Fips180
import Standards.Sp800108Second

/-! An encoding is given as its length, for the big-endian order, or as the bytes of its weights. A counter of length
`-1` is absent. An order of fields is a string of bytes, each the number of a field. An error is `fail` and
its number. -/
namespace Run.Sp800108Second
open Standards Standards.Fips180 Standards.Fips197 Standards.Fips202 Standards.Sp800108Second Run.Modes

/-- A function small enough for the bounds to be reached. It takes inputs of fewer than 200 bits. -/
def small (h : Nat) : PRF h := fun s x =>
  if x.length < 200 then some (bitsMsb (.ofNat h (natOfBitsMsb (1 :: s ++ x) ^ 2 % 1000003))) else none

def cipher {n : Nat} (f : Fips197.Block → Vector Byte n → Fips197.Block) : PRF 128 :=
  .cmac (w := 8 * n) fun k => onBits (n := 16) fun x => f x (bytesOfBitsMsb k)

structure Named where
  name : String
  h : Nat
  prf : PRF h
  pos : h ≠ 0 := by decide

def prfs : List Named := [
  ⟨"HMAC-SHA-1", _, .hmac (B := 64) (L := 20) @SHA1, by decide⟩,
  ⟨"HMAC-SHA2-224", _, .hmac (B := 64) (L := 28) @SHA224, by decide⟩,
  ⟨"HMAC-SHA2-256", _, .hmac (B := 64) (L := 32) @SHA256, by decide⟩,
  ⟨"HMAC-SHA2-384", _, .hmac (B := 128) (L := 48) @SHA384, by decide⟩,
  ⟨"HMAC-SHA2-512", _, .hmac (B := 128) (L := 64) @SHA512, by decide⟩,
  ⟨"HMAC-SHA2-512/224", _, .hmac (B := 128) (L := 28) @SHA512_224, by decide⟩,
  ⟨"HMAC-SHA2-512/256", _, .hmac (B := 128) (L := 32) @SHA512_256, by decide⟩,
  ⟨"HMAC-SHA3-224", _, .hmac (B := 144) (L := 28) fun M _ => turned SHA3_224 M, by decide⟩,
  ⟨"HMAC-SHA3-256", _, .hmac (B := 136) (L := 32) fun M _ => turned SHA3_256 M, by decide⟩,
  ⟨"HMAC-SHA3-384", _, .hmac (B := 104) (L := 48) fun M _ => turned SHA3_384 M, by decide⟩,
  ⟨"HMAC-SHA3-512", _, .hmac (B := 72) (L := 64) fun M _ => turned SHA3_512 M, by decide⟩,
  ⟨"CMAC-AES128", _, cipher AES_128, by decide⟩, ⟨"CMAC-AES192", _, cipher AES_192, by decide⟩,
  ⟨"CMAC-AES256", _, cipher AES_256, by decide⟩,
  ⟨"small-1", _, small 1, by decide⟩, ⟨"small-5", _, small 5, by decide⟩, ⟨"small-16", _, small 16, by decide⟩]

def binary : Value → Option Binary
  | .int (.ofNat n) => some (.bigEndian n)
  | .bytes w => do
    let v ← vector? w.length (← w.mapM fun b => if h : b.toNat < w.length then some (Fin.mk _ h) else none)
    if h : ∀ k, ∃ j : Fin w.length, v[j] = k then some ⟨w.length, fun j => v[j], h⟩ else none
  | _ => none

def counter (v : Value) : Option Counter := do
  let e ← binary v
  if h : _ then some ⟨e, h⟩ else none

def counter? (v : Value) : Option (Option Counter) := if v == .int (-1) then some none else some <$> counter v

def format (order : Bytes) (e : Value) : Option Format := do
  let order ← order.mapM fun b => [Field.chain, .counter, .label, .separator, .context, .length][b.toNat]?
  if h : _ then some ⟨← binary e, order, h⟩ else none

/-- A mode by its number, and what it takes of an `IV`. -/
def mode (m : Int) (r : Value) : Option ((m : Mode) × (Bits → m.IV)) := do
  match m with
  | 1 => some ⟨.counter (← counter r), fun _ => ()⟩
  | 2 => some ⟨.feedback (← counter? r), id⟩
  | 3 => some ⟨.doublePipeline (← counter? r), fun _ => ()⟩
  | _ => none

def number : Error → Int
  | .iterations => 1 | .outputLength => 2 | .encoding => 3 | .domain => 4

def result {L : Nat} : Except Error (Vector Bool L) → List Value
  | .ok X => [Fips180.output X]
  | .error e => [.fail, .int (number e)]

def segments (L : Nat) : List Value → Option (List (Segment L))
  | [] => some []
  | .int (.ofNat a) :: .int (.ofNat b) :: rest => do
    if h : _ then some (⟨a, b, h⟩ :: (← segments L rest)) else none
  | _ => none

instance {L : Nat} (s s' : Segment L) : Decidable (s.Apart s') := inferInstanceAs (Decidable (_ ∨ _))

def family (p : Named) : List Op :=
  have : NeZero p.h := ⟨p.pos⟩
  [("PRF-" ++ p.name, fun
    | [s, x] => do some [(p.prf (← bits s) (← bits x)).elim .fail (Fips180.output ·)]
    | _ => none),
  ("KDF-" ++ p.name, fun
    | [.int m, r, .bytes order, e, K, Label, Context, IV, .int (.ofNat L)] => do
      let ⟨m, iv⟩ ← mode m r
      some (result (KDF p.prf m (← format order e) (← bits K) (← bits Label) (← bits Context) (iv (← bits IV)) L))
    | _ => none),
  ("guarded-" ++ p.name, fun
    | [.int m, r, e, K, Label, Context, .int (.ofNat L)] => do
      let f : Format := {L₂ := ← binary e}
      let (F, r) := (p.prf (← bits K), ← counter r)
      let g ← [counterMode.guarded, feedbackMode.guarded, doublePipelineMode.guarded][(m - 1).toNat]?
      some (result ((f.template (← bits Label) (← bits Context) L).bind fun t => g F t r L))
    | _ => none)]

def kmac (name : String) (v : Variant) : Op :=
  ("KDF-KMAC-" ++ name, fun
    | [K, Context, .int (.ofNat L), Label] => do some (result (kmacKDF v (← bits K) (← bits Context) L (← bits Label)))
    | [K, Context, .int (.ofNat L)] => do some (result (kmacKDF v (← bits K) (← bits Context) L))
    | _ => none)

def ops : List Op := prfs.flatMap family ++ [
  kmac "128" .KMAC128, kmac "256" .KMAC256,
  ("turn", fun | [.bits X] => some [.bits (turn' X)] | _ => none),
  ("digits", fun | [e, .int (.ofNat T)] => do some [.bits ((← binary e).digits T)] | _ => none),
  ("keys", fun
    | X :: rest => do
      let X ← bits X
      let s ← segments X.length rest
      if h : _ then some ((List.finRange _).map fun i => .bits (keys (first X.length X) s.get h i)) else some [.fail]
    | _ => none)]

end Run.Sp800108Second
