import Run.Value
import Standards.Fips202.Fast
import Standards.Sp80090aSecond

/-!
An operation on a DRBG takes its limits and then a script of calls, each a number with its arguments:
`0 e` queues an answer of the randomness source, `1` instantiates (the nonce is the last argument), `2` reseeds,
`3` generates, `4` uninstantiates, `5` generates without reseeding, `6` is user intervention, `7` is a
known-answer test and `8` generates without showing the bits. Each call gives the arguments of the calls to
`Get_entropy_input` that it made, and then its output. The statuses are 0 for SUCCESS, -1 for ERROR_FLAG, -2 for
CATASTROPHIC_ERROR_FLAG and -3 for an instantiation that can no longer be used. In Appendix B a status is its text.
-/
namespace Run.Sp80090aSecond
open Standards Standards.Sp80090aSecond

def bits? : Value → Option Bits
  | .bits x => some x
  | .bytes x => some (bitsOfBytesMsb x)
  | _ => none

def out (x : Bits) : Value :=
  if h : x.length = 8 * (x.length / 8) then .bytes (bytesOfBitsMsb (first (8 * (x.length / 8)) x)) else .bits x

structure Queue where
  answers : List Value := []
  nonce : Bits := []
  calls : List Value := []

/-- An answer of the wrong length, or none at all, is the status `soft`. -/
def source {ε : Type} (soft hard : ε) (unit : Nat) : Get_entropy_input ε Queue unit := fun q e lo hi p =>
  let q' := { q with answers := q.answers.tail, calls := q.calls ++ [.int e, .int lo, .int hi, .int p.toNat] }
  match q.answers.head? with
  | some (.int 2) => (.error hard, q')
  | some v => match bits? v with
    | some x => if h : _ then (.ok ⟨x, h⟩, q') else (.error soft, q')
    | none => (.error soft, q')
  | none => (.error soft, q')

def status : Error → Value
  | .ERROR_FLAG => .int (-1)
  | .CATASTROPHIC_ERROR_FLAG => .int (-2)

/-- The calls on a DRBG with states `D`. `none` is a call outside the preconditions. -/
structure Calls (D : Type) where
  queue : D → Queue
  setQueue : D → Queue → D
  instantiate : Nat → Bool → Bits → D → Option (Value × D) := fun _ _ _ _ => none
  reseed : Nat → Bool → Bits → D → Option (Value × D) := fun _ _ _ _ => none
  generate : Nat → Nat → Nat → Bool → Bits → D → Option (Value × D) := fun _ _ _ _ _ _ => none
  uninstantiate : Nat → D → Option (Value × D) := fun _ _ => none
  withoutReseed : Nat → Nat → Nat → Bool → Bits → D → Option (Value × D) := fun _ _ _ _ _ _ => none
  intervention : D → D := id
  test : Int → Int → D → Option (Value × D) := fun _ _ _ => none

def next {D : Type} (c : Calls D) (r : Option (Value × D)) (rest : D → Option (List Value)) : Option (List Value) :=
  match r with
  | none => some [.fail]
  | some (v, d) => do some ((c.queue d).calls ++ v :: (← rest (c.setQueue d { c.queue d with calls := [] })))

def script {D : Type} (c : Calls D) (d : D) (args : List Value) : Option (List Value) :=
  match args with
  | [] => some []
  | .int 0 :: e :: rest => script c (c.setQueue d { c.queue d with answers := (c.queue d).answers ++ [e] }) rest
  | .int 1 :: .int (.ofNat s) :: .int p :: x :: n :: rest => do
    next c (c.instantiate s (p = 1) (← bits? x) (c.setQueue d { c.queue d with nonce := ← bits? n })) (script c · rest)
  | .int 2 :: .int (.ofNat h) :: .int p :: x :: rest => do next c (c.reseed h (p = 1) (← bits? x) d) (script c · rest)
  | .int 3 :: .int (.ofNat h) :: .int (.ofNat n) :: .int (.ofNat s) :: .int p :: x :: rest => do
    next c (c.generate h n s (p = 1) (← bits? x) d) (script c · rest)
  | .int 4 :: .int (.ofNat h) :: rest => next c (c.uninstantiate h d) (script c · rest)
  | .int 5 :: .int (.ofNat h) :: .int (.ofNat n) :: .int (.ofNat s) :: .int p :: x :: rest => do
    next c (c.withoutReseed h n s (p = 1) (← bits? x) d) (script c · rest)
  | .int 6 :: rest => script c (c.intervention d) rest
  | .int 7 :: .int a :: .int b :: rest => next c (c.test a b d) (script c · rest)
  | .int 8 :: .int (.ofNat h) :: .int (.ofNat n) :: .int (.ofNat s) :: .int p :: x :: rest => do
    let hide (v : Value) := if (bits? v).isSome then .int 0 else v
    next c ((c.generate h n s (p = 1) (← bits? x) d).map (Prod.map hide id)) (script c · rest)
  | _ => none
termination_by args.length

def result {ε α D : Type} (error : ε → Value) (ok : α → Value) (r : Except ε α × D) : Option (Value × D) :=
  some (match r.1 with | .ok a => ok a | .error e => error e, r.2)

def index {k : Nat} (i : Fin k) : Value := .int i.val
def string {n : Nat} (x : Vector Bool n) : Value := out x

def envelope (m : Mechanism) (k : Nat) (args : List Value) : Option (List Value) :=
  let src : Source m Queue := ⟨source .ERROR_FLAG .CATASTROPHIC_ERROR_FLAG _,
    fun q _ => (if h : _ then ⟨q.nonce, h⟩ else ⟨[], by simp⟩, q)⟩
  script (D := WithErrorState (DRBG (InternalState m) Queue k))
    { queue x := x.drbg.source
      setQueue x q := { x with drbg.source := q }
      instantiate s p x d := if h : _ then
        result status index (guarded (Instantiate_function src · s p x h) d) else none
      reseed i p x d := if h : _ then
        result status (fun _ => .int 0) (guarded (Reseed_function src · i p x h) d) else none
      generate i n s p x d := if h : _ then
        result status string (guarded (Generate_function src · i n s p x h) d) else none
      uninstantiate i d :=
        result status (fun _ => .int 0) ((Uninstantiate_function d.drbg i).map id ({ d with drbg := · }))
      withoutReseed i n s p x d := if h : _ then
        result status (Option.elim · (.int (-3)) string) (guarded (Generate_function.withoutReseed · i n s p x h) d) else none
      intervention := intervention
      test a b d := result status (fun _ => .int 0) (knownAnswerTest a b d) }
    ⟨⟨.replicate k none, {}⟩, false⟩ args

/-- The limits, the length of the counter field and the number of internal states. -/
def drbg (name : String) (m : Limits → Nat → Option Mechanism) : Op := (name, fun
  | .int (.ofNat s) :: .int p :: .int (.ofNat a) :: .int (.ofNat b) :: .int (.ofNat c) :: .int (.ofNat d) ::
      .int (.ofNat e) :: .int (.ofNat f) :: .int (.ofNat ctr_len) :: .int (.ofNat k) :: rest =>
    match m ⟨s, p = 1, a, b, c, d, e, f⟩ ctr_len with
    | some m => envelope m k rest
    | none => some [.fail]
  | _ => none)

def hash (name : String) (H : HashFunction) : List Op := [
  drbg ("Hash_DRBG-" ++ name) fun l _ => if h : _ then some (Hash_DRBG H l h) else none,
  drbg ("HMAC_DRBG-" ++ name) fun l _ => if h : _ then some (HMAC_DRBG H l h) else none,
  ("Hash_df-" ++ name, fun
    | [x, .int (.ofNat n)] => do let x ← bits? x; some [if h : _ then out (Hash_df H x n h) else .fail]
    | _ => none),
  ("Hash_DRBG_Generate-" ++ name, fun
    | [.int (.ofNat interval), V, C, .int (.ofNat r), .int (.ofNat n), x] => do
      let x ← bits? x
      let w := ⟨← vector? _ (← bits? V), ← vector? _ (← bits? C), r⟩
      if h : _ then some ((Hash_DRBG_Generate_algorithm H interval w n x h).elim [.fail]
        fun (b, w) => [out b, out w.V, out w.C, .int w.reseed_counter]) else none
    | _ => none)]

def cipher (name : String) (E : BlockCipher) : List Op := [
  drbg ("CTR_DRBG-" ++ name) fun l c => if h : _ then some (CTR_DRBG.noDf E c l h) else none,
  drbg ("CTR_DRBG-df-" ++ name) fun l c => if h : _ then some (CTR_DRBG.df E c l h) else none,
  ("Block_Cipher_df-" ++ name, fun
    | [x, .int (.ofNat n)] => do
      let x ← bits? x
      if h : _ then some [(Block_Cipher_df E x n h).elim .fail (out ·)] else none
    | _ => none),
  ("CTR_DRBG_Update-" ++ name, fun
    | [.int (.ofNat c), x, Key, V] => do
      let (x, Key, V) := (← vector? _ (← bits? x), ← vector? _ (← bits? Key), ← vector? _ (← bits? V))
      if h : _ then let (Key, V) := CTR_DRBG_Update E c h x Key V; some [out Key, out V] else none
    | _ => none)]

/-- A SHA-3 function on strings whose bytes have the most significant bit first, as ACVP applies it. -/
def sha3 (B L seedlen : Nat) (f : Bits → Vector Bool (8 * L)) 
    (sizes : 0 < L ∧ L ≤ B ∧ L ≤ 2 ^ 16 ∧ seedlen ≤ 255 * (8 * L) ∧ 8 * B + 2 ^ 63 + 2 ^ 62 ≤ 2 ^ B := by decide) : HashFunction :=
  let swap (x : Bits) : Bits := (List.finRange _).flatMap fun i => (block 8 x i).toList.reverse
  ⟨B, L, seedlen, fun M _ => first (8 * L) (bitsOfBytesMsb (bytesOfBitsLsb (f (swap M)))), sizes⟩

def text (s : String) : Value := .bytes (s.toList.map fun c => .ofNat 8 c.toNat)

def mapStates {S σ : Type} {k : Nat} (f : S → S) (d : DRBG S σ k) : DRBG S σ k :=
  { d with internal_state := d.internal_state.map (·.map f) }

def counted {S : Type} {k : Nat} : Calls (DRBG S (Queue × BitVec 32) k) :=
  { queue d := d.source.1
    setQueue d q := { d with source.1 := q }
    uninstantiate i d := result status (fun _ => .int 0) (Uninstantiate_function d i) }

def b3 (name : String) (steps : Steps) : Op := (name, fun
  | .int (.ofNat nonce) :: .int (.ofNat counter) :: rest =>
    let src := source "soft" "hard" steps.unit
    script (D := B3.DRBG Queue) { counted with
      instantiate s _ x d := if h : _ then
        result text index ((B3.CTR_DRBG_Instantiate_function steps src d s x h).map id
          (mapStates fun s => { s with reseed_counter := s.reseed_counter + counter }))
        else none
      reseed i _ x d := if h : _ then
        result text (fun _ => .int 0) (B3.CTR_DRBG_Reseed_function steps src d i x h) else none
      generate i n s p x d := if h : _ then
        result text string (B3.CTR_DRBG_Generate_function steps src d i n s p x h) else none }
      ⟨.replicate _ none, {}, .ofNat _ nonce⟩ rest
  | _ => none)

/-- An example takes the first value of `instantiation_nonce` and a number that each instantiation adds to the
reseed counters, so that their limits are reached. -/
def examples : List Op := [
  ("B.1", fun
    | .int (.ofNat nonce) :: .int (.ofNat counter) :: rest =>
      let src := source "soft" "hard" 1
      script (D := B1.DRBG Queue) { counted with
        instantiate s p x d := result text index ((B1.Hash_DRBG_Instantiate_function src d s p x).map id
          (mapStates fun s => { s with reseed_counter := s.reseed_counter + counter }))
        reseed i p x d := result text (fun _ => .int 0) (B1.Hash_DRBG_Reseed_function src d i p x)
        generate i n s p x d := result text string (B1.Hash_DRBG_Generate_function src d i n s p x) }
        ⟨.replicate _ none, {}, .ofNat _ nonce⟩ rest
    | _ => none),
  ("B.2", fun
    | .int _ :: .int (.ofNat counter) :: rest =>
      let src := source "soft" "hard" 1
      script (D := B2.DRBG Queue)
        { queue d := d.source
          setQueue d q := { d with source := q }
          uninstantiate i d := result status (fun _ => .int 0) (Uninstantiate_function d i)
          instantiate s _ x d := result text index ((B2.HMAC_DRBG_Instantiate_function src d s x).map id
          (mapStates fun s => { s with reseed_counter := s.reseed_counter + counter }))
          generate i n s _ _ d := result text string (B2.HMAC_DRBG_Generate_function d i n s) }
        ⟨.replicate _ none, {}⟩ rest
    | _ => none),
  b3 "B.3" B3.steps, b3 "B.4" B4.steps]

/-- The draws, after which the generator fails. -/
def draws (m : Nat) (xs : List Value) (j : Nat) : RandomBits m := do vector? m (← bits? (← xs[j]?))

def ops : List Op :=
  hash "SHA-1" SHA_1 ++ hash "SHA-224" SHA_224 ++ hash "SHA-512/224" SHA_512_224 ++ hash "SHA-256" SHA_256 ++
  hash "SHA-512/256" SHA_512_256 ++ hash "SHA-384" SHA_384 ++ hash "SHA-512" SHA_512 ++
  hash "SHA3-224" (sha3 144 28 440 Fips202.SHA3_224) ++ hash "SHA3-256" (sha3 136 32 440 Fips202.SHA3_256) ++
  hash "SHA3-384" (sha3 104 48 888 Fips202.SHA3_384) ++ hash "SHA3-512" (sha3 72 64 888 Fips202.SHA3_512) ++
  cipher "AES-128" AES_128 ++ cipher "AES-192" AES_192 ++ cipher "AES-256" AES_256 ++
  -- The lengths of TDEA, for the limits in its column.
  cipher "64-168" { blocklen := 64, keylen := 168, Block_Encrypt _ x := x } ++ examples ++ [
  ("parts", fun
    | [.bits V, .int (.ofNat a), .int (.ofNat b)] =>
      if h : _ then some [.bits (leftmost V a (by omega)), .bits (rightmost V a (by omega)), .bits (select V a b h)]
      else some [.fail]
    | _ => none),
  ("integer", fun
    | [.bits x] => some [.int (Bitstring_to_integer x)]
    | [.bytes x] => some [.int (Byte_string_to_integer x)]
    | _ => none),
  ("string", fun
    | [.int (.ofNat x), .int (.ofNat n)] => some [.int (binaryLength x),
      if h : _ then .bits (Integer_to_bitstring x n h) else .fail,
      if h : _ then .bytes (Integer_to_byte_string x n h) else .fail]
    | _ => none),
  ("strengths", fun
    | [.int (.ofNat a), .int (.ofNat b)] => some (.int (Security_strength_of_output a b) ::
      (if h : _ then .int (lowestStrength a h) else .fail) :: (possibleStrengths b).map fun s : Nat => .int s)
    | _ => none),
  ("inRange", fun
    | [.int a, .int b, .int (.ofNat x)] => some [if h : _ then .int (inRange a b ⟨x, h⟩) else .fail]
    | _ => none),
  ("simpleDiscard", fun
    | .int (.ofNat (r + 1)) :: xs => do some [(← simpleDiscard (r + 1) (draws _ xs)).elim .fail (.int ·.val)]
    | _ => none),
  ("complexDiscard", fun
    | .int (.ofNat (r + 1)) :: .int (.ofNat (t + 1)) :: xs => do
      some ((← complexDiscard (r + 1) (t + 1) (draws _ xs)).elim [.fail] (·.toList.map (.int ·.val)))
    | _ => none),
  ("simpleModular", fun
    | .int (.ofNat (r + 1)) :: .int (.ofNat s) :: xs =>
      some [if h : _ then (simpleModular (r + 1) s (draws _ xs 0) h).elim .fail (.int ·.val) else .fail]
    | _ => none)]

end Run.Sp80090aSecond
