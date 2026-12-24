import Run.Modes
import Standards.Fips202.Fast
import Standards.Sp80090a.Requirements

/-!
Strings may be given as bits or as bytes, and a result of whole bytes is shown as bytes.

The operation `DRBG-NAME` takes the limits of an implementation, the number of internal states and a sequence of
commands. A string that stands alone joins the queue of the randomness source, and so do -1 and -2, which stand for
ERROR_FLAG and CATASTROPHIC_ERROR_FLAG. A command shows the arguments of its calls to the source and then its result.
The operation `example` does the same for Appendix B, from the number of the example and its nonce.
-/
namespace Run.Sp80090a
open Standards Standards.Sp80090a
open Modes (bits)

def string (x : Bits) : Value :=
  match vector? (8 * (x.length / 8)) x with
  | some v => .bytes (bytesOfBitsMsb v)
  | none => .bits x

def vec (n : Nat) (x : Value) : Option (Vector Bool n) := do vector? n (← bits x)

/-- The bits of each byte in the other order. -/
def turn : Bits → Bits
  | a :: b :: c :: d :: e :: f :: g :: h :: r => h :: g :: f :: e :: d :: c :: b :: a :: turn r
  | r => r.reverse

/-- SHA-3 on bytes whose bits are numbered as in FIPS 180-4. Table 2 has no such column, but ACVP has vectors. -/
def sha3 (B L : Nat) (f : Bits → Vector Bool (8 * L)) : Fips198.HashFunction B L :=
  fun M _ => first _ (bitsOfBytesMsb (bytesOfBitsLsb (f (turn M))))

def hashes : List (String × ApprovedHash) := [("SHA-1", SHA1), ("SHA-224", SHA224), ("SHA-256", SHA256),
  ("SHA-384", SHA384), ("SHA-512", SHA512), ("SHA-512/224", SHA512_224), ("SHA-512/256", SHA512_256),
  ("SHA3-224", ⟨144, 28, 440, @sha3 144 28 Fips202.SHA3_224, by decide⟩),
  ("SHA3-256", ⟨136, 32, 440, @sha3 136 32 Fips202.SHA3_256, by decide⟩),
  ("SHA3-384", ⟨104, 48, 888, @sha3 104 48 Fips202.SHA3_384, by decide⟩),
  ("SHA3-512", ⟨72, 64, 888, @sha3 72 64 Fips202.SHA3_512, by decide⟩)]

/-- A cipher for the first column of Table 3, given by a table of keys, inputs and outputs. -/
def tabled (table : Bits) : BlockCipher :=
  let rows := (List.finRange _).map fun i => (block 296 table i).toList
  ⟨64, 168, fun K X => ((rows.find? (·.take 232 = K.toList ++ X.toList)).bind fun r => vector? 64 (r.drop 232)).getD
    (zeros 64), by decide⟩

def cipher : Value → Option BlockCipher
  | .int 128 => AES_128 | .int 192 => AES_192 | .int 256 => AES_256
  | table => tabled <$> bits table

def counter (E : BlockCipher) (n : Nat) : Option (CounterLength E) := if h : _ then some ⟨n, h⟩ else none

instance : DecidablePred Table2 := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))
instance {E c d} : DecidablePred (Table3 E c d) := fun _ => by unfold Table3; infer_instance

def limits : List Value → Option (Limits × List Value)
  | .int (.ofNat s) :: .int p :: .int (.ofNat a) :: .int (.ofNat b) :: .int (.ofNat c) :: .int (.ofNat d) ::
      .int (.ofNat e) :: .int (.ofNat f) :: rest =>
    if h : _ ∧ _ then some (⟨s, p = 1, a, b, c, d, e, f, h.1, h.2⟩, rest) else none
  | _ => none

/-- The answers still to come, and the arguments of the calls so far. -/
abbrev Queue := List Value × List Value

def source (unit : Nat) : Source unit Queue := fun entropy lo hi p (queue, log) =>
  let answer := match queue.head? with
    | some (.int (-2)) => .error .CATASTROPHIC_ERROR_FLAG
    | some x => match bits x with
      | some X => if h : _ then .ok ⟨X, h⟩ else .error .ERROR_FLAG
      | none => .error .ERROR_FLAG
    | none => .error .ERROR_FLAG
  (answer, queue.tail, log ++ [.int entropy, .int lo, .int hi, .int p.toNat])

def status {α : Type} (f : α → Value) : Except Flag α → Value
  | .ok x => f x
  | .error .ERROR_FLAG => .int (-1)
  | .error .CATASTROPHIC_ERROR_FLAG => .int (-2)

partial def script {M : Mechanism} {k : Nat} (G : Guarded M k Queue) (commands : List Value) : Option (List Value) :=
  let input (x : Value) : Option {X : Bits // M.unit ∣ X.length} := do
    let X ← bits x
    if h : _ then some ⟨X, h⟩ else none
  let nonce (x : Value) : Option (Input M.unit 0 M.max_nonce_length) := do
    let X ← bits x
    if h : _ then some ⟨X, h⟩ else none
  let next {α : Type} (f : α → Value) (r : Except Flag α × Guarded M k Queue) (rest : List Value) :
      Option (List Value) := do
    some (r.2.source.2 ++ status f r.1 :: (← script {r.2 with source := (r.2.source.1, [])} rest))
  match commands with
  | [] => some []
  | .int 1 :: n :: .int (.ofNat s) :: .int p :: x :: rest => do
    let (n, x) := (← nonce n, ← input x)
    next (.int ·.val) (G.perform (Instantiate_function (source _) · n s (p = 1) x x.2)) rest
  | .int 2 :: .int (.ofNat i) :: .int p :: x :: rest => do
    let x ← input x
    next (fun _ => .int 0) (G.perform (Reseed_function (source _) · i (p = 1) x x.2)) rest
  | .int 3 :: .int (.ofNat i) :: .int (.ofNat n) :: .int (.ofNat s) :: .int p :: x :: rest => do
    let x ← input x
    next (string ·.toList) (G.perform (Generate_function (source _) · i n s (p = 1) x x.2)) rest
  -- The same, without showing the bits.
  | .int 4 :: .int (.ofNat i) :: .int (.ofNat n) :: .int (.ofNat s) :: .int p :: x :: rest => do
    let x ← input x
    next (fun _ => .int 0) (G.perform (Generate_function (source _) · i n s (p = 1) x x.2)) rest
  | .int 5 :: .int (.ofNat i) :: .int (.ofNat n) :: .int (.ofNat s) :: .int p :: x :: rest => do
    let x ← input x
    next (·.elim .fail (string ·.toList)) (G.perform (Generate_function_without_reseed · i n s (p = 1) x x.2)) rest
  | .int 6 :: .int (.ofNat i) :: rest =>
    let (r, D) := Uninstantiate_function G.toDRBG i
    next (fun _ => .int 0) (r, {G with toDRBG := D}) rest
  -- The nonce has `n` bits for each byte of the security strength.
  | .int 7 :: .int (.ofNat n) :: .int (.ofNat s) :: .int p :: x :: rest => do
    let x ← input x
    next (.int ·.val)
      (G.perform (Instantiate_function (withNonce (source _) (n * · / 8)) · ⟨[], by simp⟩ s (p = 1) x x.2)) rest
  | .int 8 :: .int a :: .int b :: rest => next (fun _ => .int 0) (G.known_answer_test a b) rest
  | .int 9 :: rest => script G.intervene rest
  | .int 12 :: n :: .int (.ofNat s) :: .int p :: x :: rest => do
    let (n, x) := (← nonce n, ← input x)
    if h : k = 1 then
      next (fun _ => .int 0) (G.perform fun D =>
        (Instantiate_function_without_handle (source _) (h ▸ D) n s (p = 1) x x.2).map id (h ▸ ·)) rest
    else none
  | x :: rest => script {G with source := (G.source.1 ++ [x], G.source.2)} rest

def start (M : Option Mechanism) : List Value → Option (List Value)
  | .int (.ofNat k) :: commands => match M with
    | some M => script (M := M) ⟨⟨.replicate k none, [], []⟩, false⟩ commands
    | none => some [.fail]
  | _ => none

def generated {n : Nat} {W : Type} (f : W → List Value) : Option (Vector Bool n × W) → List Value
  | some (x, W) => string x :: f W
  | none => [.fail]

def ofHash (name : String) (H : ApprovedHash) : List Op :=
  let hashState (W : Hash_DRBG.State H) : List Value := [string W.V, string W.C, .int W.reseed_counter]
  let hmacState (W : HMAC_DRBG.State H) : List Value := [string W.V, string W.Key, .int W.reseed_counter]
  [("sizes-" ++ name, fun | [] => some [.int H.B, .int H.outlen, .int H.seedlen] | _ => none),
  ("Hash_df-" ++ name, fun
    | [x, .int (.ofNat n)] => do
      let x ← bits x
      if h : _ then some [string (Hash_df H x n h)] else some [.fail]
    | _ => none),
  ("Hashgen-" ++ name, fun | [.int (.ofNat n), V] => do some [string (Hashgen H n (← vec _ V))] | _ => none),
  ("Hash-instantiate-" ++ name, fun
    | [e, n, p] => do
      let (e, n, p) := (← bits e, ← bits n, ← bits p)
      if h : _ then some (hashState (Hash_DRBG_Instantiate_algorithm H e n p h)) else none
    | _ => none),
  ("Hash-reseed-" ++ name, fun
    | [V, C, .int (.ofNat c), e, a] => do
      let (e, a) := (← bits e, ← bits a)
      if h : _ then some (hashState (Hash_DRBG_Reseed_algorithm H ⟨← vec _ V, ← vec _ C, c⟩ e a h)) else none
    | _ => none),
  ("Hash-generate-" ++ name, fun
    | [.int (.ofNat r), V, C, .int (.ofNat c), .int (.ofNat n), a] => do
      let a ← bits a
      if h : _ then some (generated hashState (Hash_DRBG_Generate_algorithm H r ⟨← vec _ V, ← vec _ C, c⟩ n a h))
      else none
    | _ => none),
  ("HMAC-update-" ++ name, fun
    | [x, K, V] => do
      let x ← bits x
      if h : _ then
        let (K, V) := HMAC_DRBG_Update H x (← vec _ K) (← vec _ V) h
        some [string K, string V]
      else none
    | _ => none),
  ("HMAC-instantiate-" ++ name, fun
    | [e, n, p] => do
      let (e, n, p) := (← bits e, ← bits n, ← bits p)
      if h : _ then some (hmacState (HMAC_DRBG_Instantiate_algorithm H e n p h)) else none
    | _ => none),
  ("HMAC-reseed-" ++ name, fun
    | [V, K, .int (.ofNat c), e, a] => do
      let (e, a) := (← bits e, ← bits a)
      if h : _ then some (hmacState (HMAC_DRBG_Reseed_algorithm H ⟨← vec _ V, ← vec _ K, c⟩ e a h)) else none
    | _ => none),
  ("HMAC-generate-" ++ name, fun
    | [.int (.ofNat r), V, K, .int (.ofNat c), .int (.ofNat n), a] => do
      let a ← bits a
      if h : _ then some (generated hmacState (HMAC_DRBG_Generate_algorithm H r ⟨← vec _ V, ← vec _ K, c⟩ n a h))
      else none
    | _ => none),
  ("DRBG-Hash-" ++ name, fun args => do
    let (P, rest) ← limits args
    start (if h : _ then some (Hash_DRBG H P h) else none) rest),
  ("DRBG-HMAC-" ++ name, fun args => do
    let (P, rest) ← limits args
    start (if h : _ then some (HMAC_DRBG H P h) else none) rest)]

/-- The first arguments are the cipher and `ctr_len`. -/
def ctr (name : String) (f : (E : BlockCipher) → CounterLength E → List Value → Option (List Value)) : Op :=
  (name, fun
    | E :: .int (.ofNat c) :: rest => do
      let E ← cipher E
      match counter E c with
      | some c => f E c rest
      | none => some [.fail]
    | _ => none)

def ctrState {E : BlockCipher} (W : CTR_DRBG.State E) : List Value := [string W.V, string W.Key, .int W.reseed_counter]

def ofCipher : List Op := [
  ("column", fun
    | [.int (.ofNat b), .int (.ofNat k)] =>
      let E : Option BlockCipher := if h : _ then some ⟨b, k, fun _ X => X, h⟩ else none
      some [E.elim .fail (.int ·.seedlen)]
    | _ => none),
  ("BCC", fun
    | [E, K, x] => do
      let (E, x) := (← cipher E, ← bits x)
      if h : _ then some [string (BCC E (← vec _ K) x h)] else some [.fail]
    | _ => none),
  ("df-pad", fun
    | [E, x] => do
      let (E, x) := (← cipher E, ← bits x)
      if h : _ then some [string (Block_Cipher_df.pad E x h)] else none
    | _ => none),
  ("Block_Cipher_df", fun
    | [E, x, .int (.ofNat n)] => do
      let (E, x) := (← cipher E, ← bits x)
      if h : _ then some [(Block_Cipher_df E x n h).elim (.int (-1)) (string ·)] else some [.fail]
    | _ => none),
  ("padded", fun
    | [E, x] => do
      let (E, x) := (← cipher E, ← bits x)
      if h : _ then some [string (padded E x h)] else some [.fail]
    | _ => none),
  ctr "increment" fun E c => fun | [V] => do some [string (increment E c (← vec _ V))] | _ => none,
  ctr "CTR-update" fun E c => fun
    | [x, K, V] => do
      let (K, V) := CTR_DRBG_Update E c (← vec _ x) (← vec _ K) (← vec _ V)
      some [string K, string V]
    | _ => none,
  ctr "CTR-instantiate" fun E c => fun
    | [e, p] => do
      let p ← bits p
      if h : _ then some (ctrState (CTR_DRBG_Instantiate_algorithm E c (← vec _ e) p h)) else some [.fail]
    | [e, n, p] => do
      let (e, n, p) := (← bits e, ← bits n, ← bits p)
      if h : _ then some (ctrState (CTR_DRBG_Instantiate_algorithm_df E c e n p h)) else some [.fail]
    | _ => none,
  ctr "CTR-reseed" fun E c => fun
    | [.int 0, V, K, .int (.ofNat i), e, a] => do
      let a ← bits a
      if h : _ then some (ctrState (CTR_DRBG_Reseed_algorithm E c ⟨← vec _ V, ← vec _ K, i⟩ (← vec _ e) a h))
      else some [.fail]
    | [.int 1, V, K, .int (.ofNat i), e, a] => do
      let (e, a) := (← bits e, ← bits a)
      if h : _ then some (ctrState (CTR_DRBG_Reseed_algorithm_df E c ⟨← vec _ V, ← vec _ K, i⟩ e a h))
      else some [.fail]
    | _ => none,
  ctr "CTR-generate" fun E c => fun
    | [.int 0, .int (.ofNat r), V, K, .int (.ofNat i), .int (.ofNat n), a] => do
      let a ← bits a
      if h : _ then some (generated ctrState (CTR_DRBG_Generate_algorithm E c r ⟨← vec _ V, ← vec _ K, i⟩ n a h))
      else some [.fail]
    | [.int 1, .int (.ofNat r), V, K, .int (.ofNat i), .int (.ofNat n), a] => do
      let a ← bits a
      if h : _ then some (generated ctrState (CTR_DRBG_Generate_algorithm_df E c r ⟨← vec _ V, ← vec _ K, i⟩ n a h))
      else some [.fail]
    | _ => none,
  ctr "Table3" fun E c => fun
    | .int d :: args => do some [.bits [Table3 E c (d = 1) (← limits args).1]]
    | _ => none,
  ctr "DRBG-CTR" fun E c args => do
    let (P, rest) ← limits args
    start (if h : _ then some (CTR_DRBG E c P h) else none) rest,
  ctr "DRBG-CTR-df" fun E c args => do
    let (P, rest) ← limits args
    start (if h : _ then some (CTR_DRBG_df E c P h) else none) rest]

/-- The functions of an example in Appendix B, with a nonce in `ν`, and ways to set and read the reseed counter. -/
structure Example (M : Mechanism) (k : Nat) (ν : Type) where
  instantiate : DRBG M k Queue → ν → Nat → Bool → (x : Bits) → M.unit ∣ x.length →
    (Except Flag (Fin k) × DRBG M k Queue) × ν
  reseed : DRBG M k Queue → Nat → Bool → (x : Bits) → M.unit ∣ x.length → Except Flag Unit × DRBG M k Queue
  generate : DRBG M k Queue → Nat → Nat → Nat → Bool → (x : Bits) → M.unit ∣ x.length →
    Except Flag Value × DRBG M k Queue
  nonce : ν → Bits
  count : M.WorkingState → Nat → M.WorkingState
  counter : M.WorkingState → Nat

partial def Example.script {M : Mechanism} {k : Nat} {ν : Type} (X : Example M k ν) (D : DRBG M k Queue) (n : ν)
    (commands : List Value) : Option (List Value) :=
  let input (x : Value) : Option {X : Bits // M.unit ∣ X.length} := do
    let X ← bits x
    if h : _ then some ⟨X, h⟩ else none
  let next (r : List Value) (D : DRBG M k Queue) (n : ν) (rest : List Value) : Option (List Value) := do
    some (D.source.2 ++ r ++ (← X.script {D with source := (D.source.1, [])} n rest))
  match commands with
  | [] => some []
  | .int 1 :: .int (.ofNat s) :: .int p :: x :: rest => do
    let x ← input x
    let ((r, D), n) := X.instantiate D n s (p = 1) x x.2
    next [status (.int ·.val) r, string (X.nonce n)] D n rest
  | .int 2 :: .int (.ofNat i) :: .int p :: x :: rest => do
    let x ← input x
    let (r, D) := X.reseed D i (p = 1) x x.2
    next [status (fun _ => .int 0) r] D n rest
  | .int 3 :: .int (.ofNat i) :: .int (.ofNat l) :: .int (.ofNat s) :: .int p :: x :: rest => do
    let x ← input x
    let (r, D) := X.generate D i l s (p = 1) x x.2
    next [status id r] D n rest
  | .int 6 :: .int (.ofNat i) :: rest =>
    let (r, D) := Uninstantiate_function D i
    next [status (fun _ => .int 0) r] D n rest
  | .int 10 :: .int (.ofNat i) :: .int (.ofNat c) :: rest => do
    let (i, s) ← D.obtain i
    X.script (D.set i (some {s with working_state := X.count s.working_state c})) n rest
  | .int 11 :: .int (.ofNat i) :: rest => do
    let (_, s) ← D.obtain i
    next [.int (X.counter s.working_state), .int s.security_strength, .int s.prediction_resistance_flag.toNat] D n rest
  | x :: rest => X.script {D with source := (D.source.1 ++ [x], D.source.2)} n rest

def shown {n : Nat} {τ : Type} (r : Except Flag (Vector Bool n) × τ) : Except Flag Value × τ :=
  (r.1.map (string ·), r.2)

def b1 : Example B1.M 10 (Vector Bool 32) where
  instantiate D n s p x _ := B1.Hash_DRBG_Instantiate_function (source _) D n s p x
  reseed D i p x _ := B1.Hash_DRBG_Reseed_function (source _) D i p x
  generate D i n s p x _ := shown (B1.Hash_DRBG_Generate_function (source _) D i n s p x)
  nonce := (·.toList)
  count W c := {(W : Hash_DRBG.State SHA1) with reseed_counter := c}
  counter := Hash_DRBG.State.reseed_counter

def b2 : Example B2.M 3 Unit where
  instantiate D _ s _ x _ := (B2.HMAC_DRBG_Instantiate_function (source _) D s x, ())
  reseed D _ _ _ _ := (.error .ERROR_FLAG, D)
  generate D i n s _ _ _ := (B2.HMAC_DRBG_Generate_function D i n s).map (·.map (·.elim .fail (string ·))) id
  nonce _ := []
  count W c := {(W : HMAC_DRBG.State SHA256) with reseed_counter := c}
  counter := HMAC_DRBG.State.reseed_counter

def b3 (M : Mechanism) (step : Input M.unit 0 M.max_nonce_length → Input M.unit 0 M.max_nonce_length)
    (count : M.WorkingState → Nat → M.WorkingState) (counter : M.WorkingState → Nat) :
    Example M 5 (Input M.unit 0 M.max_nonce_length) where
  instantiate D n s _ x h := B3.CTR_DRBG_Instantiate_function (source _) D step n s x h
  reseed D i p x h := B3.CTR_DRBG_Reseed_function (source _) D i p x h
  generate D i n s p x h := shown (B3.CTR_DRBG_Generate_function (source _) D i n s p x h)
  nonce := (·.val)
  count := count
  counter := counter

def ofExamples : List Op :=
  let empty {M k} : DRBG M k Queue := ⟨.replicate k none, [], []⟩
  let count (W : CTR_DRBG.State AES_128) (c : Nat) := {W with reseed_counter := c}
  let counter (W : CTR_DRBG.State AES_128) := W.reseed_counter
  [("example", fun
    | .int 1 :: n :: commands => do b1.script empty (← vec 32 n) commands
    | .int 2 :: _ :: commands => b2.script empty () commands
    | .int 3 :: n :: commands => do
      (b3 B3.M B3.incremented count counter).script empty ⟨← vec 32 n, by simp [B3.M]⟩ commands
    | .int 4 :: _ :: commands => (b3 B4.M B4.null count counter).script empty ⟨[], by simp⟩ commands
    | _ => none),
  ("example-values", fun
    | [.int i] =>
      let M := if i = 1 then B1.M else if i = 2 then B2.M else if i = 3 then B3.M else B4.M
      some ([M.highest_supported_security_strength, M.prediction_resistance_supported.toNat, M.max_length,
        M.max_nonce_length, M.max_personalization_string_length, M.max_additional_input_length,
        M.max_number_of_bits_per_request, M.reseed_interval, M.unit, M.min_length 112].map fun n : Nat => .int n)
    | _ => none)]

/-- The draws of `m` bits that a string holds. The generator fails after them, which is shown as -1. -/
def draws (m : Nat) (x : Bits) (j : Nat) : Option (Vector Bool m) := vector? m ((x.drop (m * j)).take m)

instance (x) : Decidable (RecommendedUse x) := by unfold RecommendedUse; infer_instance
instance (x) : Decidable (RecommendedPersonalization x) := by unfold RecommendedPersonalization; infer_instance
instance (x y) : Decidable (PermittedSeed x y) := by unfold PermittedSeed; infer_instance
instance (s r) : Decidable (PermittedPurposes s r) := by unfold PermittedPurposes; infer_instance
instance (s) (h : Rat) : Decidable (PermittedEntropy s h) := inferInstanceAs (Decidable (_ ≤ _))
instance (s) (h : Rat) : Decidable (PermittedNonceEntropy s h) := inferInstanceAs (Decidable (_ ≤ _))
instance (x) : Decidable (PermittedNonces x) := by unfold PermittedNonces; infer_instance
instance (s r) : Decidable (PermittedSecret s r) := inferInstanceAs (Decidable (_ ≤ _))
instance (x y) : Decidable (PermittedEntropyInput x y) := by unfold PermittedEntropyInput; infer_instance
instance (s r) : Decidable (PermittedSourceStrength s r) := inferInstanceAs (Decidable (_ ≤ _))
instance (x) : Decidable (PermittedFunctions x) := by unfold PermittedFunctions; infer_instance
instance (x) : Decidable (PermittedBoundary x) := by unfold PermittedBoundary; infer_instance
instance (c x) : Decidable (PermittedNonceUse c x) := by unfold PermittedNonceUse; infer_instance
instance (s r) : Decidable (PermittedProtection s r) := inferInstanceAs (Decidable (_ ≤ _))
instance (s) (h : Rat) : Decidable (PermittedJointEntropy s h) := inferInstanceAs (Decidable (_ ≤ _))
instance (x y z) : Decidable (PermittedSeparation x y z) := by unfold PermittedSeparation; infer_instance
instance (p x) : Decidable (PermittedSource p x) := by unfold PermittedSource; infer_instance
instance (P s) : Decidable (PermittedHighest P s) := inferInstanceAs (Decidable (_ ≤ _))
instance (s r) : Decidable (PermittedPrimitive s r) := inferInstanceAs (Decidable (_ ≤ _))
instance (f d) : Decidable (PermittedDerivation f d) := by unfold PermittedDerivation; infer_instance
instance (H n) : Decidable (PermittedMaximum H n) := inferInstanceAs (Decidable (_ ≤ _))
instance (x y) : Decidable (PermittedValidation x y) := by unfold PermittedValidation; infer_instance
instance (x y) : Decidable (PermittedHealthTests x y) := by unfold PermittedHealthTests; infer_instance
instance (P a s p) : Decidable (PermittedInstantiateTests P a s p) := by unfold PermittedInstantiateTests; infer_instance
instance (x y) : Decidable (RecommendedOnDemand x y) := by unfold RecommendedOnDemand; infer_instance
instance (P x) : Decidable (PermittedRequestTests P x) := by unfold PermittedRequestTests; infer_instance

/-- The functions of 7.4 whose bits are set, in the order of its items. -/
def functions (x : Bits) : List MechanismFunction :=
  (([.instantiate, .generate, .reseed, .uninstantiate, .health_test].zip x).filter (·.2)).map (·.1)

def naturals (x : List Value) : Option (List Nat) := x.mapM fun | .int (.ofNat r) => some r | _ => none

def requirements : List Op := [
  ("required", fun
    | [.int (.ofNat s), .int (.ofNat r)] =>
      some [.bits [PermittedSourceStrength s r, PermittedProtection s r, PermittedPrimitive s r]]
    | _ => none),
  ("functions", fun | [.bits x] => some [.bits [PermittedFunctions (functions x), PermittedBoundary (functions x)]] | _ => none),
  ("nonce-use", fun | [.int c, x] => do some [.bits [PermittedNonceUse (c = 1) (← bits x)]] | _ => none),
  ("joint-entropy", fun
    | [.int (.ofNat s), .int a, .int b] => some [.bits [PermittedJointEntropy s (a / b : Rat)]]
    | _ => none),
  ("separation", fun
    | x :: y :: z => do some [.bits [PermittedSeparation (← bits x) (← bits y) (← z.mapM bits)]]
    | _ => none),
  -- An entropy source, an NRBG, and a DRBG with and without access to one.
  ("source", fun
    | [.int p] => some [.bits ([.entropy_source, .NRBG, .DRBG true, .DRBG false].map (PermittedSource (p = 1) ·))]
    | _ => none),
  ("highest", fun | .int (.ofNat s) :: args => do some [.bits [PermittedHighest (← limits args).1 s]] | _ => none),
  ("derivation", fun | [.int f, .int d] => some [.bits [PermittedDerivation (f = 1) (d = 1)]] | _ => none),
  ("function-tests", fun
    | [.bits x, .bits y] =>
      let (x, y) := (functions x, functions y)
      some [.bits [PermittedValidation x y, PermittedHealthTests x y, RecommendedOnDemand x y]]
    | _ => none),
  ("instantiate-tests", fun
    | .int (.ofNat s) :: .int (.ofNat t) :: .bits p :: args => do
      let (P, available) ← limits args
      some [.bits [PermittedInstantiateTests P (← naturals available) [s, t] p]]
    | _ => none),
  ("request-tests", fun | .bits x :: args => do some [.bits [PermittedRequestTests (← limits args).1 x]] | _ => none)] ++
  hashes.map fun (name, H) =>
    ("maximum-" ++ name, fun | [.int (.ofNat n)] => some [.bits [PermittedMaximum H n]] | _ => none)

def ops : List Op := hashes.flatMap (fun (name, H) => ofHash name H) ++ ofCipher ++ ofExamples ++ requirements ++ [
  ("leftmost", fun | [.bits V, .int (.ofNat a)] => some [if h : _ then .bits (leftmost V a h) else .fail] | _ => none),
  ("rightmost", fun | [.bits V, .int (.ofNat a)] => some [if h : _ then .bits (rightmost V a h) else .fail] | _ => none),
  ("select", fun
    | [.bits V, .int (.ofNat a), .int (.ofNat b)] => some [if h : _ then .bits (select V a b h) else .fail]
    | _ => none),
  ("byte", fun | [.bytes [b]] => some [.bits (byte b)] | _ => none),
  ("to-integer", fun
    | [.bits x] => some [.int (Bitstring_to_integer x)]
    | [.bytes x] => some [.int (Byte_string_to_integer x)]
    | _ => none),
  ("binary-length", fun | [.int (.ofNat x)] => some [.int (binary_length x)] | _ => none),
  ("to-strings", fun
    | [.int (.ofNat n), .int (.ofNat x)] => some [if h : _ then .bits (Integer_to_bitstring n x h) else .fail,
      if h : _ then .bytes (Integer_to_byte_string n x h) else .fail, .bits (bitsMod x n)]
    | _ => none),
  ("strengths", fun | [] => some (strengths.map fun s : Nat => .int s) | _ => none),
  ("output-strength", fun
    | [.int (.ofNat n), .int (.ofNat s)] => some [.int (Security_strength_of_output n s)]
    | _ => none),
  ("use", fun | [x] => do some [.bits [RecommendedUse (← bits x)]] | _ => none),
  ("personalization", fun x => do some [.bits [RecommendedPersonalization (← x.mapM bits)]]),
  ("seed", fun | x :: y => do some [.bits [PermittedSeed (← bits x) (← y.mapM bits)]] | _ => none),
  ("purposes", fun
    | .int (.ofNat s) :: x => do some [.bits [PermittedPurposes s (← x.mapM fun | .int (.ofNat r) => some r | _ => none)]]
    | _ => none),
  -- The entropy is a fraction.
  ("entropy", fun
    | [.int (.ofNat s), .int a, .int b] =>
      some [.bits [PermittedEntropy s (a / b : Rat), PermittedNonceEntropy s (a / b : Rat)]]
    | _ => none),
  ("nonces", fun x => do some [.bits [PermittedNonces (← x.mapM bits)]]),
  ("secret", fun | [.int (.ofNat s), .int (.ofNat r)] => some [.bits [PermittedSecret s r]] | _ => none),
  ("tested", fun | x :: y => do some [.bits [PermittedEntropyInput (← bits x) (← y.mapM bits)]] | _ => none),
  ("limits", fun args => some [if (limits args).isSome then .int 1 else .fail]),
  ("hash-column", fun
    | [.int (.ofNat B), .int (.ofNat L), .int (.ofNat s)] =>
      let H : Option ApprovedHash := if h : _ then some ⟨B, L, s, fun _ _ => zeros _, h⟩ else none
      some [H.elim .fail (.int ·.outlen)]
    | _ => none),
  ("Table2", fun args => do some [.bits [Table2 (← limits args).1]]),
  ("simple-discard", fun
    | [.int (.ofNat r), .bits x] =>
      if h : _ then do some [(← simple_discard r (draws _ x) (h := h)).elim (.int (-1)) (.int ·.val)] else some [.fail]
    | _ => none),
  ("complex-discard", fun
    | [.int (.ofNat r), .int (.ofNat t), .bits x] =>
      if h : _ then do
        some ((← complex_discard r t (draws _ x) (h := h)).elim [.int (-1)] (·.toList.map fun a : Fin r => .int a.val))
      else some [.fail]
    | _ => none),
  ("simple-modular", fun
    | [.int (.ofNat r), .int (.ofNat s), .bits x] =>
      if h : _ then some [(simple_modular r s (vector? _ x) h).elim (.int (-1)) (.int ·.val)] else some [.fail]
    | _ => none),
  ("shifted", fun
    | [.int a, .int b, .int (.ofNat x)] => some [if h : _ then .int (shifted a b ⟨x, h⟩) else .fail]
    | _ => none)]

end Run.Sp80090a
