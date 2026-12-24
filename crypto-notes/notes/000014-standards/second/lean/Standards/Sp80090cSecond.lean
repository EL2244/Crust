import Standards.Fips202.Fast
import Standards.Sp80038b
import Standards.Sp80090a

/-!
# SP 800-90C, Recommendation for Random Bit Generator Constructions (September 2025), second text

Every process in this document is a sequence of the calls of Figure 3 that ends at the first status other than
SUCCESS. So a process is a `Plan`, a tree of calls, and whatever answers calls is a `Device`. A construction
builds a device from a DRBG of SP 800-90A and the device that is its randomness source.
-/
namespace Standards.Sp80090cSecond
open Sp80090a (Flag Mechanism DRBG ApprovedHash BlockCipher CounterLength Limits)
open Sp80090a.Flag

/-! ## 2 General information -/

/-- 2.1: a string has full entropy if its entropy per bit is at least `1 - 2⁻³²`. -/
def FullEntropy (length : Nat) (entropy : Rat) : Prop := length * (1 - 2 ^ (-32 : Int)) ≤ entropy

def strengths : List Nat := [128, 192, 256]

/-- 2.3. -/
structure EntropySource where
  physical : Bool
  ES_len : Nat
  ES_entropy : Rat

inductive Method
  | Method_1
  | Method_2
  deriving DecidableEq

open Method

def Method.counts (method : Method) (source : EntropySource) : Bool := method = Method_2 ∨ source.physical

/-- 2.6: item 10. -/
inductive Response (ES_len : Nat)
  | output (bits : Vector Bool ES_len)
  | failure
  | unavailable

/-- 2.6: one response of one of the sources `S`. -/
abbrev Event {m : Nat} (S : Fin m → EntropySource) := (i : Fin m) × Response (S i).ES_len

section
variable {m : Nat} {S : Fin m → EntropySource}

def Event.bits : Event S → Bits
  | ⟨_, .output bits⟩ => bits
  | _ => []

def Event.entropy (method : Method) : Event S → Rat
  | ⟨i, .output _⟩ => if method.counts (S i) then (S i).ES_entropy else 0
  | _ => 0

def Event.fails : Event S → Bool
  | ⟨_, .failure⟩ => true
  | _ => false

/-- 2.6: items 7 and 8. -/
def concatenation (T : List (Event S)) : Bits := T.flatMap Event.bits

def entropy (method : Method) (T : List (Event S)) : Rat := (T.map (Event.entropy method)).sum

end

/-- Figure 3. -/
inductive Call
  | DRBG_Instantiate (requested_instantiation_security_strength : Nat) (personalization_string : Bits)
  | DRBG_Generate (state_handle requested_number_of_bits requested_security_strength : Nat) (additional_input : Bits)
  | DRBG_Reseed (state_handle : Nat) (additional_input : Bits)
  | Get_entropy_bitstring (bits_of_entropy : Nat) (counting_method : Method) (entropy_source_ID : Option Nat)
  | RBG3_Instantiate (requested_security_strength : Option Nat) (personalization_string : Bits)
  | RBG3_Generate (state_handle requested_number_of_bits : Nat) (additional_input : Bits)
  | Instantiate_sub_DRBG (s : Nat) (personalization_string : Bits)

open Call

/-- 2.8: what a call returns with SUCCESS. -/
abbrev Call.Output : Call → Type
  | DRBG_Instantiate .. | RBG3_Instantiate .. | Instantiate_sub_DRBG .. => Nat
  | DRBG_Generate _ n .. | RBG3_Generate _ n _ => Vector Bool n
  | DRBG_Reseed .. => Unit
  | Get_entropy_bitstring .. => Bits

/-- 2.8: a component with states `σ`. Any other status comes without output. -/
abbrev Device (σ : Type) := (c : Call) → σ → Except Flag c.Output × σ

/-- 2.8: a process returns, refuses with ERROR_FLAG, or makes a call and goes on with its output. -/
inductive Plan (α : Type)
  | done (a : α)
  | refuse
  | call (c : Call) (next : c.Output → Plan α)

def Plan.bind {α β : Type} : Plan α → (α → Plan β) → Plan β
  | done a, f => f a
  | refuse, _ => refuse
  | call c next, f => call c fun x => (next x).bind f

instance : Monad Plan where
  pure := .done
  bind := .bind

def Plan.ask (c : Call) : Plan c.Output := call c done

def Plan.ofOption {α : Type} (x : Option α) : Plan α := x.elim refuse done

/-- 2.8: "If (status ≠ SUCCESS), then return (status, Null)" follows every call. -/
def Plan.run {σ α : Type} (R : Device σ) : Plan α → σ → Except Flag α × σ
  | done a, x => (.ok a, x)
  | refuse, x => (.error ERROR_FLAG, x)
  | call c next, x =>
    match R c x with
    | (.ok output, x) => (next output).run R x
    | (.error status, x) => (.error status, x)

open Plan (ask)

/-- 2.8: a device that offers only some of its functions. -/
def Device.only {σ : Type} (R : Device σ) (offers : Call → Bool) : Device σ :=
  fun c x => if offers c then R c x else (.error ERROR_FLAG, x)

/-- 2.8: a device as a part of a larger state. -/
def Device.inside {σ τ : Type} (R : Device σ) (get : τ → σ) (set : τ → σ → τ) : Device τ :=
  fun c y => (R c (get y)).map id (set y)

def Device.behind {σ : Type} {M : Mechanism} {k : Nat} (R : Device σ) : Device (DRBG M k σ) :=
  R.inside (·.source) fun D source => {D with source}

/-- 2.8.1.2. -/
def ss_key (requested_number_of_bits instantiated_security_strength : Nat) : Nat :=
  if requested_number_of_bits ≥ instantiated_security_strength then instantiated_security_strength
  else requested_number_of_bits

/-- 2.8.1: a DRBG of SP 800-90A, with `keylen + output_len` if it is CTR_DRBG without a derivation function. -/
structure Design where
  M : Mechanism
  seedlen : Option Nat

def Design.CTR_DRBG (E : BlockCipher) (c : CounterLength E) (P : Limits) (h : Sp80090a.Table3 E c false P) : Design :=
  ⟨Sp80090a.CTR_DRBG E c P h, some (E.keylen + E.blocklen)⟩

/-- 2.8.1: CTR_DRBG with a derivation function, Hash_DRBG or HMAC_DRBG. -/
def Design.other (M : Mechanism) : Design := ⟨M, none⟩

inductive Purpose
  | instantiate
  | reseed
  | reseedForFullEntropy

/-- 2.6: item 11, the randomness that a DRBG asks of its source. -/
def Design.amount (d : Design) (purpose : Purpose) (s : Nat) : Nat :=
  match d.seedlen, purpose with
  | some seedlen, _ => seedlen
  | none, .instantiate => 3 * s / 2
  | none, .reseed => s
  | none, .reseedForFullEntropy => s + 64

/-- 2.8.1.4: what replaces the call, given the amount and the security strength. -/
abbrev Seeding := (amount s : Nat) → Plan Bits

def Design.source {σ : Type} (d : Design) (purpose : Purpose) (seeding : Seeding) (R : Device σ) :
    Sp80090a.Source d.M.unit σ := fun s min_length max_length _ =>
  Plan.run R do
    let X ← seeding (d.amount purpose s) s
    if h : d.M.unit ∣ len(X) ∧ min_length ≤ len(X) ∧ len(X) ≤ max_length then return ⟨X, h⟩ else .refuse

/-- 2.8.1: the functions of SP 800-90A without a nonce and without requests for prediction resistance. -/
def Design.drbg {σ : Type} {k : Nat} (d : Design) (seed reseed : Sp80090a.Source d.M.unit σ) :
    Device (DRBG d.M k σ)
  | DRBG_Instantiate s p, D =>
    if h : d.M.unit ∣ len(p) then
      (Sp80090a.Instantiate_function seed D ⟨[], by simp⟩ (max s 128) false p h).map (·.map Fin.val) id
    else (.error ERROR_FLAG, D)
  | DRBG_Generate handle n s a, D =>
    if h : d.M.unit ∣ len(a) then Sp80090a.Generate_function reseed D handle n s false a h else (.error ERROR_FLAG, D)
  | DRBG_Reseed handle a, D =>
    if h : d.M.unit ∣ len(a) then Sp80090a.Reseed_function reseed D handle false a h else (.error ERROR_FLAG, D)
  | _, D => (.error ERROR_FLAG, D)

/-- 2.8.1: every internal state is empty. -/
def uninstantiated {M : Mechanism} {k : Nat} {σ : Type} (D : DRBG M k σ) : DRBG M k σ :=
  {D with internal_state := .replicate k none}

/-! ## 3 Accessing entropy source output -/

section
variable {m : Nat} {S : Fin m → EntropySource}

/-- 3.1: the responses `T` come from the target only, if there is one, and from no counted source that has failed. -/
def Permitted (method : Method) (target : Option Nat) (failed : List (Fin m)) (T : List (Event S)) : Prop :=
  (∀ e ∈ T, (∀ i ∈ target, e.1.val = i) ∧ (method.counts (S e.1) → e.1 ∉ failed)) ∧
  T.Pairwise fun e e' => e.fails → method.counts (S e.1) → e'.1 ≠ e.1

/-- 3.1: the outcome of a process that received the responses `T`, and the sources that have reported a failure. -/
def outcome (bits_of_entropy : Nat) (method : Method) (failed : List (Fin m)) (T : List (Event S)) :
    Except Flag Bits × List (Fin m) :=
  let failed := failed ++ (T.filter Event.fails).map (·.1)
  let used := T.filter (·.1 ∉ failed)
  (if ∀ i, method.counts (S i) → i ∈ failed then .error CATASTROPHIC_ERROR_FLAG
   else if bits_of_entropy ≤ entropy method used then .ok (concatenation used)
   else .error ERROR_FLAG, failed)

/-- 3.1: what is left to the developer, which sources to query and when to stop. -/
abbrev Collector (S : Fin m → EntropySource) (σ : Type) :=
  Nat → (method : Method) → (target : Option Nat) → (failed : List (Fin m)) → σ →
    {T : List (Event S) // Permitted method target failed T} × σ

def entropySources {σ : Type} (collect : Collector S σ) : Device (List (Fin m) × σ)
  | Get_entropy_bitstring n method target, (failed, x) =>
    let (T, x) := collect n method target failed x
    (outcome n method failed T.val).map id (·, x)
  | _, y => (.error ERROR_FLAG, y)

/-- 3.1: the failure of source `i` has been corrected and its tests are passed. -/
def repaired (i : Fin m) (failed : List (Fin m)) : List (Fin m) := failed.filter (· ≠ i)

end

/-- 3.2: a conditioning function with its key, and `none` outside its domain. -/
structure Conditioning where
  output_len : Nat
  apply : Bits → Option (Vector Bool output_len)
  [positive : NeZero output_len]

instance (C : Conditioning) : NeZero C.output_len := C.positive

/-- Table 2: a SHA-3 function on strings whose bytes have the most significant bit first. -/
def SHA3 (B L seedlen : Nat) (f : Bits → Vector Bool (8 * L))
    (column : (8 * L, seedlen) ∈ [(160, 440), (224, 440), (256, 440), (384, 888), (512, 888)] ∧ 64 ≤ B := by decide) :
    ApprovedHash :=
  let turn (X : Bits) : Bits := (List.range (ceilDiv len(X) 8)).flatMap fun i => ((X.drop (8 * i)).take 8).reverse
  ⟨B, L, seedlen, fun X _ => first _ (bitsOfBytesMsb (bytesOfBitsLsb (f (turn X)))), column⟩

inductive HashName
  | SHA_256 | SHA_512_256 | SHA3_256 | SHA_384 | SHA3_384 | SHA_512 | SHA3_512

def HashName.hash : HashName → ApprovedHash
  | SHA_256 => Sp80090a.SHA256
  | SHA_512_256 => Sp80090a.SHA512_256
  | SHA3_256 => SHA3 136 32 440 Fips202.SHA3_256
  | SHA_384 => Sp80090a.SHA384
  | SHA3_384 => SHA3 104 48 888 Fips202.SHA3_384
  | SHA_512 => Sp80090a.SHA512
  | SHA3_512 => SHA3 72 64 888 Fips202.SHA3_512

/-- 3.2.1.2. -/
def Conditioning.Hash (H : ApprovedHash) : Conditioning :=
  {output_len := H.outlen, apply X := if h : _ then some (H.Hash X h) else none}

def Conditioning.HMAC (H : ApprovedHash) (Key : Vector Bool H.outlen) : Conditioning :=
  {output_len := H.outlen, apply X := if h : _ then some (Sp80090a.HMAC H Key X h) else none}

def Conditioning.Hash_df (H : ApprovedHash) : Conditioning :=
  {output_len := H.outlen, apply X := if h : _ then some (Sp80090a.Hash_df H X H.outlen h) else none}

/-- 3.2.1.3. -/
def Conditioning.CMAC (E : BlockCipher) (Key : Vector Bool E.keylen) (h : E.blocklen = 128 := by bound) :
    Conditioning :=
  have : Sp80038b.BlockSize E.blocklen := ⟨by simp [h]⟩
  {output_len := E.blocklen, apply X := some (Sp80038b.CMAC (E.Block_Encrypt Key) X E.blocklen)}

/-- 3.2.1.3: `MAC` is the function of SP 800-90B. -/
def Conditioning.CBC_MAC (E : BlockCipher) (MAC : (X : Bits) → E.blocklen ∣ len(X) → Vector Bool E.blocklen)
    (_h : E.blocklen = 128 := by bound) : Conditioning :=
  {output_len := E.blocklen, apply X := if h : _ then some (MAC X h) else none}

def Conditioning.Block_cipher_df (E : BlockCipher) (_h : E.blocklen = 128 := by bound) : Conditioning :=
  {output_len := E.blocklen, apply X := if h : _ then Sp80090a.Block_Cipher_df E X E.blocklen h else none}

/-- 3.2.1.3: the calls that CTR_DRBG accepts if CBC-MAC conditions its seed material. -/
def withCBC_MAC : Call → Bool
  | DRBG_Instantiate _ X | RBG3_Instantiate _ X | DRBG_Reseed _ X => X = []
  | _ => true

/-- 3.2.2: `v` processes in turn, and the concatenation of their outputs. -/
def blocks {b : Nat} (v : Nat) (block : Fin v → Plan (Vector Bool b)) : Plan (Vector Bool (v * b)) :=
  Vector.flatten <$> Vector.ofFnM block

/-- 3.2.2: as many as fill `n` bits, and the leftmost `n` bits of the concatenation. -/
def fill {b : Nat} [NeZero b] (n : Nat) (block : Fin (ceilDiv n b) → Plan (Vector Bool b)) : Plan (Vector Bool n) :=
  (fun X => first n X.toList (by simpa using le_ceilDiv_mul n b)) <$> blocks _ block

section
variable (C : Conditioning) (n : Nat) (counting_method : Method) (target_entropy_source : Option Nat)

/-- 3.2.2: one output block from `w` bits of entropy. -/
def conditioned (w : Nat) : Plan (Vector Bool C.output_len) := do
  .ofOption (C.apply (← ask (Get_entropy_bitstring w counting_method target_entropy_source)))

/-- 3.2.2.1. -/
def Get_conditioned_input : Plan (Vector Bool (ceilDiv n C.output_len * C.output_len)) :=
  let v := ceilDiv n C.output_len
  blocks v fun i =>
    have : NeZero v := ⟨Nat.ne_zero_of_lt i.isLt⟩
    conditioned C counting_method target_entropy_source (ceilDiv n v)

/-- 3.2.2.2. -/
def Get_conditioned_full_entropy_input : Plan (Vector Bool n) :=
  fill n fun _ => conditioned C counting_method target_entropy_source (C.output_len + 64)

end

/-- 3.2.2.2: `n` bits with full entropy, conditioned or from sources that provide it themselves. -/
def fullEntropyBits (C : Option Conditioning) (n : Nat) (counting_method : Method) : Plan (Vector Bool n) :=
  match C with
  | some C => Get_conditioned_full_entropy_input C n counting_method none
  | none => do
    let X ← ask (Get_entropy_bitstring n counting_method none)
    if h : n ≤ len(X) then return first n X else .refuse

/-! ## 4, 5 and 7 Randomness sources -/

/-- 2.3: the kinds of randomness source, with the inputs of the requests that they are sent. -/
inductive RandomnessSource
  | direct (counting_method : Method)
  | conditioned (C : Conditioning) (counting_method : Method)
  | fullEntropy (C : Option Conditioning) (counting_method : Method)
  | reseededDRBG (state_handle : Nat) (additional_input additional_input' : Bits)
  | DRBG (state_handle : Nat) (additional_input : Bits)
  | RBG3 (state_handle : Nat) (additional_input : Bits)
  | absent

/-- 4.1.1, 5.2.1, 5.2.3, 7.2.1.1.1, 7.2.1.2 and 7.2.3. -/
def RandomnessSource.seeding : RandomnessSource → Seeding
  | direct method, n, _ => ask (Get_entropy_bitstring n method none)
  | conditioned C method, n, _ => Vector.toList <$> Get_conditioned_input C n method none
  | fullEntropy C method, n, _ => Vector.toList <$> fullEntropyBits C n method
  | reseededDRBG handle a a', n, s => do
    ask (DRBG_Reseed handle a)
    Vector.toList <$> ask (DRBG_Generate handle n s a')
  | DRBG handle a, n, s => Vector.toList <$> ask (DRBG_Generate handle n s a)
  | RBG3 handle a, n, _ => Vector.toList <$> ask (RBG3_Generate handle n a)
  | absent, _, _ => .refuse

/-- 5.2.1: entropy sources counted by `method`, with full entropy for CTR_DRBG without a derivation function. -/
def RandomnessSource.Entropy (d : Design) (method : Method) : RandomnessSource → Bool
  | direct method' | conditioned _ method' => method' = method ∧ d.seedlen = none
  | fullEntropy _ method' => method' = method
  | _ => false

/-! ## 4 RBG1 -/

/-- 4.1.1. -/
def RandomnessSource.ForRBG1 : RandomnessSource → Bool
  | reseededDRBG .. | RBG3 .. => true
  | _ => false

/-- 4.2: the internal states, and the state handle of DRBG1 once it is instantiated. -/
abbrev RBG1.State (d : Design) (k : Nat) (σ : Type) := DRBG d.M k σ × Option Nat

section
variable {σ : Type} {k : Nat} (d : Design)

/-- 4.1.2 and 4.2.2. The end of a seedlife terminates a sub-DRBG, and for DRBG1 the whole construction. -/
def RBG1.generator (DRBG1 : Option Nat) : Device (DRBG d.M k σ)
  | DRBG_Generate handle n s a, D =>
    if h : d.M.unit ∣ len(a) then
      match Sp80090a.Generate_function_without_reseed D handle n s false a h with
      | (.ok (some bits), D) => (.ok bits, D)
      | (.ok none, D) =>
        (.error ERROR_FLAG, if DRBG1 = some handle then uninstantiated D else D)
      | (.error status, D) => (.error status, D)
    else (.error ERROR_FLAG, D)
  | _, D => (.error ERROR_FLAG, D)

/-- 4.2.1: after steps 1 and 2 this is DRBG_Instantiate with DRBG1 as the randomness source. The new internal state
is then put beside the updated state of DRBG1. -/
def RBG1.Instantiate_sub (DRBG1 : Nat) (s : Nat) (personalization_string : Bits) (D : DRBG d.M k σ) :
    Except Flag Nat × DRBG d.M k σ :=
  if (D.obtain DRBG1).any (s ≤ ·.2.security_strength) then
    let seed := d.source .instantiate (RandomnessSource.DRBG DRBG1 []).seeding (generator d (some DRBG1))
    match d.drbg (k := k) seed seed (DRBG_Instantiate s personalization_string) ⟨D.internal_state, D⟩ with
    | (.ok handle, ⟨states, D⟩) =>
      (.ok handle, {D with internal_state := .ofFn fun i => if i.val = handle then states[i] else D.internal_state[i]})
    | (.error status, ⟨_, D⟩) => (.error status, D)
  else (.error ERROR_FLAG, D)

/-- 4. -/
def RBG1 (source : RandomnessSource) (R : Device σ) (_h : source.ForRBG1) : Device (RBG1.State d k σ)
  | DRBG_Instantiate s p, (D, none) =>
    let seed := d.source .instantiate source.seeding R
    let (result, D) := d.drbg seed seed (DRBG_Instantiate s p) D
    (result, D, result.toOption)
  | Instantiate_sub_DRBG s p, (D, some DRBG1) => (RBG1.Instantiate_sub d DRBG1 s p D).map id (·, some DRBG1)
  | c, (D, DRBG1) => (RBG1.generator d DRBG1 c D).map id (·, DRBG1)

/-- 4. -/
def RBG1.security_strength (DRBG1 randomness_source : Nat) : Nat := min DRBG1 randomness_source

end

/-! ## 5 RBG2 -/

/-- 5.2.3: the DRBG also counts its output since it was last seeded, and from `2^17` bits on requires a reseed. -/
def Design.limited (d : Design) : Design where
  seedlen := d.seedlen
  M := {d.M with
    WorkingState := d.M.WorkingState × Nat
    Instantiate_algorithm s e n p := (d.M.Instantiate_algorithm s e n p, 0)
    Reseed_algorithm W e a := (d.M.Reseed_algorithm W.1 e a, 0)
    Generate_algorithm W n a :=
      if W.2 < 2 ^ 17 then (d.M.Generate_algorithm W.1 n a).map (Prod.map id (·, W.2 + n)) else none
    fresh s W e a n a' := by simpa using d.M.fresh s W.1 e a n a'}

section
variable {σ : Type} {k : Nat} (d : Design)

/-- 5.2. Method 1 gives RBG2(P) and Method 2 gives RBG2(NP). -/
def RBG2 (method : Method) (seed reseed : RandomnessSource) (R : Device σ) (purpose : Purpose := .reseed)
    (_h : seed.Entropy d method ∧ (reseed.Entropy d method ∨ reseed matches .absent)) : Device (DRBG d.limited.M k σ) :=
  d.limited.drbg (d.source .instantiate seed.seeding R) (d.source purpose reseed.seeding R)

/-! ## 6 RBG3 -/

/-- 6.1: the components within the boundary, a DRBG and the entropy sources behind it. -/
def components {M : Mechanism} (drbg : Device (DRBG M k σ)) (R : Device σ) : Device (DRBG M k σ)
  | Get_entropy_bitstring n method target => R.behind (Get_entropy_bitstring n method target)
  | c => drbg c

end

inductive Primitive
  | AES (E : Fin 3)
  | hash (H : HashName)

/-- Table 3. -/
def Primitive.highest : Primitive → Nat
  | AES E => 128 + 64 * E
  | hash _ => 256

/-- 6.4.1.1 and 6.5.1.1, with the check of the request. -/
def RBG3.Instantiate (s : Nat) (requested_security_strength : Option Nat) (personalization_string : Bits) : Plan Nat :=
  if requested_security_strength.any (· > s) then .refuse else ask (DRBG_Instantiate s personalization_string)

/-- 6.4.1.2. -/
def RBG3_XOR.generate (C : Option Conditioning) (s state_handle n : Nat) (additional_input : Bits) :
    Plan (Vector Bool n) :=
  (· ^^^ ·) <$> fullEntropyBits C n Method_1 <*> ask (DRBG_Generate state_handle n s additional_input)

/-- 6.4. -/
def RBG3_XOR {σ : Type} {k : Nat} (d : Design) (C : Option Conditioning) (seed reseed : RandomnessSource)
    (R : Device σ) (h : seed.Entropy d Method_1 ∧ reseed.Entropy d Method_1) : Device (DRBG d.limited.M k σ) :=
  let s := d.M.highest_supported_security_strength
  let drbg := RBG2 d Method_1 seed reseed R .reseed ⟨h.1, .inl h.2⟩
  fun
  | RBG3_Instantiate requested p => (RBG3.Instantiate s requested p).run drbg
  | RBG3_Generate handle n a => (RBG3_XOR.generate C s handle n a).run (components drbg R)
  | c => drbg c

/-- 6.5.1.2: CTR_DRBG without a derivation function has the steps of Method A. -/
inductive ReseedMethod
  | A
  | B
  deriving DecidableEq

def ReseedMethod.purpose : ReseedMethod → Purpose
  | A => .reseedForFullEntropy
  | B => .reseed

/-- 6.5.1.2: step 3.1. -/
def ReseedMethod.reseed (state_handle : Nat) (additional_input : Bits) : ReseedMethod → Plan Unit
  | A => ask (DRBG_Reseed state_handle additional_input)
  | B => do ask (DRBG_Reseed state_handle ((← ask (Get_entropy_bitstring 64 Method_1 none)) ++ additional_input))

/-- 6.5.1.2. -/
def RBG3_RS.generate (method : ReseedMethod) (s : Nat) [NeZero s] (state_handle n : Nat) (additional_input : Bits) :
    Plan (Vector Bool n) :=
  fill n fun i =>
    let additional_input := if i.val = 0 then additional_input else []
    method.reseed state_handle additional_input *> ask (DRBG_Generate state_handle s s additional_input)

/-- 6.5.1.3. -/
def RBG3_RS.direct (method : ReseedMethod) (last_call : Bool) (state_handle n s : Nat) (additional_input : Bits) :
    Plan (Vector Bool n) :=
  (if last_call then method.reseed state_handle additional_input else pure ()) *>
    ask (DRBG_Generate state_handle n s additional_input)

instance (M : Mechanism) : NeZero M.highest_supported_security_strength :=
  ⟨by have := M.strength; simp [Sp80090a.strengths] at this; omega⟩

/-- 6.5.1.3: after a success, a change to the second part of the state. -/
def noting {α σ τ : Type} (result : Except Flag α × σ) (y : τ) (change : α → τ) : Except Flag α × σ × τ :=
  (result.1, result.2, result.1.toOption.elim y change)

/-- 6.5. The list holds the state handles that the construction used last. -/
def RBG3_RS {σ : Type} {k : Nat} (d : Design) (method : ReseedMethod) (seed reseed : RandomnessSource) (R : Device σ)
    (h : seed.Entropy d Method_1 ∧ reseed.Entropy d Method_1 ∧ (method = .B → d.seedlen = none) ∧
      ¬reseed matches .conditioned ..) :
    Device (DRBG d.limited.M k σ × List Nat) :=
  let s := d.M.highest_supported_security_strength
  let drbg := RBG2 d Method_1 seed reseed R method.purpose ⟨h.1, .inl h.2.1⟩
  fun
  | RBG3_Instantiate requested p, (D, last) =>
    noting ((RBG3.Instantiate s requested p).run drbg D) last fun handle => last.filter (· ≠ handle)
  | RBG3_Generate handle n a, (D, last) =>
    ((RBG3_RS.generate method s handle n a).run (components drbg R) D).map id (·, handle :: last)
  | DRBG_Generate handle n s a, (D, last) =>
    noting ((RBG3_RS.direct method (handle ∈ last) handle n s a).run (components drbg R) D) last
      fun _ => last.filter (· ≠ handle)
  | c, (D, last) => (drbg c D).map id (·, last)

/-! ## 7 RBGC -/

/-- 7.2: a DRBG, the device that seeds it and the device that reseeds it. -/
def RBGC {σ : Type} {k : Nat} (d : Design) (seed : RandomnessSource) (R : Device σ) (reseed : RandomnessSource)
    (R' : Device σ) : Device (DRBG d.M k σ) :=
  d.drbg (d.source .instantiate seed.seeding R) (d.source .reseed reseed.seeding R')

/-- 7.2.1.1. -/
def RandomnessSource.Initial : RandomnessSource → Bool
  | conditioned .. | absent => false
  | _ => true

/-- 7.1.1: the constructions are numbered from 0, the root, and each comes after its parent. -/
inductive Tree : Nat → Type 1
  | root (d : Design) : Tree 1
  | child {n : Nat} (t : Tree n) (d : Design) (parent : Fin n) : Tree (n + 1)

/-- 7.1.1: the parent, its parent and so on to the root. -/
def Tree.ancestors : {n : Nat} → Tree n → Nat → List Nat
  | _, root _, _ => []
  | n + 1, child t _ parent, i => if i = n then parent :: t.ancestors parent else t.ancestors i

/-- 7.1.2.2: `j` is an ancestor of `i`, or has the grandparent of `i` as its parent. -/
def Tree.MayReseed {n : Nat} (t : Tree n) (i j : Nat) : Prop :=
  j ∈ t.ancestors i ∨ ∃ grandparent ∈ (t.ancestors i)[1]?, (t.ancestors j).head? = some grandparent

instance {n : Nat} (t : Tree n) (i j : Nat) : Decidable (t.MayReseed i j) := by unfold Tree.MayReseed; infer_instance

/-- 7.1.1: one internal state for each construction, and the state of the initial randomness source. -/
def Tree.State (σ : Type) : {n : Nat} → Tree n → Type
  | _, root d => DRBG d.M 1 σ
  | _, child t d _ => DRBG d.M 1 (t.State σ)

/-- 7.2.3.2. -/
inductive Reseeder
  | initial
  | construction (j : Nat)
  | absent

section
variable {σ : Type} (initial : RandomnessSource) (R : Device σ)

def Tree.behind : {n : Nat} → (t : Tree n) → Device (t.State σ)
  | _, root _ => R.behind
  | _, child t _ _ => t.behind.behind

/-- 7.2: construction `i`. Each construction has a source for reseeding and an additional input for its requests. -/
def Tree.construction (reseeder : Nat → Reseeder) (additional_input : Nat → Bits) (h : initial.Initial) :
    {n : Nat} → (t : Tree n) → (i : Nat) → Device (t.State σ)
  | _, root d, i =>
    (RBGC d initial R (if reseeder 0 matches .initial then initial else .absent) R).only fun _ => i = 0
  | n + 1, child t d parent, i =>
    let earlier := t.construction reseeder additional_input h
    if i = n then
      let RS := RandomnessSource.DRBG 0 (additional_input n)
      match reseeder n with
      | .initial => RBGC d RS (earlier parent) initial (t.behind R)
      | .construction j => RBGC d RS (earlier parent) (if (t.child d parent).MayReseed n j then RS else .absent) (earlier j)
      | .absent => RBGC d RS (earlier parent) .absent (earlier parent)
    else (earlier i).behind

end

/-! ## 8 Testing -/

/-- 8.1.2: after a failure the operation is terminated. -/
def Device.terminating {σ : Type} (R : Device σ) : Device (σ × Bool)
  | _, (x, true) => (.error CATASTROPHIC_ERROR_FLAG, x, true)
  | c, (x, false) =>
    let (result, x) := R c x
    (result, x, result matches .error CATASTROPHIC_ERROR_FLAG)

/-- 8.1.2.2. -/
def failureDetected {σ : Type} (y : σ × Bool) : σ × Bool := (y.1, true)

/-- 8.1.2.2: after repair and tests. -/
def resumed {σ : Type} (y : σ × Bool) : σ × Bool := (y.1, false)

/-! ## B Examples -/

/-- B.6.3: the reseed takes the place of step 7 of DRBG_Generate, after the checks of the request. -/
def B6.DRBG_Generate {M : Mechanism} {k : Nat} {σ : Type} (reseed : Sp80090a.Source M.unit σ) (D : DRBG M k σ)
    (last_call : Bool) (state_handle n : Nat) : Except Flag (Vector Bool n) × DRBG M k σ × Bool :=
  match Sp80090a.Generate_function.check D state_handle n 256 false [] (by simp) with
  | none => (.error ERROR_FLAG, D, last_call)
  | some (handle, state, Null) =>
    noting (Sp80090a.Generate_function.from7 reseed D handle state n false Null last_call) last_call fun _ => false

end Standards.Sp80090cSecond
