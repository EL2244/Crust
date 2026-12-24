import Standards.Fips180.Fast
import Standards.Fips197.Fast
import Standards.Fips198

/-!
# SP 800-90A Rev. 1, Random Number Generation Using Deterministic Random Bit Generators (June 2015), second text

In the notation of section 5, `⊕` is `^^^`, `||` is `++`, `len (a)` is `a.length`, `0^x` is `zeros x` and Null is `[]`.
The conversions of Appendix A and the functions of 10.3 stand before the clauses that call them.
-/
namespace Standards.Sp80090aSecond

/-! ## 5 Symbols, and the conversions of Appendix A -/

/-- 5. -/
def leftmost (V : Bits) (a : Nat) (h : a ≤ V.length := by bound) : Vector Bool a := first a V
def rightmost (V : Bits) (a : Nat) (h : a ≤ V.length := by bound) : Vector Bool a := first a (V.drop (V.length - a))
def select (V : Bits) (a b : Nat) (h : 1 ≤ a ∧ a ≤ b ∧ b ≤ V.length := by bound) : Vector Bool (b + 1 - a) :=
  first (b + 1 - a) (V.drop (a - 1))

/-- 5: the byte `0xab` as a string of eight bits. -/
abbrev byte (b : Byte) : Bits := bitsMsb b

/-- A.1. -/
def Bitstring_to_integer (b : Bits) : Nat :=
  -- 1.
  let n := b.length
  -- 2., 3.
  ((b.zipIdx 1).map fun (bᵢ, i) => 2 ^ (n - i) * bᵢ.toNat).sum

/-- A.1: the binary length of `x`. -/
def binaryLength (x : Nat) : Nat := if x = 0 then 0 else x.log2 + 1

/-- A.2. -/
def Integer_to_bitstring (x n : Nat) (h : x < 2 ^ n := by bound) : Vector Bool n :=
  -- 1., 2., 3.
  bitsMsb (.ofNatLT x h)

/-- A.3. -/
def Integer_to_byte_string (x n : Nat) (h : 2 ^ (8 * n) > x := by bound) : Vector Byte n :=
  -- 1., 2., 3.
  bytesBE (.ofNatLT x h)

/-- A.4. -/
def Byte_string_to_integer (B : Bytes) : Nat :=
  -- 1.
  let n := B.length
  -- 2., 3.
  ((B.zipIdx 1).map fun (Bᵢ, i) => 2 ^ (8 * (n - i)) * Bᵢ.toNat).sum

/-- A.1 and A.2, where the pseudocode leaves them out: `(X₁ + X₂ + … + k) mod 2^n` for strings `Xᵢ`. -/
def sumMod (X : List Bits) (k n : Nat) : Vector Bool n :=
  let x := ((X.map Bitstring_to_integer).sum + k) mod 2 ^ n
  Integer_to_bitstring x n x.isLt

/-- 10: `For i = 1 to m`, whose body changes the variables `x` and appends `k` bits to a string that was Null. -/
def forAppend {σ : Type} {k : Nat} (m : Nat) (x : σ) (body : σ → σ × Vector Bool k) : σ × Vector Bool (k * m) :=
  match m with
  | 0 => (x, #v[])
  | m + 1 =>
    let (x, W) := forAppend m x body
    let (x, w) := body x
    (x, W ++ w)

/-- 10: `While len (temp) < n`, whose body changes the variables `x` and appends `k` bits to `temp`. -/
def whileShort {σ : Type} {k : Nat} [NeZero k] (n : Nat) (x : σ) (temp : Bits) (body : σ → σ × Vector Bool k) :
    σ × {temp : Bits // n ≤ temp.length} :=
  if h : temp.length < n then let (x, w) := body x; whileShort n x (temp ++ w) body else (x, ⟨temp, by omega⟩)
termination_by n - temp.length
decreasing_by have := NeZero.ne k; simp; omega

/-! ## 8 DRBG mechanism concepts and general requirements -/

/-- 8.4. -/
def strengths : List Nat := [112, 128, 192, 256]

def Security_strength_of_output (output_length DRBG_security_strength : Nat) : Nat :=
  min output_length DRBG_security_strength

/-- Table 1. -/
def possibleStrengths (maximum : Nat) : List Nat := strengths.filter (· ≤ maximum)

/-! ## 9 DRBG mechanism functions -/

/-- 9: a status other than SUCCESS. A function returns `.ok` with its output or `.error` without one. -/
inductive Error
  | ERROR_FLAG
  | CATASTROPHIC_ERROR_FLAG
  deriving DecidableEq

/-- 9: a string of `min` to `max` bits, whose length is a multiple of `unit`. -/
abbrev Input (unit min max : Nat) := {x : Bits // min ≤ x.length ∧ x.length ≤ max ∧ unit ∣ x.length}

/-- 9: a randomness source with states `σ` and statuses `ε`. -/
abbrev Get_entropy_input (ε σ : Type) (unit : Nat) :=
  σ → (min_entropy min_length max_length : Nat) → (prediction_resistance_request : Bool) →
    Except ε (Input unit min_length max_length) × σ

/-- 9: what an implementation chooses, within the limits of Tables 2 and 3. -/
structure Limits where
  highest_supported_security_strength : Nat
  supports_prediction_resistance : Bool
  (max_length max_nonce_length max_personalization_string_length max_additional_input_length : Nat)
  (max_number_of_bits_per_request reseed_interval : Nat)

/-- 9: what the envelopes need of section 10. `none` indicates that a reseed is required. -/
structure Mechanism extends Limits where
  highest : highest_supported_security_strength ∈ strengths
  unit : Nat
  min_length : (security_strength : Nat) → Nat
  WorkingState : Type
  Instantiate_algorithm (security_strength : Nat) : Input unit (min_length security_strength) max_length →
    Input unit 0 max_nonce_length → Input unit 0 max_personalization_string_length → WorkingState
  Reseed_algorithm (security_strength : Nat) : WorkingState → Input unit (min_length security_strength) max_length →
    Input unit 0 max_additional_input_length → WorkingState
  Generate_algorithm : WorkingState → (requested_number_of_bits : Nat) → Input unit 0 max_additional_input_length →
    Option (Vector Bool requested_number_of_bits × WorkingState)
  reseeded : ∀ s w e a n a', Generate_algorithm (Reseed_algorithm s w e a) n a' ≠ none

/-- 8.3. -/
structure InternalState (m : Mechanism) where
  working_state : m.WorkingState
  security_strength : Nat
  prediction_resistance_flag : Bool

/-- 9: the sources of the inputs that the consuming application does not provide. -/
structure Source (m : Mechanism) (σ : Type) where
  Get_entropy_input : Get_entropy_input Error σ m.unit
  nonce : σ → (security_strength : Nat) → Input m.unit 0 m.max_nonce_length × σ

/-- 9: `k` internal states, of which `none` is empty, and the state of the sources. -/
structure DRBG (S σ : Type) (k : Nat) where
  internal_state : Vector (Option S) k
  source : σ

/-- 9.2: the internal state that a handle indicates, if the handle is valid and the state is in use. -/
def DRBG.obtain {S σ : Type} {k : Nat} (d : DRBG S σ k) (state_handle : Nat) :
    Option (Fin k × S) :=
  if h : state_handle < k then d.internal_state[state_handle].map (⟨state_handle, h⟩, ·) else none

def DRBG.set {S σ : Type} {k : Nat} (d : DRBG S σ k) (state_handle : Fin k) (s : Option S) : DRBG S σ k :=
  { d with internal_state := d.internal_state.set state_handle s }

section
variable {m : Mechanism} {σ : Type} {k : Nat} (source : Source m σ)
open Error

/-- 9.1, step 4. -/
def lowestStrength (requested : Nat) (h : requested ≤ 256 := by bound) : Nat :=
  (strengths.filter (requested ≤ ·)).head (List.ne_nil_of_mem (a := 256) (by simp [strengths, h]))

/-- 9.1. -/
def Instantiate_function (d : DRBG (InternalState m) σ k) (requested_instantiation_security_strength : Nat)
    (prediction_resistance_flag : Bool) (personalization_string : Bits)
    (h : m.unit ∣ personalization_string.length := by bound) :
    Except Error (Fin k) × DRBG (InternalState m) σ k :=
  -- 1.
  if h1 : requested_instantiation_security_strength > m.highest_supported_security_strength then (.error ERROR_FLAG, d)
  -- 2.
  else if prediction_resistance_flag ∧ ¬m.supports_prediction_resistance then (.error ERROR_FLAG, d)
  -- 3.
  else if h3 : personalization_string.length > m.max_personalization_string_length then (.error ERROR_FLAG, d)
  else
    -- 4., 5.
    let security_strength := lowestStrength requested_instantiation_security_strength
      (by have := m.highest; simp [strengths] at this; omega)
    -- 6.
    match source.Get_entropy_input d.source security_strength (m.min_length security_strength) m.max_length
      prediction_resistance_flag with
    -- 7.
    | (.error status, s) => (.error status, { d with source := s })
    | (.ok entropy_input, s) =>
      -- 8.
      let (nonce, s) := source.nonce s security_strength
      let d := { d with source := s }
      -- 9.
      let initial_working_state :=
        m.Instantiate_algorithm security_strength entropy_input nonce ⟨personalization_string, by bound⟩
      -- 10.
      match d.internal_state.findFinIdx? (·.isNone) with
      | none => (.error ERROR_FLAG, d)
      -- 11., 12.
      | some state_handle =>
        (.ok state_handle, d.set state_handle (some ⟨initial_working_state, security_strength, prediction_resistance_flag⟩))

/-- 9.2. -/
def Reseed_function (d : DRBG (InternalState m) σ k) (state_handle : Nat) (prediction_resistance_request : Bool)
    (additional_input : Bits) (h : m.unit ∣ additional_input.length := by bound) :
    Except Error Unit × DRBG (InternalState m) σ k :=
  -- 1.
  match d.obtain state_handle with
  | none => (.error ERROR_FLAG, d)
  | some (i, state) =>
    -- 2.
    if prediction_resistance_request ∧ ¬state.prediction_resistance_flag then (.error ERROR_FLAG, d)
    -- 3.
    else if h3 : additional_input.length > m.max_additional_input_length then (.error ERROR_FLAG, d)
    else
      -- 4.
      match source.Get_entropy_input d.source state.security_strength (m.min_length state.security_strength)
        m.max_length prediction_resistance_request with
      -- 5.
      | (.error status, s) => (.error status, { d with source := s })
      | (.ok entropy_input, s) =>
        -- 6.
        let new_working_state := m.Reseed_algorithm _ state.working_state entropy_input ⟨additional_input, by bound⟩
        -- 7., 8.
        (.ok (), { d with source := s }.set i (some { state with working_state := new_working_state }))

/-- After a reseed, the handle indicates a state from which bits can be generated. -/
theorem obtain_reseeded {d d' : DRBG (InternalState m) σ k} {state_handle request a h}
    (ok : Reseed_function source d state_handle request a h = (.ok (), d')) :
    ∃ i state, d'.obtain state_handle = some (i, state) ∧
      ∀ n a, m.Generate_algorithm state.working_state n a ≠ none := by
  unfold Reseed_function at ok
  split at ok
  · simp at ok
  rename_i i state hi
  repeat' split at ok
  all_goals simp at ok
  subst ok
  obtain ⟨lt, rfl⟩ : state_handle < k ∧ i.val = state_handle := by
    unfold DRBG.obtain at hi; split at hi <;> simp at hi
    obtain ⟨_, _, rfl, _⟩ := hi; exact ⟨‹_›, rfl⟩
  exact ⟨i, _, by simp [DRBG.obtain, DRBG.set]; rfl, m.reseeded _ _ _ _⟩

/-- 9.3.1, step 7: the DRBG, the internal state and the additional input that step 8 uses. -/
def Generate_function.step7 (d : DRBG (InternalState m) σ k) (state_handle : Fin k) (state : InternalState m)
    (prediction_resistance_request reseed_required_flag : Bool)
    (additional_input : Input m.unit 0 m.max_additional_input_length) :
    Except Error (InternalState m × Input m.unit 0 m.max_additional_input_length) × DRBG (InternalState m) σ k :=
  -- 7.
  if reseed_required_flag ∨ prediction_resistance_request then
    -- 7.1.
    match ok : Reseed_function source d state_handle prediction_resistance_request additional_input (by bound) with
    -- 7.2.
    | (.error status, d) => (.error status, d)
    | (.ok (), d) =>
      -- 7.3.
      let (_, state) := (d.obtain state_handle).get (by obtain ⟨_, _, e, _⟩ := obtain_reseeded source ok; simp [e])
      -- 7.4., 7.5.
      (.ok (state, ⟨[], by simp⟩), d)
  else (.ok (state, additional_input), d)

/-- If step 8 requires a reseed, then step 7 has not just made one. -/
theorem Generate_function.step7_stale {d d' : DRBG (InternalState m) σ k} {i state request flag a state' a' n}
    (h7 : step7 source d i state request flag a = (.ok (state', a'), d'))
    (h8 : m.Generate_algorithm state'.working_state n a' = none) : flag = false := by
  cases flag
  · rfl
  · simp only [step7, true_or, ite_true] at h7
    split at h7 <;> simp at h7
    obtain ⟨_, _, e, fresh⟩ := obtain_reseeded source ‹_›
    simp [← h7.2, e] at h7
    exact absurd (h7.1 ▸ h8) (fresh _ _)

/-- 9.3.1, from step 7 on. -/
def Generate_function.loop (d : DRBG (InternalState m) σ k) (state_handle : Fin k) (state : InternalState m)
    (requested_number_of_bits : Nat) (prediction_resistance_request reseed_required_flag : Bool)
    (additional_input : Input m.unit 0 m.max_additional_input_length) :
    Except Error (Vector Bool requested_number_of_bits) × DRBG (InternalState m) σ k :=
  match _h7 : step7 source d state_handle state prediction_resistance_request reseed_required_flag additional_input with
  | (.error status, d) => (.error status, d)
  | (.ok (state, additional_input), d) =>
    -- 8.
    match _h8 : m.Generate_algorithm state.working_state requested_number_of_bits additional_input with
    -- 9.
    | none =>
      -- 9.1.
      let reseed_required_flag := true
      -- 9.2.
      let prediction_resistance_request := if state.prediction_resistance_flag then true else prediction_resistance_request
      -- 9.3.
      loop d state_handle state requested_number_of_bits prediction_resistance_request reseed_required_flag
        additional_input
    | some (pseudorandom_bits, new_working_state) =>
      -- 10., 11.
      (.ok pseudorandom_bits, d.set state_handle (some { state with working_state := new_working_state }))
termination_by (!reseed_required_flag).toNat
decreasing_by simp +zetaDelta [step7_stale source _h7 _h8]

/-- 9.3.1, steps 1 to 5: the internal state, if the parameters pass the checks. -/
def Generate_function.checks (d : DRBG (InternalState m) σ k) (state_handle requested_number_of_bits : Nat)
    (requested_security_strength : Nat) (prediction_resistance_request : Bool) (additional_input : Bits)
    (h : m.unit ∣ additional_input.length) :
    Option (Fin k × InternalState m × Input m.unit 0 m.max_additional_input_length) := do
  -- 1.
  let (i, state) ← d.obtain state_handle
  -- 2.
  if requested_number_of_bits > m.max_number_of_bits_per_request then none
  -- 3.
  else if requested_security_strength > state.security_strength then none
  -- 4.
  else if h4 : additional_input.length > m.max_additional_input_length then none
  -- 5.
  else if prediction_resistance_request ∧ ¬state.prediction_resistance_flag then none
  else some (i, state, ⟨additional_input, by bound⟩)

/-- 9.3.1. -/
def Generate_function (d : DRBG (InternalState m) σ k) (state_handle requested_number_of_bits : Nat)
    (requested_security_strength : Nat) (prediction_resistance_request : Bool) (additional_input : Bits)
    (h : m.unit ∣ additional_input.length := by bound) :
    Except Error (Vector Bool requested_number_of_bits) × DRBG (InternalState m) σ k :=
  match Generate_function.checks d state_handle requested_number_of_bits requested_security_strength
    prediction_resistance_request additional_input h with
  | none => (.error ERROR_FLAG, d)
  | some (i, state, additional_input) =>
    -- 6.
    let reseed_required_flag := false
    Generate_function.loop source d i state requested_number_of_bits prediction_resistance_request
      reseed_required_flag additional_input

/-- 9.4. -/
def Uninstantiate_function {S : Type} (d : DRBG S σ k) (state_handle : Nat) : Except Error Unit × DRBG S σ k :=
  -- 1.
  if h : ¬state_handle < k then (.error ERROR_FLAG, d)
  -- 2., 3.
  else (.ok (), d.set ⟨state_handle, by omega⟩ none)

/-- 9.3.1, implementation notes: the function without reseeding. `.ok none` indicates that the instantiation
can no longer be used. -/
def Generate_function.withoutReseed (d : DRBG (InternalState m) σ k) (state_handle requested_number_of_bits : Nat)
    (requested_security_strength : Nat) (prediction_resistance_request : Bool) (additional_input : Bits)
    (h : m.unit ∣ additional_input.length := by bound) :
    Except Error (Option (Vector Bool requested_number_of_bits)) × DRBG (InternalState m) σ k :=
  match checks d state_handle requested_number_of_bits requested_security_strength prediction_resistance_request
    additional_input h with
  | none => (.error ERROR_FLAG, d)
  | some (i, state, additional_input) =>
    -- 8.
    match m.Generate_algorithm state.working_state requested_number_of_bits additional_input with
    -- 9.1., 9.2.
    | none => (.ok none, (Uninstantiate_function d state_handle).2)
    -- 10., 11.
    | some (pseudorandom_bits, new_working_state) =>
      (.ok (some pseudorandom_bits), d.set i (some { state with working_state := new_working_state }))

end

/-! ## 10.1 DRBG mechanisms based on hash functions -/

/-- 10.1: a hash function with blocks of `B` bytes and outputs of `L` bytes, as FIPS 198-1 takes it. -/
structure HashFunction where
  (B L seedlen : Nat)
  Hash : Fips198.HashFunction B L
  sizes : 0 < L ∧ L ≤ B ∧ L ≤ 2 ^ 16 ∧ seedlen ≤ 255 * (8 * L) ∧ 8 * B + 2 ^ 63 + 2 ^ 62 ≤ 2 ^ B := by decide

abbrev HashFunction.outlen (H : HashFunction) : Nat := 8 * H.L

instance (H : HashFunction) : NeZero H.outlen := ⟨by have := H.sizes; bound⟩

/-- Table 2. -/
def SHA_1 : HashFunction := { B := 64, L := 20, seedlen := 440, Hash := @Fips180.SHA1 }
def SHA_224 : HashFunction := { B := 64, L := 28, seedlen := 440, Hash := @Fips180.SHA224 }
def SHA_512_224 : HashFunction := { B := 128, L := 28, seedlen := 440, Hash := @Fips180.SHA512_224 }
def SHA_256 : HashFunction := { B := 64, L := 32, seedlen := 440, Hash := @Fips180.SHA256 }
def SHA_512_256 : HashFunction := { B := 128, L := 32, seedlen := 440, Hash := @Fips180.SHA512_256 }
def SHA_384 : HashFunction := { B := 128, L := 48, seedlen := 888, Hash := @Fips180.SHA384 }
def SHA_512 : HashFunction := { B := 128, L := 64, seedlen := 888, Hash := @Fips180.SHA512 }

abbrev Table2 (l : Limits) : Prop :=
  l.highest_supported_security_strength ∈ strengths ∧ l.max_length ≤ 2 ^ 35 ∧ l.max_nonce_length ≤ 2 ^ 63 ∧
  l.max_personalization_string_length ≤ 2 ^ 35 ∧ l.max_additional_input_length ≤ 2 ^ 35 ∧
  l.max_number_of_bits_per_request ≤ 2 ^ 19 ∧ 1 ≤ l.reseed_interval ∧ l.reseed_interval ≤ 2 ^ 48

section
variable (H : HashFunction)

/-- 10.3.1. -/
def Hash_df (input_string : Bits) (no_of_bits_to_return : Nat)
    (h : no_of_bits_to_return ≤ 255 * H.outlen ∧ 8 + 32 + input_string.length < 2 ^ H.B := by bound) :
    Vector Bool no_of_bits_to_return :=
  have := H.sizes
  -- 2.
  let len := ceilDiv no_of_bits_to_return H.outlen
  -- 3.
  let counter : Byte := 0x01
  -- 1., 4.
  let (_, temp) := forAppend len counter fun counter =>
    -- 4.1., 4.2.
    (counter + 1, H.Hash (byte counter ++ Integer_to_bitstring no_of_bits_to_return 32 ++ input_string))
  -- 5., 6.
  leftmost temp no_of_bits_to_return (by simpa using Nat.mul_comm .. ▸ le_ceilDiv_mul no_of_bits_to_return H.outlen)

/-- 10.1.1.1. -/
structure Hash_DRBG.WorkingState where
  (V C : Vector Bool H.seedlen)
  reseed_counter : Nat

/-- 10.1.1.2. -/
def Hash_DRBG_Instantiate_algorithm (entropy_input nonce personalization_string : Bits)
    (h : 40 + entropy_input.length + nonce.length + personalization_string.length < 2 ^ H.B := by bound) :
    Hash_DRBG.WorkingState H :=
  have := H.sizes
  -- 1.
  let seed_material := entropy_input ++ nonce ++ personalization_string
  -- 2.
  let seed := Hash_df H seed_material H.seedlen
  -- 3.
  let V := seed
  -- 4.
  let C := Hash_df H (byte 0x00 ++ V) H.seedlen
  -- 5.
  let reseed_counter := 1
  -- 6.
  ⟨V, C, reseed_counter⟩

/-- 10.1.1.3. -/
def Hash_DRBG_Reseed_algorithm (working_state : Hash_DRBG.WorkingState H) (entropy_input additional_input : Bits)
    (h : 48 + H.seedlen + entropy_input.length + additional_input.length < 2 ^ H.B := by bound) :
    Hash_DRBG.WorkingState H :=
  have := H.sizes
  -- 1.
  let seed_material := byte 0x01 ++ working_state.V ++ entropy_input ++ additional_input
  -- 2.
  let seed := Hash_df H seed_material H.seedlen
  -- 3.
  let V := seed
  -- 4.
  let C := Hash_df H (byte 0x00 ++ V) H.seedlen
  -- 5.
  let reseed_counter := 1
  -- 6.
  ⟨V, C, reseed_counter⟩

/-- 10.1.1.4 Hashgen. -/
def Hashgen (requested_no_of_bits : Nat) (V : Vector Bool H.seedlen) : Vector Bool requested_no_of_bits :=
  have := H.sizes
  -- 1.
  let m := ceilDiv requested_no_of_bits H.outlen
  -- 2.
  let data := V
  -- 3., 4.
  let (_, W) := forAppend m data fun data =>
    -- 4.1., 4.2.
    let w := H.Hash data
    -- 4.3.
    (sumMod [data] 1 H.seedlen, w)
  -- 5., 6.
  leftmost W requested_no_of_bits (by simpa using Nat.mul_comm .. ▸ le_ceilDiv_mul requested_no_of_bits H.outlen)

/-- 10.1.1.4. -/
def Hash_DRBG_Generate_algorithm (reseed_interval : Nat) (working_state : Hash_DRBG.WorkingState H)
    (requested_number_of_bits : Nat) (additional_input : Bits)
    (h : 8 + H.seedlen + additional_input.length < 2 ^ H.B := by bound) :
    Option (Vector Bool requested_number_of_bits × Hash_DRBG.WorkingState H) :=
  let ⟨V, C, reseed_counter⟩ := working_state
  -- 1.
  if reseed_counter > reseed_interval then none else
  -- 2.
  let V := if additional_input ≠ [] then
      -- 2.1.
      let w := H.Hash (byte 0x02 ++ V ++ additional_input)
      -- 2.2.
      sumMod [V, w] 0 H.seedlen
    else V
  -- 3.
  let returned_bits := Hashgen H requested_number_of_bits V
  -- 4.
  let H' := H.Hash (byte 0x03 ++ V)
  -- 5.
  let V := sumMod [V, H', C] reseed_counter H.seedlen
  -- 6.
  let reseed_counter := reseed_counter + 1
  -- 7.
  some (returned_bits, ⟨V, C, reseed_counter⟩)

/-- 10.1.1. -/
def Hash_DRBG (l : Limits) (h : Table2 l := by decide) : Mechanism :=
  have := H.sizes
  { l with
    highest := h.1
    unit := 1
    min_length security_strength := security_strength
    WorkingState := Hash_DRBG.WorkingState H
    Instantiate_algorithm _ e n p := Hash_DRBG_Instantiate_algorithm H e n p (by have := e.2; have := n.2; have := p.2; omega)
    Reseed_algorithm _ w e a := Hash_DRBG_Reseed_algorithm H w e a (by have := e.2; have := a.2; omega)
    Generate_algorithm w n a := Hash_DRBG_Generate_algorithm H l.reseed_interval w n a (by have := a.2; omega)
    reseeded := by simp [Hash_DRBG_Reseed_algorithm, Hash_DRBG_Generate_algorithm]; omega }

/-- 10.1.2.1. -/
structure HMAC_DRBG.WorkingState where
  (V Key : Vector Bool H.outlen)
  reseed_counter : Nat

/-- 10.1.2.2: `HMAC` with the selected hash function. -/
def HMAC (K : Vector Bool H.outlen) (text : Bits) (h : 8 * H.B + text.length < 2 ^ H.B := by bound) :
    Vector Bool H.outlen :=
  have := H.sizes
  Fips198.HMAC bitsMsb (@H.Hash) K text

/-- 10.1.2.2. The result is `(K, V)`. -/
def HMAC_DRBG_Update (provided_data : Bits) (K V : Vector Bool H.outlen)
    (h : 8 * H.B + H.outlen + 8 + provided_data.length < 2 ^ H.B := by bound) :
    Vector Bool H.outlen × Vector Bool H.outlen :=
  -- 1.
  let K := HMAC H K (V ++ byte 0x00 ++ provided_data)
  -- 2.
  let V := HMAC H K V
  -- 3.
  if provided_data = [] then (K, V) else
  -- 4.
  let K := HMAC H K (V ++ byte 0x01 ++ provided_data)
  -- 5.
  let V := HMAC H K V
  -- 6.
  (K, V)

/-- 10.1.2.3. -/
def HMAC_DRBG_Instantiate_algorithm (entropy_input nonce personalization_string : Bits)
    (h : 8 * H.B + H.outlen + 8 + entropy_input.length + nonce.length + personalization_string.length < 2 ^ H.B := by
      bound) : HMAC_DRBG.WorkingState H :=
  -- 1.
  let seed_material := entropy_input ++ nonce ++ personalization_string
  -- 2.
  let Key := (Vector.replicate H.L (bitsMsb (0x00 : Byte))).flatten.cast (Nat.mul_comm ..)
  -- 3.
  let V := (Vector.replicate H.L (bitsMsb (0x01 : Byte))).flatten.cast (Nat.mul_comm ..)
  -- 4.
  let (Key, V) := HMAC_DRBG_Update H seed_material Key V
  -- 5.
  let reseed_counter := 1
  -- 6.
  ⟨V, Key, reseed_counter⟩

/-- 10.1.2.4. -/
def HMAC_DRBG_Reseed_algorithm (working_state : HMAC_DRBG.WorkingState H) (entropy_input additional_input : Bits)
    (h : 8 * H.B + H.outlen + 8 + entropy_input.length + additional_input.length < 2 ^ H.B := by bound) :
    HMAC_DRBG.WorkingState H :=
  -- 1.
  let seed_material := entropy_input ++ additional_input
  -- 2.
  let (Key, V) := HMAC_DRBG_Update H seed_material working_state.Key working_state.V
  -- 3.
  let reseed_counter := 1
  -- 4.
  ⟨V, Key, reseed_counter⟩

/-- 10.1.2.5. -/
def HMAC_DRBG_Generate_algorithm (reseed_interval : Nat) (working_state : HMAC_DRBG.WorkingState H)
    (requested_number_of_bits : Nat) (additional_input : Bits)
    (h : 8 * H.B + H.outlen + 8 + additional_input.length < 2 ^ H.B := by bound) :
    Option (Vector Bool requested_number_of_bits × HMAC_DRBG.WorkingState H) :=
  let ⟨V, Key, reseed_counter⟩ := working_state
  -- 1.
  if reseed_counter > reseed_interval then none else
  -- 2.
  let (Key, V) := if additional_input ≠ [] then HMAC_DRBG_Update H additional_input Key V else (Key, V)
  -- 3., 4.
  let (V, temp) := whileShort requested_number_of_bits V [] fun V =>
    -- 4.1.
    let V := HMAC H Key V
    -- 4.2.
    (V, V)
  -- 5.
  let returned_bits := leftmost temp requested_number_of_bits temp.2
  -- 6.
  let (Key, V) := HMAC_DRBG_Update H additional_input Key V
  -- 7.
  let reseed_counter := reseed_counter + 1
  -- 8.
  some (returned_bits, ⟨V, Key, reseed_counter⟩)

/-- 10.1.2. -/
def HMAC_DRBG (l : Limits) (h : Table2 l := by decide) : Mechanism :=
  have := H.sizes
  { l with
    highest := h.1
    unit := 1
    min_length security_strength := security_strength
    WorkingState := HMAC_DRBG.WorkingState H
    Instantiate_algorithm _ e n p := HMAC_DRBG_Instantiate_algorithm H e n p (by have := e.2; have := n.2; have := p.2; bound)
    Reseed_algorithm _ w e a := HMAC_DRBG_Reseed_algorithm H w e a (by have := e.2; have := a.2; bound)
    Generate_algorithm w n a := HMAC_DRBG_Generate_algorithm H l.reseed_interval w n a (by have := a.2; bound)
    reseeded := by simp [HMAC_DRBG_Reseed_algorithm, HMAC_DRBG_Generate_algorithm]; omega }

end

/-! ## 10.2 DRBG mechanism based on block ciphers -/

/-- 10.3.3: a block cipher, whose `outlen` is `blocklen`. -/
structure BlockCipher where
  (blocklen keylen : Nat)
  Block_Encrypt : Vector Bool keylen → Vector Bool blocklen → Vector Bool blocklen
  sizes : 32 ≤ blocklen ∧ 8 ∣ blocklen ∧ keylen ≤ 256 ∧ 8 ∣ keylen ∧ blocklen + keylen ≤ 512 := by decide

abbrev BlockCipher.seedlen (E : BlockCipher) : Nat := E.blocklen + E.keylen

instance (E : BlockCipher) : NeZero E.blocklen := ⟨by have := E.sizes; omega⟩

/-- 10.3.3: a cipher of FIPS 197 on strings of bits. -/
def onBits {n : Nat} (AES : Fips197.Block → Vector Byte n → Fips197.Block) (Key : Vector Bool (8 * n))
    (input_block : Vector Bool 128) : Vector Bool 128 :=
  first 128 (bitsOfBytesMsb (AES (bytesOfBitsMsb (n := 16) input_block) (bytesOfBitsMsb Key)))

/-- Table 3. -/
def AES_128 : BlockCipher := { blocklen := 128, keylen := 128, Block_Encrypt := onBits Fips197.AES_128 }
def AES_192 : BlockCipher := { blocklen := 128, keylen := 192, Block_Encrypt := onBits Fips197.AES_192 }
def AES_256 : BlockCipher := { blocklen := 128, keylen := 256, Block_Encrypt := onBits Fips197.AES_256 }

abbrev Table3 (E : BlockCipher) (ctr_len : Nat) (l : Limits) : Prop :=
  l.highest_supported_security_strength ∈ strengths ∧ (4 ≤ ctr_len ∧ ctr_len ≤ E.blocklen) ∧
  l.max_number_of_bits_per_request ≤ min ((2 ^ ctr_len - 4) * E.blocklen) (if E.blocklen = 64 then 2 ^ 13 else 2 ^ 19) ∧
  1 ≤ l.reseed_interval ∧ l.reseed_interval ≤ if E.blocklen = 64 then 2 ^ 32 else 2 ^ 48

abbrev Table3.df (l : Limits) : Prop :=
  l.max_length + l.max_nonce_length + l.max_personalization_string_length < 2 ^ 35 ∧
  l.max_length + l.max_additional_input_length < 2 ^ 35

abbrev Table3.noDf (E : BlockCipher) (l : Limits) : Prop :=
  l.max_length = E.seedlen ∧ l.max_personalization_string_length ≤ E.seedlen ∧
  l.max_additional_input_length ≤ E.seedlen

section
variable (E : BlockCipher)

/-- 10.3.3. -/
def BCC (Key : Vector Bool E.keylen) (data : Bits) (_h : E.blocklen ∣ data.length) : Vector Bool E.blocklen := Id.run do
  -- 1.
  let mut chaining_value := zeros E.blocklen
  -- 2.
  let n := data.length / E.blocklen
  -- 3., 4.
  for i in List.finRange n do
    -- 4.1.
    let input_block := chaining_value ^^^ block E.blocklen data i
    -- 4.2.
    chaining_value := E.Block_Encrypt Key input_block
  -- 5., 6.
  return chaining_value

/-- 10.3.2, step 5. -/
def Block_Cipher_df.pad (S : Bits) (h : 8 ∣ S.length := by bound) : {S : Bits // E.blocklen ∣ S.length} :=
  -- 5.
  if h5 : S.length % E.blocklen ≠ 0 then pad (S ++ byte 0x00) else ⟨S, Nat.dvd_of_mod_eq_zero (by omega)⟩
termination_by (E.blocklen - S.length % E.blocklen) % E.blocklen
decreasing_by
  have := E.sizes
  have := Nat.mod_lt S.length (show 0 < E.blocklen by omega)
  have := (Nat.dvd_mod_iff E.sizes.2.1).2 h
  rw [List.length_append, Vector.length_toList, ← Nat.mod_add_mod, Nat.mod_eq_of_lt (a := _ - S.length % _) (by omega)]
  by_cases last : S.length % E.blocklen + 8 = E.blocklen
  · simp [last]; omega
  · rw [Nat.mod_eq_of_lt (a := _ + 8) (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- 10.3.2. -/
def Block_Cipher_df (input_string : Bits) (no_of_bits_to_return : Nat)
    (h : 8 ∣ input_string.length ∧ input_string.length / 8 < 2 ^ 32 ∧ 8 ∣ no_of_bits_to_return := by bound) :
    Option (Vector Bool no_of_bits_to_return) :=
  have := E.sizes
  let max_number_of_bits := 512
  -- 1.
  if h1 : no_of_bits_to_return > max_number_of_bits then none else
  -- 2.
  let L := Integer_to_bitstring (input_string.length / 8) 32
  -- 3.
  let N := Integer_to_bitstring (no_of_bits_to_return / 8) 32
  -- 4.
  let S := L.toList ++ N ++ input_string ++ byte 0x80
  let S := Block_Cipher_df.pad E S
  -- 7.
  let i : BitVec 32 := 0
  -- 8.
  let K := leftmost (bitsMsb 0x000102030405060708090A0B0C0D0E0F101112131415161718191A1B1C1D1E1F#256) E.keylen
    (by simp; omega)
  -- 6., 9.
  let (_, temp) := whileShort (E.keylen + E.blocklen) i [] fun i =>
    -- 9.1.
    let IV := bitsMsb i ++ zeros (E.blocklen - 32)
    -- 9.2., 9.3.
    (i + 1, BCC E K (IV ++ S) (by
      simpa [show 32 + (E.blocklen - 32) = E.blocklen by omega] using Nat.dvd_add (Nat.dvd_refl _) S.2))
  have := temp.2
  -- 10.
  let K := leftmost temp E.keylen
  -- 11.
  let X : Vector Bool E.blocklen := (select temp (E.keylen + 1) (E.keylen + E.blocklen)).cast (by omega)
  -- 12., 13.
  let (_, temp) := whileShort no_of_bits_to_return X [] fun X =>
    -- 13.1.
    let X := E.Block_Encrypt K X
    -- 13.2.
    (X, X)
  -- 14., 15.
  some (leftmost temp no_of_bits_to_return temp.2)

/-- 10.2.1.3.2: `df (input_string, seedlen)`, which does not fail. -/
def df (input_string : Bits) (h : 8 ∣ input_string.length ∧ input_string.length / 8 < 2 ^ 32 := by bound) :
    Vector Bool E.seedlen :=
  have := E.sizes
  (Block_Cipher_df E input_string E.seedlen).get (by simp [Block_Cipher_df, this])

/-- 10.2.1.1. -/
structure CTR_DRBG.WorkingState where
  V : Vector Bool E.blocklen
  Key : Vector Bool E.keylen
  reseed_counter : Nat

/-- 10.2.1.3.1, steps 1 and 2, which are also those of 10.2.1.4.1 and steps 2.1 and 2.2 of 10.2.1.5.1. -/
def padToSeedlen (x : Bits) (h : x.length ≤ E.seedlen := by bound) : Vector Bool E.seedlen :=
  -- 1.
  let temp := x.length
  -- 2.
  if h2 : temp < E.seedlen then first E.seedlen (x ++ zeros (E.seedlen - temp)) else first E.seedlen x

variable (ctr_len : Nat) (hc : ctr_len ≤ E.blocklen)

/-- 10.2.1.2, steps 2.1 to 2.3, which are also steps 4.1 to 4.3 of 10.2.1.5.1 and 10.2.1.5.2. -/
def nextBlock (Key : Vector Bool E.keylen) (V : Vector Bool E.blocklen) :
    Vector Bool E.blocklen × Vector Bool E.blocklen :=
  -- 2.1.
  let V := if ctr_len < E.blocklen then
      -- 2.1.1.
      let inc := sumMod [rightmost V ctr_len] 1 ctr_len
      -- 2.1.2.
      (leftmost V (E.blocklen - ctr_len) ++ inc).cast (by omega)
    else sumMod [V] 1 E.blocklen
  -- 2.2.
  let output_block := E.Block_Encrypt Key V
  -- 2.3.
  (V, output_block)

/-- 10.2.1.2. The result is `(Key, V)`. -/
def CTR_DRBG_Update (provided_data : Vector Bool E.seedlen) (Key : Vector Bool E.keylen) (V : Vector Bool E.blocklen) :
    Vector Bool E.keylen × Vector Bool E.blocklen :=
  -- 1., 2.
  let (_, temp) := whileShort E.seedlen V [] (nextBlock E ctr_len hc Key)
  -- 3.
  let temp := leftmost temp E.seedlen temp.2
  -- 4.
  let temp := temp ^^^ provided_data
  -- 5.
  let Key := leftmost temp E.keylen
  -- 6.
  let V := rightmost temp E.blocklen
  -- 7.
  (Key, V)

/-- 10.2.1.3.1. -/
def CTR_DRBG_Instantiate_algorithm.noDf (entropy_input : Vector Bool E.seedlen) (personalization_string : Bits)
    (h : personalization_string.length ≤ E.seedlen := by bound) : CTR_DRBG.WorkingState E :=
  let personalization_string := padToSeedlen E personalization_string
  -- 3.
  let seed_material := entropy_input ^^^ personalization_string
  -- 4.
  let Key := zeros E.keylen
  -- 5.
  let V := zeros E.blocklen
  -- 6.
  let (Key, V) := CTR_DRBG_Update E ctr_len hc seed_material Key V
  -- 7.
  let reseed_counter := 1
  -- 8.
  ⟨V, Key, reseed_counter⟩

/-- 10.2.1.3.2. -/
def CTR_DRBG_Instantiate_algorithm.df (entropy_input nonce personalization_string : Bits)
    (h : 8 ∣ entropy_input.length + nonce.length + personalization_string.length ∧
      entropy_input.length + nonce.length + personalization_string.length < 2 ^ 35 := by bound) :
    CTR_DRBG.WorkingState E :=
  -- 1.
  let seed_material := entropy_input ++ nonce ++ personalization_string
  -- 2.
  let seed_material := Sp80090aSecond.df E seed_material
  -- 3.
  let Key := zeros E.keylen
  -- 4.
  let V := zeros E.blocklen
  -- 5.
  let (Key, V) := CTR_DRBG_Update E ctr_len hc seed_material Key V
  -- 6.
  let reseed_counter := 1
  -- 7.
  ⟨V, Key, reseed_counter⟩

/-- 10.2.1.4.1. -/
def CTR_DRBG_Reseed_algorithm.noDf (working_state : CTR_DRBG.WorkingState E) (entropy_input : Vector Bool E.seedlen)
    (additional_input : Bits) (h : additional_input.length ≤ E.seedlen := by bound) : CTR_DRBG.WorkingState E :=
  -- 1., 2.
  let additional_input := padToSeedlen E additional_input
  -- 3.
  let seed_material := entropy_input ^^^ additional_input
  -- 4.
  let (Key, V) := CTR_DRBG_Update E ctr_len hc seed_material working_state.Key working_state.V
  -- 5.
  let reseed_counter := 1
  -- 6.
  ⟨V, Key, reseed_counter⟩

/-- 10.2.1.4.2. -/
def CTR_DRBG_Reseed_algorithm.df (working_state : CTR_DRBG.WorkingState E) (entropy_input additional_input : Bits)
    (h : 8 ∣ entropy_input.length + additional_input.length ∧
      entropy_input.length + additional_input.length < 2 ^ 35 := by bound) : CTR_DRBG.WorkingState E :=
  -- 1.
  let seed_material := entropy_input ++ additional_input
  -- 2.
  let seed_material := Sp80090aSecond.df E seed_material
  -- 3.
  let (Key, V) := CTR_DRBG_Update E ctr_len hc seed_material working_state.Key working_state.V
  -- 4.
  let reseed_counter := 1
  -- 5.
  ⟨V, Key, reseed_counter⟩

/-- 10.2.1.5.1. -/
def CTR_DRBG_Generate_algorithm.noDf (reseed_interval : Nat) (working_state : CTR_DRBG.WorkingState E)
    (requested_number_of_bits : Nat) (additional_input : Bits) (h : additional_input.length ≤ E.seedlen := by bound) :
    Option (Vector Bool requested_number_of_bits × CTR_DRBG.WorkingState E) :=
  let ⟨V, Key, reseed_counter⟩ := working_state
  -- 1.
  if reseed_counter > reseed_interval then none else
  -- 2.
  let (additional_input, Key, V) := if additional_input ≠ [] then
      -- 2.1., 2.2.
      let additional_input := padToSeedlen E additional_input
      -- 2.3.
      (additional_input, CTR_DRBG_Update E ctr_len hc additional_input Key V)
    else (zeros E.seedlen, Key, V)
  -- 3., 4., 4.1., 4.1.1., 4.1.2., 4.2., 4.3.
  let (V, temp) := whileShort requested_number_of_bits V [] (nextBlock E ctr_len hc Key)
  -- 5.
  let returned_bits := leftmost temp requested_number_of_bits temp.2
  -- 6.
  let (Key, V) := CTR_DRBG_Update E ctr_len hc additional_input Key V
  -- 7.
  let reseed_counter := reseed_counter + 1
  -- 8.
  some (returned_bits, ⟨V, Key, reseed_counter⟩)

/-- 10.2.1.5.2. -/
def CTR_DRBG_Generate_algorithm.df (reseed_interval : Nat) (working_state : CTR_DRBG.WorkingState E)
    (requested_number_of_bits : Nat) (additional_input : Bits)
    (h : 8 ∣ additional_input.length ∧ additional_input.length < 2 ^ 35 := by bound) :
    Option (Vector Bool requested_number_of_bits × CTR_DRBG.WorkingState E) :=
  let ⟨V, Key, reseed_counter⟩ := working_state
  -- 1.
  if reseed_counter > reseed_interval then none else
  -- 2.
  let (additional_input, Key, V) := if additional_input ≠ [] then
      -- 2.1.
      let additional_input := Sp80090aSecond.df E additional_input
      -- 2.2.
      (additional_input, CTR_DRBG_Update E ctr_len hc additional_input Key V)
    else (zeros E.seedlen, Key, V)
  -- 3., 4., 4.1., 4.1.1., 4.1.2., 4.2., 4.3.
  let (V, temp) := whileShort requested_number_of_bits V [] (nextBlock E ctr_len hc Key)
  -- 5.
  let returned_bits := leftmost temp requested_number_of_bits temp.2
  -- 6.
  let (Key, V) := CTR_DRBG_Update E ctr_len hc additional_input Key V
  -- 7.
  let reseed_counter := reseed_counter + 1
  -- 8.
  some (returned_bits, ⟨V, Key, reseed_counter⟩)

omit hc in
/-- 10.2.1, without a derivation function. -/
def CTR_DRBG.noDf (l : Limits) (h : Table3 E ctr_len l ∧ Table3.noDf E l := by decide) : Mechanism :=
  have hc := h.1.2.1.2
  { l with
    highest := h.1.1
    unit := 1
    min_length _ := E.seedlen
    WorkingState := WorkingState E
    Instantiate_algorithm _ e _ p :=
      CTR_DRBG_Instantiate_algorithm.noDf E ctr_len hc (first E.seedlen e e.2.1) p (by have := p.2; omega)
    Reseed_algorithm _ w e a :=
      CTR_DRBG_Reseed_algorithm.noDf E ctr_len hc w (first E.seedlen e e.2.1) a (by have := a.2; omega)
    Generate_algorithm w n a :=
      CTR_DRBG_Generate_algorithm.noDf E ctr_len hc l.reseed_interval w n a (by have := a.2; omega)
    reseeded := by simp [CTR_DRBG_Reseed_algorithm.noDf, CTR_DRBG_Generate_algorithm.noDf]; omega }

omit hc in
/-- 10.2.1, with a derivation function. -/
def CTR_DRBG.df (l : Limits) (h : Table3 E ctr_len l ∧ Table3.df l := by decide) : Mechanism :=
  have hc := h.1.2.1.2
  { l with
    highest := h.1.1
    unit := 8
    min_length security_strength := security_strength
    WorkingState := WorkingState E
    Instantiate_algorithm _ e n p :=
      CTR_DRBG_Instantiate_algorithm.df E ctr_len hc e n p (by have := e.2; have := n.2; have := p.2; omega)
    Reseed_algorithm _ w e a := CTR_DRBG_Reseed_algorithm.df E ctr_len hc w e a (by have := e.2; have := a.2; omega)
    Generate_algorithm w n a :=
      CTR_DRBG_Generate_algorithm.df E ctr_len hc l.reseed_interval w n a (by have := a.2; omega)
    reseeded := by simp [CTR_DRBG_Reseed_algorithm.df, CTR_DRBG_Generate_algorithm.df]; omega }

end

/-! ## 11 Assurance -/

/-- 11.4.2. -/
structure WithErrorState (D : Type) where
  drbg : D
  error_state : Bool

/-- 11.4.2: the instantiate, reseed or generate operation `f`. -/
def guarded {D α : Type} (f : D → Except Error α × D) (x : WithErrorState D) : Except Error α × WithErrorState D :=
  if x.error_state then (.error .CATASTROPHIC_ERROR_FLAG, x) else
  let (status, d) := f x.drbg
  (status, ⟨d, status matches .error .CATASTROPHIC_ERROR_FLAG⟩)

/-- 11.4.2: user intervention. -/
def intervention {S σ : Type} {k : Nat} (x : WithErrorState (DRBG S σ k)) : WithErrorState (DRBG S σ k) :=
  ⟨{ x.drbg with internal_state := .replicate k none }, false⟩

/-- 11.3.1. -/
def knownAnswerTest {D α : Type} [DecidableEq α] (calculated known : α) (x : WithErrorState D) :
    Except Error Unit × WithErrorState D :=
  if calculated = known then (.ok (), x) else (.error .CATASTROPHIC_ERROR_FLAG, { x with error_state := true })

/-! ## A.5 Converting random bits into a random number -/

/-- A.5: an output `(b₀, …, bₘ₋₁)` of the random bit generator, where `none` is its failure. -/
abbrev RandomBits (m : Nat) := Option (Vector Bool m)

/-- A.5: the number from `a` to `b`. -/
def inRange (a b : Int) (aᵢ : Fin (b - a + 1).toNat) : Int := aᵢ.val + a

/-- A.5.1, from draw `j` on. -/
def simpleDiscard (r : Nat) [NeZero r] (rbg : Nat → RandomBits (binaryLength (r - 1))) (j : Nat := 0) :
    IfEnds (Option (Fin r)) :=
  -- 1.
  match rbg j with
  | none => some none
  | some b =>
    -- 2.
    let c := natOfBitsLsb b
    -- 3.
    if h : c < r then some (some ⟨c, h⟩) else simpleDiscard r rbg (j + 1)
partial_fixpoint

/-- A.5.2, from draw `j` on. -/
def complexDiscard (r t : Nat) [NeZero r] [NeZero t] (rbg : Nat → RandomBits (binaryLength (r ^ t - 1))) (j : Nat := 0) :
    IfEnds (Option (Vector (Fin r) t)) :=
  -- 1.
  match rbg j with
  | none => some none
  | some b =>
    -- 2.
    let c := natOfBitsLsb b
    -- 3.
    if c < r ^ t then some (some (.ofFn fun i => (c / r ^ i.val : Nat) mod r)) else complexDiscard r t rbg (j + 1)
partial_fixpoint

/-- A.5.3. -/
def simpleModular (r s : Nat) [NeZero r] (rbg : RandomBits (binaryLength (r - 1) + s)) (_h : 64 ≤ s := by bound) :
    Option (Fin r) := do
  -- 1.
  let b ← rbg
  -- 2.
  let c := natOfBitsLsb b
  -- 3.
  return c mod r

/-! ## B Example pseudocode -/

section
variable {σ : Type}

/-- B. -/
def Find_state_space {S : Type} {k : Nat} (d : DRBG S σ k) : Except String (Fin k) :=
  match d.internal_state.findFinIdx? (·.isNone) with
  | some state_handle => .ok state_handle
  | none => .error "No unused internal state"

theorem DRBG.obtain_set {S : Type} {k : Nat} {d : DRBG S σ k} {state_handle i s} (source : σ) (s' : S)
    (h : d.obtain state_handle = some (i, s)) :
    ({ d with source }.set i (some s')).obtain state_handle = some (i, s') := by
  unfold obtain at h; split at h <;> simp at h
  obtain ⟨_, _, rfl, _⟩ := h
  simp [obtain, set, *]

namespace B1
variable (Get_entropy_input : Get_entropy_input String σ 1)

/-- B.1. The second part of the source is `instantiation_nonce`. -/
structure State where
  (V C : Vector Bool 440)
  (reseed_counter security_strength : Nat)
  prediction_resistance_flag : Bool

abbrev DRBG (σ : Type) := Sp80090aSecond.DRBG State (σ × BitVec 32) 10

def Hash (M : Bits) (h : M.length < 2 ^ 64 := by bound) : Vector Bool 160 := Fips180.SHA1 M
def Hash_df (M : Bits) (h : 40 + M.length < 2 ^ 64 := by bound) : Vector Bool 440 :=
  Sp80090aSecond.Hash_df SHA_1 M 440 ⟨by decide, h⟩

/-- B.1.1. -/
def Hash_DRBG_Instantiate_function (d : DRBG σ) (requested_instantiation_security_strength : Nat)
    (prediction_resistance_flag : Bool) (personalization_string : Bits) : Except String (Fin 10) × DRBG σ :=
  -- 1.
  if requested_instantiation_security_strength > 128 then (.error "Invalid requested_instantiation_security_strength", d)
  -- 2.
  else if h2 : personalization_string.length > 512 then (.error "Personalization_string too long", d) else
  -- 3.
  let security_strength := if requested_instantiation_security_strength ≤ 112 then 112 else 128
  -- 4.
  match Get_entropy_input d.source.1 security_strength security_strength 1000 prediction_resistance_flag with
  -- 5.
  | (.error status, s) => (.error status, { d with source.1 := s })
  | (.ok ⟨entropy_input, _⟩, s) =>
    -- 6.
    let instantiation_nonce := d.source.2 + 1
    let d := { d with source := (s, instantiation_nonce) }
    -- 7.
    let seed_material := entropy_input ++ bitsMsb instantiation_nonce ++ personalization_string
    -- 8., 9.
    let V := Hash_df seed_material
    -- 10.
    let C := Hash_df (byte 0x00 ++ V)
    -- 11.
    let reseed_counter := 1
    -- 12.
    match Find_state_space d with
    -- 13.
    | .error status => (.error status, d)
    -- 14., 14.1., 14.2., 14.3., 14.4., 14.5., 15.
    | .ok i => (.ok i, d.set i (some ⟨V, C, reseed_counter, security_strength, prediction_resistance_flag⟩))

/-- B.1.2. -/
def Hash_DRBG_Reseed_function (d : DRBG σ) (state_handle : Nat) (prediction_resistance_request : Bool)
    (additional_input : Bits) : Except String Unit × DRBG σ :=
  match d.obtain state_handle with
  -- 1.
  | none => (.error "State not available for the state_handle", d)
  -- 2.
  | some (i, state) =>
    -- 3.
    if h3 : additional_input.length > 512 then (.error "additional_input too long", d) else
    -- 4.
    match Get_entropy_input d.source.1 state.security_strength state.security_strength 1000
      prediction_resistance_request with
    -- 5.
    | (.error status, s) => (.error status, { d with source.1 := s })
    | (.ok ⟨entropy_input, _⟩, s) =>
      -- 6.
      let seed_material := byte 0x01 ++ state.V ++ entropy_input ++ additional_input
      -- 7., 8.
      let V := Hash_df seed_material
      -- 9.
      let C := Hash_df (byte 0x00 ++ V)
      -- 10.
      let reseed_counter := 1
      -- 11., 11.1., 11.2., 11.3., 12.
      (.ok (), { d with source.1 := s }.set i (some { state with V, C, reseed_counter }))

theorem obtain_reseeded {d d' : DRBG σ} {state_handle request a}
    (ok : Hash_DRBG_Reseed_function Get_entropy_input d state_handle request a = (.ok (), d')) :
    (d'.obtain state_handle).isSome := by
  unfold Hash_DRBG_Reseed_function at ok
  repeat' split at ok
  all_goals simp at ok
  rw [← ok, DRBG.obtain_set _ _ ‹_›]; rfl

/-- B.1.3, from step 7 on. -/
def Hash_DRBG_Generate_function.rest (d : DRBG σ) (i : Fin 10) (state : State) (requested_no_of_bits : Nat)
    (additional_input : Bits) (h : additional_input.length ≤ 512 := by bound) :
    Except String (Vector Bool requested_no_of_bits) × DRBG σ :=
  let ⟨V, C, reseed_counter, _, _⟩ := state
  -- 7.
  let V := if additional_input ≠ [] then
      -- 7.1.
      let w := Hash (byte 0x02 ++ V ++ additional_input)
      -- 7.2.
      sumMod [V, w] 0 440
    else V
  -- 8.
  let m := ceilDiv requested_no_of_bits 160
  -- 9.
  let data := V
  -- 10., 11.
  let (_, W) := forAppend m data fun data =>
    -- 11.1., 11.2.
    let w := Hash data
    -- 11.3.
    (sumMod [data] 1 440, w)
  -- 12.
  let pseudorandom_bits :=
    leftmost W requested_no_of_bits (by simpa using Nat.mul_comm .. ▸ le_ceilDiv_mul requested_no_of_bits 160)
  -- 13.
  let H := Hash (byte 0x03 ++ V)
  -- 14.
  let V := sumMod [V, H, C] reseed_counter 440
  -- 15.
  let reseed_counter := reseed_counter + 1
  -- 16., 16.1., 16.2., 17.
  (.ok pseudorandom_bits, d.set i (some { state with V, reseed_counter }))

/-- B.1.3. -/
def Hash_DRBG_Generate_function (d : DRBG σ) (state_handle requested_no_of_bits requested_security_strength : Nat)
    (prediction_resistance_request : Bool) (additional_input : Bits) :
    Except String (Vector Bool requested_no_of_bits) × DRBG σ :=
  match d.obtain state_handle with
  -- 1.
  | none => (.error "State not available for the state_handle", d)
  -- 2., 2.1., 2.2., 2.3., 2.4., 2.5.
  | some (i, state) =>
    -- 3.
    if requested_no_of_bits > 5000 then (.error "Too many bits requested", d)
    -- 4.
    else if requested_security_strength > state.security_strength then (.error "Invalid requested_security_strength", d)
    -- 5.
    else if h5 : additional_input.length > 512 then (.error "additional_input too long", d)
    -- 6.
    else if state.reseed_counter > 100000 ∨ prediction_resistance_request then
      -- 6.1.
      match ok : Hash_DRBG_Reseed_function Get_entropy_input d state_handle prediction_resistance_request
        additional_input with
      -- 6.2.
      | (.error status, d) => (.error status, d)
      | (.ok (), d) =>
        -- 6.3.
        let (_, state) := (d.obtain state_handle).get (obtain_reseeded Get_entropy_input ok)
        -- 6.4.
        Hash_DRBG_Generate_function.rest d i state requested_no_of_bits []
    else Hash_DRBG_Generate_function.rest d i state requested_no_of_bits additional_input

end B1

namespace B2
variable (Get_entropy_input : Get_entropy_input String σ 1)

/-- B.2. -/
structure State where
  (V Key : Vector Bool 256)
  (reseed_counter security_strength : Nat)

abbrev DRBG (σ : Type) := Sp80090aSecond.DRBG State σ 3

def HMAC_DRBG_Update (provided_data : Bits) (K V : Vector Bool 256) (h : provided_data.length ≤ 1160 := by bound) :
    Vector Bool 256 × Vector Bool 256 :=
  Sp80090aSecond.HMAC_DRBG_Update SHA_256 provided_data K V (by simp [SHA_256, HashFunction.outlen]; omega)

/-- B.2.1 HMAC_DRBG_Instantiate_algorithm. The result is `(V, Key, reseed_counter)`. -/
def HMAC_DRBG_Instantiate_algorithm (entropy_input personalization_string : Bits)
    (h : entropy_input.length ≤ 1000 ∧ personalization_string.length ≤ 160 := by bound) :
    Vector Bool 256 × Vector Bool 256 × Nat :=
  -- 1.
  let seed_material := entropy_input ++ personalization_string
  -- 2.
  let Key := zeros 256
  -- 3.
  let V := (Vector.replicate 32 (bitsMsb (0x01 : Byte))).flatten
  -- 4.
  let (Key, V) := HMAC_DRBG_Update seed_material Key V
  -- 5., 6.
  (V, Key, 1)

/-- B.2.1. -/
def HMAC_DRBG_Instantiate_function (d : DRBG σ) (requested_instantiation_security_strength : Nat)
    (personalization_string : Bits) : Except String (Fin 3) × DRBG σ :=
  -- 1.
  if requested_instantiation_security_strength > 256 then (.error "Invalid requested_instantiation_security_strength", d)
  -- 2.
  else if h2 : personalization_string.length > 160 then (.error "Personalization_string too long", d) else
  -- 3.
  let security_strength :=
    if requested_instantiation_security_strength ≤ 112 then 112
    else if requested_instantiation_security_strength ≤ 128 then 128
    else if requested_instantiation_security_strength ≤ 192 then 192
    else 256
  -- 4.
  let min_entropy := 3 * security_strength / 2
  -- 5.
  match Get_entropy_input d.source min_entropy min_entropy 1000 false with
  -- 6.
  | (.error status, s) => (.error status, { d with source := s })
  | (.ok ⟨entropy_input, _⟩, s) =>
    let d := { d with source := s }
    -- 7.
    let (V, Key, reseed_counter) := HMAC_DRBG_Instantiate_algorithm entropy_input personalization_string
    -- 8.
    match Find_state_space d with
    -- 9.
    | .error status => (.error status, d)
    -- 10., 10.1., 10.2., 10.3., 10.4., 11.
    | .ok i => (.ok i, d.set i (some ⟨V, Key, reseed_counter, security_strength⟩))

/-- B.2.2 HMAC_DRBG_Generate_algorithm. `none` is "Reseed required". -/
def HMAC_DRBG_Generate_algorithm (V Key : Vector Bool 256) (reseed_counter requested_no_of_bits : Nat) :
    Option (Vector Bool requested_no_of_bits × Vector Bool 256 × Vector Bool 256 × Nat) :=
  -- 1.
  if reseed_counter ≥ 10000 then none else
  -- 2., 3.
  let (V, temp) := whileShort requested_no_of_bits V [] fun V =>
    -- 3.1.
    let V : Vector Bool 256 := HMAC SHA_256 Key V (by simp [SHA_256])
    -- 3.2.
    (V, V)
  -- 4.
  let pseudorandom_bits := leftmost temp requested_no_of_bits temp.2
  -- 5.
  let (Key, V) := HMAC_DRBG_Update [] Key V
  -- 6., 7.
  some (pseudorandom_bits, V, Key, reseed_counter + 1)

/-- B.2.2. -/
def HMAC_DRBG_Generate_function (d : DRBG σ) (state_handle requested_no_of_bits requested_security_strength : Nat) :
    Except String (Vector Bool requested_no_of_bits) × DRBG σ :=
  match d.obtain state_handle with
  -- 1.
  | none => (.error "State not available for the indicated state_handle", d)
  -- 2., 2.1., 2.2., 2.3., 2.4.
  | some (i, state) =>
    -- 3.
    if requested_no_of_bits > 7500 then (.error "Too many bits requested", d)
    -- 4.
    else if requested_security_strength > state.security_strength then (.error "Invalid requested_security_strength", d)
    -- 5.
    else match HMAC_DRBG_Generate_algorithm state.V state.Key state.reseed_counter requested_no_of_bits with
      -- 6.
      | none => (.error "DRBG can no longer be used. A new instantiation is required", d)
      -- 7., 7.1., 7.2., 7.3., 8.
      | some (pseudorandom_bits, V, Key, reseed_counter) =>
        (.ok pseudorandom_bits, d.set i (some { state with V, Key, reseed_counter }))

end B2

/-- B.4: the steps in which B.3 and B.4 differ. The limit `max_input` holds for both the personalization string
and the additional input, and a reseed has no nonce. -/
structure Steps where
  (unit max_length max_input : Nat)
  min_length : (security_strength : Nat) → Nat
  nonce : BitVec 32 → Input 32 0 32 × BitVec 32
  seed_material (security_strength : Nat) :
    Input unit (min_length security_strength) max_length → Input 32 0 32 → Input unit 0 max_input → Vector Bool 256
  toSeedlen : Input unit 0 max_input → Vector Bool 256

/-- B.3. -/
def B3.steps : Steps where
  unit := 8
  max_length := 1000
  max_input := 800
  min_length security_strength := security_strength
  nonce instantiation_nonce := (⟨bitsMsb (instantiation_nonce + 1), by simp⟩, instantiation_nonce + 1)
  seed_material _ e nonce x := df AES_128 (e ++ nonce ++ x) (by have := e.2; have := nonce.2; have := x.2; bound)
  toSeedlen x := df AES_128 x (by have := x.2; omega)

/-- B.4. -/
def B4.steps : Steps where
  unit := 1
  max_length := 256
  max_input := 256
  min_length _ := 256
  nonce instantiation_nonce := (⟨[], by simp⟩, instantiation_nonce)
  seed_material _ e _ x := first 256 e e.2.1 ^^^ (padToSeedlen AES_128 x x.2.2.1 : Vector Bool 256)
  toSeedlen x := padToSeedlen AES_128 x x.2.2.1

namespace B3
variable (steps : Steps) (Get_entropy_input : Get_entropy_input String σ steps.unit)

/-- B.3. The second part of the source is `instantiation_nonce`. -/
structure State where
  (V Key : Vector Bool 128)
  (reseed_counter security_strength : Nat)

abbrev DRBG (σ : Type) := Sp80090aSecond.DRBG State (σ × BitVec 32) 5

def AES_ECB_Encrypt (Key V : Vector Bool 128) : Vector Bool 128 := AES_128.Block_Encrypt Key V

/-- B.3.1. -/
def CTR_DRBG_Update (provided_data : Vector Bool 256) (Key V : Vector Bool 128) : Vector Bool 128 × Vector Bool 128 :=
  -- 1., 2.
  let (_, temp) := whileShort 256 V [] fun V =>
    -- 2.1.
    let V := sumMod [V] 1 128
    -- 2.2., 2.3.
    (V, AES_ECB_Encrypt Key V)
  -- 3.
  let temp := leftmost temp 256 temp.2
  -- 4.
  let temp := temp ^^^ provided_data
  -- 5., 6., 7.
  (leftmost temp 128, rightmost temp 128)

/-- B.3.2. -/
def CTR_DRBG_Instantiate_function (d : DRBG σ) (requested_instantiation_security_strength : Nat)
    (personalization_string : Bits) (h : steps.unit ∣ personalization_string.length := by bound) :
    Except String (Fin 5) × DRBG σ :=
  -- 1.
  if requested_instantiation_security_strength > 128 then (.error "Invalid requested_instantiation_security_strength", d)
  -- 2.
  else if h2 : personalization_string.length > steps.max_input then (.error "Personalization_string too long", d) else
  -- 3.
  let security_strength := if requested_instantiation_security_strength ≤ 112 then 112 else 128
  -- 4.
  match Get_entropy_input d.source.1 security_strength (steps.min_length security_strength) steps.max_length true with
  -- 5.
  | (.error status, s) => (.error status, { d with source.1 := s })
  | (.ok entropy_input, s) =>
    -- 6.
    let (nonce, instantiation_nonce) := steps.nonce d.source.2
    let d := { d with source := (s, instantiation_nonce) }
    -- 7. The instantiate algorithm.
    let seed_material := steps.seed_material _ entropy_input nonce ⟨personalization_string, by bound⟩
    let (Key, V) := CTR_DRBG_Update seed_material (zeros 128) (zeros 128)
    let reseed_counter := 1
    -- 8.
    match Find_state_space d with
    -- 9.
    | .error status => (.error status, d)
    -- 10., 10.1., 10.2., 10.3., 10.4., 11.
    | .ok i => (.ok i, d.set i (some ⟨V, Key, reseed_counter, security_strength⟩))

/-- B.3.3. -/
def CTR_DRBG_Reseed_function (d : DRBG σ) (state_handle : Nat) (additional_input : Bits)
    (h : steps.unit ∣ additional_input.length := by bound) : Except String Unit × DRBG σ :=
  match d.obtain state_handle with
  -- 1.
  | none => (.error "State not available for the indicated state_handle", d)
  -- 2., 2.1., 2.2., 2.3.
  | some (i, state) =>
    -- 3.
    if h3 : additional_input.length > steps.max_input then (.error "additional_input too long", d) else
    -- 4.
    match Get_entropy_input d.source.1 state.security_strength (steps.min_length state.security_strength)
      steps.max_length true with
    -- 6.
    | (.error status, s) => (.error status, { d with source.1 := s })
    | (.ok entropy_input, s) =>
      -- 7. The reseed algorithm.
      let seed_material := steps.seed_material _ entropy_input ⟨[], by simp⟩ ⟨additional_input, by bound⟩
      let (Key, V) := CTR_DRBG_Update seed_material state.Key state.V
      let reseed_counter := 1
      -- 8., 8.1., 8.2., 8.3., 8.4., 9.
      (.ok (), { d with source.1 := s }.set i (some { state with V, Key, reseed_counter }))

theorem obtain_reseeded {d d' : DRBG σ} {state_handle a h}
    (ok : CTR_DRBG_Reseed_function steps Get_entropy_input d state_handle a h = (.ok (), d')) :
    ∃ i state, d'.obtain state_handle = some (i, state) ∧ state.reseed_counter = 1 := by
  unfold CTR_DRBG_Reseed_function at ok
  repeat' split at ok
  all_goals simp at ok
  exact ⟨_, _, ok ▸ DRBG.obtain_set _ _ ‹_›, rfl⟩

/-- B.3.4 CTR_DRBG_Generate_algorithm. `none` is "Reseed required". -/
def CTR_DRBG_Generate_algorithm (V Key : Vector Bool 128) (reseed_counter requested_number_of_bits : Nat)
    (additional_input : Input steps.unit 0 steps.max_input) :
    Option (Vector Bool requested_number_of_bits × Vector Bool 128 × Vector Bool 128 × Nat) :=
  -- 1.
  if reseed_counter > 100000 then none else
  -- 2.
  let (additional_input, Key, V) := if additional_input.val ≠ [] then
      -- 2.1.
      let additional_input := steps.toSeedlen additional_input
      -- 2.2.
      (additional_input, CTR_DRBG_Update additional_input Key V)
    else (zeros 256, Key, V)
  -- 3., 4.
  let (V, temp) := whileShort requested_number_of_bits V [] fun V =>
    -- 4.1.
    let V := sumMod [V] 1 128
    -- 4.2., 4.3.
    (V, AES_ECB_Encrypt Key V)
  -- 5.
  let returned_bits := leftmost temp requested_number_of_bits temp.2
  -- 6.
  let (Key, V) := CTR_DRBG_Update additional_input Key V
  -- 7., 8.
  some (returned_bits, V, Key, reseed_counter + 1)

/-- B.3.4, step 7. -/
def CTR_DRBG_Generate_function.step7 (d : DRBG σ) (i : Fin 5) (state : State)
    (prediction_resistance_request reseed_required_flag : Bool) (additional_input : Input steps.unit 0 steps.max_input) :
    Except String (State × Input steps.unit 0 steps.max_input) × DRBG σ :=
  -- 7.
  if reseed_required_flag ∨ prediction_resistance_request then
    -- 7.1.
    match ok : CTR_DRBG_Reseed_function steps Get_entropy_input d i additional_input additional_input.2.2.2 with
    -- 7.2.
    | (.error status, d) => (.error status, d)
    | (.ok (), d) =>
      -- 7.3., 7.3.1., 7.3.2., 7.3.3.
      let (_, state) := (d.obtain i).get (by obtain ⟨_, _, e, _⟩ := obtain_reseeded _ _ ok; simp [e])
      -- 7.4., 7.5.
      (.ok (state, ⟨[], by simp⟩), d)
  else (.ok (state, additional_input), d)

theorem CTR_DRBG_Generate_function.step7_stale {d d' : DRBG σ} {i state request flag a state' a' n}
    (h7 : step7 steps Get_entropy_input d i state request flag a = (.ok (state', a'), d'))
    (h8 : CTR_DRBG_Generate_algorithm steps state'.V state'.Key state'.reseed_counter n a' = none) : flag = false := by
  cases flag
  · rfl
  · simp only [step7, true_or, ite_true] at h7
    split at h7 <;> simp at h7
    obtain ⟨_, _, e, fresh⟩ := obtain_reseeded _ _ ‹_›
    simp [← h7.2, e] at h7
    simp [CTR_DRBG_Generate_algorithm, ← h7.1, fresh] at h8

/-- B.3.4, from step 7 on. -/
def CTR_DRBG_Generate_function.loop (d : DRBG σ) (i : Fin 5) (state : State) (requested_no_of_bits : Nat)
    (prediction_resistance_request reseed_required_flag : Bool) (additional_input : Input steps.unit 0 steps.max_input) :
    Except String (Vector Bool requested_no_of_bits) × DRBG σ :=
  match _h7 : step7 steps Get_entropy_input d i state prediction_resistance_request reseed_required_flag
    additional_input with
  | (.error status, d) => (.error status, d)
  | (.ok (state, additional_input), d) =>
    -- 8.
    match _h8 : CTR_DRBG_Generate_algorithm steps state.V state.Key state.reseed_counter requested_no_of_bits
      additional_input with
    -- 9., 9.1., 9.2.
    | none => loop d i state requested_no_of_bits prediction_resistance_request true additional_input
    -- 10., 10.1., 10.2., 10.3., 10.4., 11.
    | some (pseudorandom_bits, V, Key, reseed_counter) =>
      (.ok pseudorandom_bits, d.set i (some { state with V, Key, reseed_counter }))
termination_by (!reseed_required_flag).toNat
decreasing_by simp [step7_stale _ _ _h7 _h8]

/-- B.3.4. -/
def CTR_DRBG_Generate_function (d : DRBG σ) (state_handle requested_no_of_bits requested_security_strength : Nat)
    (prediction_resistance_request : Bool) (additional_input : Bits)
    (h : steps.unit ∣ additional_input.length := by bound) : Except String (Vector Bool requested_no_of_bits) × DRBG σ :=
  match d.obtain state_handle with
  -- 1.
  | none => (.error "State not available for the indicated state_handle", d)
  -- 2., 2.1., 2.2., 2.3., 2.4.
  | some (i, state) =>
    -- 3.
    if requested_no_of_bits > 4000 then (.error "Too many bits requested", d)
    -- 4.
    else if requested_security_strength > state.security_strength then (.error "Invalid requested_security_strength", d)
    -- 5.
    else if h5 : additional_input.length > steps.max_input then (.error "additional_input too long", d)
    -- 6.
    else CTR_DRBG_Generate_function.loop steps Get_entropy_input d i state requested_no_of_bits
      prediction_resistance_request false ⟨additional_input, by bound⟩

end B3
end

end Standards.Sp80090aSecond
