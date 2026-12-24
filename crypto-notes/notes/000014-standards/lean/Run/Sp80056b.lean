import Run.Fips186
import Run.Sp80056a
import Run.Sp80090b
import Standards.Sp80056b

/-! A number may be written in bytes. A public key is `n e`, and a private key is 0, 1 or 2 for its format and then
its components. Lists, streams and primality tests are written as in Run/Fips186.lean, and methods of key derivation
and MACs as in Run/Sp80056a.lean. Real numbers are those of Run/Sp80090b.lean. -/
namespace Run.Sp80056b
open Standards Standards.Sp80056b Run.Domain
open Rfc8017 (Positive PublicKey)
open Run.Fips186 (given nats one stream such test two)
open Run.Sec1 (pick)
open Run.Sp800108 (result)
open Run.Sp80056a (mac method num out string)

open Run.Rfc8017 in
instance (n e d p q) : Decidable (Valid n e d p q) := by unfold Valid; infer_instance
instance (P p q K) : Decidable (KeyPair P p q K) := by cases K <;> unfold KeyPair <;> infer_instance
instance (nBits x) : Decidable (PermittedError Rat nBits x) := by unfold PermittedError; infer_instance
instance (x) : Decidable (MGF.PermittedSeeds x) := by unfold MGF.PermittedSeeds; infer_instance
instance (w x) : Decidable (PermittedIdentifier w x) := by unfold PermittedIdentifier; infer_instance
instance (c x) : Decidable (RecommendedPartyUInfo c x) := by unfold RecommendedPartyUInfo; infer_instance
instance (a b c x) : Decidable (PermittedRecipient a b c x) := by unfold PermittedRecipient; infer_instance
instance (a b c) : Decidable (PermittedLengths a b c) := by unfold PermittedLengths; infer_instance
instance (U V f) : Decidable (Family.PermittedIdentifiers U V f) := by
  cases f <;> unfold Family.PermittedIdentifiers <;> infer_instance
instance (x) : Decidable (PermittedMacKeys x) := by unfold PermittedMacKeys; infer_instance
instance (U V) : Decidable (PermittedLabels U V) := by unfold PermittedLabels; infer_instance
instance (n) : Decidable (PermittedModulus n) := by unfold PermittedModulus; infer_instance
open Run.Rfc8017 in
instance (n e d p q) : Decidable (probabilistic.PermittedInput n e d p q) := by
  unfold probabilistic.PermittedInput; infer_instance
instance (n e p q) : Decidable (deterministic.PermittedSizes n e p q) := by
  unfold deterministic.PermittedSizes; infer_instance
instance (n e p q) : Decidable (deterministic.PermittedExponent n e p q) := by
  unfold deterministic.PermittedExponent; infer_instance
open Run.Rfc8017 in
instance (n e d p q) : Decidable (deterministic.PermittedInput n e d p q) := by
  unfold deterministic.PermittedInput; infer_instance

abbrev optional := @Sp80056a.optional
def positive : Reader Positive := such num _
def publicKey : Reader PublicKey := do pure ⟨← positive, ← positive⟩
def basic : Reader Basic := do pure ⟨← positive, ← positive⟩
def primeFactor : Reader PrimeFactor := do pure ⟨← positive, ← positive, ← positive⟩
def crt : Reader CRT := do pure ⟨← positive, ← positive, ← positive, ← positive, ← positive, ← num, ← num, ← num⟩
def privateKey : Reader PrivateKey := do
  ← pick [.basic <$> basic, .primeFactor <$> primeFactor, .crt <$> crt]
def rbg (n : Nat) : Reader (RBG n) := optional do vector? n (← bytes)
def below (n : Nat) : Reader (Fin n) := do let ⟨x, h⟩ ← such num (· < n); pure ⟨x, h⟩

/-- `fail` for C.2, or the stream for C.1, which begins with a value for `i = 0`. -/
def recovery (n : Positive) : Reader (Method n) := do
  pure ((← optional (stream (below n))).elim .deterministic .probabilistic)

/-- The approved functions, then SHAKE128 with outputs of `L` bytes and messages of fewer than `max` bytes. -/
def hash : Reader Hash := do
  if let some (_, H) := Rfc2104.hashes[← nat]? then return H
  let (L, max) := (← nat, ← nat)
  let ⟨h⟩ ← given (0 < L ∧ L ≤ L ∧ L + L < max)
  pure (.ofBitsLsb L L max (fun M _ => Fips202.SHAKE128 M _) h)

def fin {n : Nat} (x : Option (Fin n)) : List Value := one (x.map (·.val))
def both {n : Nat} (x : Option (Vector Byte n × Vector Byte n)) : List Value :=
  x.elim [.fail] fun (a, b) => [.bytes a, .bytes b]
/-- `fail fail` if the precondition does not hold. -/
def provided {p : Prop} [Decidable p] (f : p → Option (List Value)) : Reader (List Value) :=
  if h : p then f h else pure [.fail, .fail]

/-- The number that is read if it is in the range, and otherwise 2. -/
def choice : Reader Choice := do
  let m ← num
  pure fun _ _ => if h : _ then ⟨m, h⟩ else ⟨2, by omega⟩

def shown {α : Type} (f : α → List Nat) (x : IfEnds (Option (PublicKey × α))) : Option (List Value) := do
  pure ((← x).elim [.fail] fun (P, K) => nats ([P.n.val, P.e.val] ++ f K))
def showBasic (K : Basic) : List Nat := [K.n, K.d]
def showPrimeFactor (K : PrimeFactor) : List Nat := [K.p, K.q, K.d]
def showCRT (K : CRT) : List Nat := [K.n, K.e, K.d, K.p, K.q, K.dP, K.dQ, K.qInv]

def generator1 {α : Type} (name : String) (g : α → List Nat) (f : (s nBits e : Nat) → Primes → Choice →
    nBits % 2 = 0 → IfEnds (Option (PublicKey × α))) : Op := op name do
  let (s, nBits, e, m) := (← nat, ← nat, ← num, ← choice)
  let primes ← stream (optional do pure (← num, ← num))
  provided fun h => shown g (f s nBits e (some <| primes ·) m h)

/-- Each pair of factors comes with the exponent for which it is generated. -/
def generator2 {α : Type} (name : String) (g : α → List Nat) (f : (s nBits eBits : Nat) → Exponents eBits →
    (Nat → Primes) → Choice → nBits % 2 = 0 → IfEnds (Option (PublicKey × α))) : Op := op name do
  let (s, nBits, eBits, m) := (← nat, ← nat, ← nat, ← choice)
  let RBG ← stream (optional (such num _))
  let primes ← stream (optional do pure (← num, ← num, ← num))
  provided fun h => shown g (f s nBits eBits RBG (fun e j => some do
    let (e', p, q) ← primes j
    guard (e = e')
    pure (p, q)) m h)

/-- A primality test, `k` numbers, and the keys. -/
def validator {α : Type} (name : String) (k : Nat) (key : PublicKey → Reader α)
    (f : Fips186.Test → List Nat → (P : PublicKey) → α → IfEnds Bool) : Op := op name do
  let (T, x, P) := (← test, ← (List.range k).mapM fun _ => num, ← publicKey)
  pure [truth (← f T x P (← key P))]

def onBasic (name : String) (k : Nat)
    (f : Fips186.Test → List Nat → (P : PublicKey) → Basic → Method P.n → IfEnds Bool) : Op := op name do
  let (T, x, P, K) := (← test, ← (List.range k).mapM fun _ => num, ← publicKey, ← basic)
  pure [truth (← f T x P K (← recovery P.n))]

/-- The formats of sections 8 and 9 in order, and `none` if a required identifier is null. The text is optional. -/
def macData : Reader (Option Bits) := do
  let (i, U, V, a, b, t) := (← nat, ← string, ← string, ← bytes, ← bytes, ← optional string)
  let form {p : Prop} [Decidable p] (without : p → Bits) (with' : Bits → p → Bits) : Option Bits :=
    Sp800108.guard fun h => some (t.elim (without h) (with' · h))
  [form (KAS1.MacDataV U V b a (_h := ·)) (@KAS1.MacDataV U V b a),
    form (KAS2.unilateralV U V a b (_h := ·)) (@KAS2.unilateralV U V a b),
    form (KAS2.unilateralU U V a b (_h := ·)) (@KAS2.unilateralU U V a b),
    form (KAS2.bilateralV U V a b (_h := ·)) (@KAS2.bilateralV U V a b),
    form (KAS2.bilateralU U V a b (_h := ·)) (@KAS2.bilateralU U V a b),
    form (KTS_OAEP.MacDataV U V a (_h := ·)) (@KTS_OAEP.MacDataV U V a)][i]?

/-- 0: the keying material. 1: whether it is the next argument. 2: the provider's tag. 3: the recipient's result. -/
def finish {L : Nat} (DKM : Option (Vector Bool L)) : Reader Value := do
  let kind ← nat
  if kind = 0 then return result DKM
  if kind = 1 then return truth (result DKM == (← value))
  let (M, n, data) := (← mac, ← nat, ← macData)
  let tag ← if kind = 3 then string else pure []
  pure <| Option.getD (dflt := .fail) do
    let (⟨μ, M⟩, data) := (← M, ← data)
    let DKM ← vector? (μ + (L - μ)) (← DKM)
    Sp800108.guard fun h : M.Admits n data =>
      some (if kind = 2 then result (some (provide M n DKM data h)) else result (receive M n DKM data tag h))

/-- A string and a method, whose `FixedInfo` has the string between the values that U and V send. -/
def derivation : Reader (Σ L, Bytes → Bytes → Sp80056a.KeyDerivation L) := do
  let (x, ⟨L, KDM⟩) := (← string, ← method)
  pure ⟨L, fun a b => KDM (Sp80056c.bits a ++ x ++ Sp80056c.bits b)⟩

def sent {n L : Nat} (x : IfEnds (Option (Vector Byte n × Vector Bool L))) : Reader (List Value) := do
  let x ← x
  pure (out (x.map (·.1)) ++ [← finish (x.map (·.2))])

def keying (MacKeyLen : Nat) (K : Option Bytes) : Reader Value := do
  let some K := K | finish (L := 0) none
  finish (Sp800108.guard fun h => some (KTS_OAEP.keyingMaterial MacKeyLen K h))

def family : Reader Family := pick [.KAS1, .KAS2, .KTS_OAEP]
def scheme : Reader Scheme := pick [.KAS1_basic, .KAS1_Party_V_confirmation, .KAS2_basic, .KAS2_Party_V_confirmation,
  .KAS2_Party_U_confirmation, .KAS2_bilateral_confirmation, .KTS_OAEP_basic, .KTS_OAEP_Party_V_confirmation]
/-- The values for U and for V. -/
def parties (f : Standards.Sp80056a.Party → Bool) : List Value := [truth (f .U), truth (f .V)]

def ops : List Op := [
  op "len" do let x ← num; pure (nats [len x, nLen x]),
  op "inv" do pure (one (inv (← num) (← num))),
  op "lengths" do pure [truth (PermittedLengths (← nat) (← nat) (← nat))],
  op "I2BS" do let (X, n) := (← num, ← nat); provided fun h => some [.bytes (I2BS X n h)],
  op "BS2I" do let S ← bytes; provided fun h => some (nats [BS2I S h]),
  op "iteration" do pure (one (probabilistic.iteration (← positive) (← nat) (← num) (← num))),
  op "recover" do let n ← positive; pure (two (RecoverPrimeFactors n (← positive) (← positive) (← recovery n))),
  op "C1-input" do pure [truth (probabilistic.PermittedInput (← positive) (← positive) (← positive) (← num) (← num))],
  op "C2-sizes" do pure [truth (deterministic.PermittedSizes (← num) (← num) (← num) (← num))],
  op "C2-exponent" do pure [truth (deterministic.PermittedExponent (← num) (← num) (← num) (← num))],
  op "C2-input" do pure [truth (deterministic.PermittedInput (← positive) (← positive) (← positive) (← num) (← num))],
  op "cbrt" do pure [Sp80090b.real (cbrt (← nat : Rat))],
  op "E" do let nBits ← nat; pure [Sp80090b.real (E Rat nBits), .int (estimate Rat nBits)],
  op "ES" do let nBits ← nat; pure [.int (ES Rat nBits), truth (approved nBits)],
  op "table2" (pure (table2.flatMap fun (a, b) => [.int a, .int b])),
  op "adequate" do pure [truth (adequate Rat (← nat) (← nat))],
  op "identifier" do pure [truth (PermittedIdentifier (← flag) (← string))],
  op "family" do let f ← family; pure (parties f.keyPair ++ parties f.unilateral ++ [truth f.bilateral]),
  op "scheme" do
    let s ← scheme
    pure (.int s.family.ctorIdx :: parties s.provider ++ parties s.renews ++ parties s.assures),
  op "identifiers" do let f ← family; pure [truth (f.PermittedIdentifiers (← string) (← string))],
  op "MacKeys" do pure [truth (PermittedMacKeys (← Sp80056a.counted string))],
  op "labels" do pure [truth (PermittedLabels (← string, ← string) (← string, ← string))],
  op "modulus" do pure [truth (PermittedModulus (← num))],
  -- Each cell as a string, with 0 for U and 1 for V.
  op "table3" do
    let f ← family
    pure ([Assurance.IKA, .KF, .KC, .K_CI, .FS].map fun a => .bits ((table3 f a).map (· matches .V))),
  op "PartyUInfo" do
    let (some U, some V, some x) := (← Sp80056a.items, ← Sp80056a.items, ← Sp80056a.items) | failure
    Sp800108.guard fun h => some [truth (RecommendedPartyUInfo ⟨[.fixed [1]], U, V, [], [], h⟩ x)],
  op "recipient" do pure [truth (PermittedRecipient (← flag) (← flag) (← flag) (← string))],
  op "MacData" do
    let (s, P, R, a, b) := (← vector? 6 (← bytes), ← string, ← string, ← bytes, ← bytes)
    let t ← optional string
    provided fun h => some [Fips180.output (t.elim (MacData s P R a b (_h := h)) (MacData s P R a b · h))],
  op "format" do pure ((← macData).elim [.fail, .fail] ([Fips180.output ·])),
  op "inRange" do pure [truth (inRange (← num))],
  op "apart" do pure [truth (apart (← nat) (← num) (← num))],
  op "criteria" do pure [truth (criteria (← nat) (← num) (← num) (← num) (← num))],
  op "Valid" do pure [truth (Valid (← num) (← num) (← num) (← num) (← num))],
  op "KeyPair" do pure [truth (KeyPair (← publicKey) (← num) (← num) (← privateKey))],
  op "consistent" do let (P, d, m) := (← publicKey, ← num, ← num); provided fun h => some [truth (consistent P d m h)],
  op "revalidate" do
    let (P, d, m, status) := (← publicKey, ← num, ← num, ← nat)
    provided fun h => do pure [truth (← revalidate P d m (some (status = 1)) h)],
  generator1 "rsakpg1-basic" showBasic (@rsakpg1_basic Rat _ _ _ _ _ _),
  generator1 "rsakpg1-prime-factor" showPrimeFactor (@rsakpg1_prime_factor Rat _ _ _ _ _ _),
  generator1 "rsakpg1-crt" showCRT (@rsakpg1_crt Rat _ _ _ _ _ _),
  generator2 "rsakpg2-basic" showBasic (@rsakpg2_basic Rat _ _ _ _ _ _),
  generator2 "rsakpg2-prime-factor" showPrimeFactor (@rsakpg2_prime_factor Rat _ _ _ _ _ _),
  generator2 "rsakpg2-crt" showCRT (@rsakpg2_crt Rat _ _ _ _ _ _),
  op "exponent" do
    let eBits ← nat
    let RBG : Exponents eBits := let x := (such num _).run (← get); fun _ => x.map (·.1)
    pure [truth (RBG (← num)).isSome],
  -- The probability as a fraction.
  op "error" do pure [truth (PermittedError Rat (← nat) ((← nat : Rat) / (← nat : Rat)))],
  op "checkLength" do pure [truth (checkLength (← nat) (← num))],
  op "checkFactors" do pure [truth (← checkFactors (← test) (← nat) (← num) (← num) (← num) (← num))],
  onBasic "check-basic" 1 fun T x P K => K.check T x[0]! P,
  validator "check-prime-factor" 1 (fun _ => primeFactor) fun T x P K => K.check T x[0]! P,
  validator "check-crt" 2 (fun _ => crt) fun T x P K => K.check T x[0]! x[1]! P,
  onBasic "rsakpv1-basic" 3 fun T x => rsakpv1_basic Rat T x[0]! x[1]! x[2]!,
  validator "rsakpv1-prime-factor" 3 (fun _ => primeFactor) fun T x => rsakpv1_prime_factor Rat T x[0]! x[1]! x[2]!,
  validator "rsakpv1-crt" 3 (fun _ => crt) fun T x => rsakpv1_crt Rat T x[0]! x[1]! x[2]!,
  onBasic "rsakpv2-basic" 3 fun T x => rsakpv2_basic Rat T x[0]! x[1]! x[2]!,
  validator "rsakpv2-prime-factor" 3 (fun _ => primeFactor) fun T x => rsakpv2_prime_factor Rat T x[0]! x[1]! x[2]!,
  validator "rsakpv2-crt" 3 (fun _ => crt) fun T x => rsakpv2_crt Rat T x[0]! x[1]! x[2]!,
  onBasic "pkv-basic" 2 fun T x => basic_pkv Rat T x[0]! x[1]!,
  validator "pkv-prime-factor" 2 (fun _ => primeFactor) fun T x => prime_factor_pkv Rat T x[0]! x[1]!,
  validator "pkv-crt" 2 (fun _ => crt) fun T x => crt_pkv Rat T x[0]! x[1]!,
  op "RSAEP" do pure (fin (RSAEP (← publicKey) (← num))),
  op "RSADP" do pure (fin (RSADP (← privateKey) (← num))),
  op "GENERATE" do let P ← publicKey; pure (both (← RSASVE.GENERATE P (← stream (rbg _)))),
  op "RECOVER" do pure (out (RSASVE.RECOVER (← privateKey) (← bytes))),
  op "MGF" do pure (out (MGF (← hash) (← bytes) (← nat))),
  op "seeds" do pure [truth (MGF.PermittedSeeds (← Sp80056a.counted bytes))],
  op "ENCRYPT" do
    let (H, G, P, K, A) := (← hash, ← hash, ← publicKey, ← bytes, ← bytes)
    let seed ← rbg H.L
    provided fun h => some (out (KTS_OAEP.U H G P K A seed h)),
  op "DECRYPT" do
    let (H, G, K, C, A) := (← hash, ← hash, ← privateKey, ← bytes, ← bytes)
    provided fun h => some (Sec1.out (KTS_OAEP.V H G K C A h)),
  op "KAS1-U" do
    let P ← publicKey
    let (random, N, ⟨_, KDM⟩) := (← stream (rbg _), ← optional bytes, ← derivation)
    sent (KAS1.U KDM P random N),
  op "KAS1-V" do
    let (K, C, N, ⟨_, KDM⟩) := (← privateKey, ← bytes, ← bytes, ← derivation)
    pure [← finish (KAS1.V KDM K C N)],
  op "KAS2-U" do
    let (K, P) := (← privateKey, ← publicKey)
    let (random, C, ⟨_, KDM⟩) := (← stream (rbg _), ← optional bytes, ← derivation)
    sent (KAS2.U KDM K P random C),
  op "KAS2-V" do
    let (K, P) := (← privateKey, ← publicKey)
    let (random, C, ⟨_, KDM⟩) := (← stream (rbg _), ← bytes, ← derivation)
    sent (KAS2.V KDM K P random C),
  op "KTS-confirm" do pure [← keying (← nat) (← optional bytes)]]

end Run.Sp80056b
