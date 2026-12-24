import Standards.Fips203.Fast
import Standards.Sp80038d.Fast
import Standards.Sp80056b

/-!
# SP 800-227, Recommendations for Key-Encapsulation Mechanisms (September 2025), second text

A probabilistic algorithm is a tree of fair coin flips with results at its leaves. It can be run on given
coins, as in Equations 4 and 5, and the probability of an event is a rational number. A protocol is one such
algorithm for the whole run, with the channel as a function on each message. Keys are strings of bits, and
`Γ` stands for `Π`.
-/
namespace Standards.Sp800227Second
open Sp80056c (bits regroup regrouped)
set_option exponentiation.threshold 2040

/-! ## 2 Overview -/

/-- 3.3: why an algorithm gives no result. -/
inductive Stop
  | generator | refused | endless
  deriving DecidableEq

/-- 2.2: the result of a deterministic algorithm. -/
abbrev Det := Except Stop

/-- 3.3: a result of another document, where `none` is a refusal, or a loop that does not end. -/
def refusing {α : Type} (x : Option α) : Det α := x.elim (.error .refused) .ok
def ending {α : Type} (x : IfEnds α) : Det α := x.elim (.error .endless) .ok

/-- 2.2: a probabilistic algorithm. -/
inductive Prob (α : Type)
  | leaf (result : Det α)
  | flip (next : Bool → Prob α)

namespace Prob
variable {α β : Type}

/-- 2.2: one algorithm after another. -/
def bind : Prob α → (α → Prob β) → Prob β
  | leaf (.ok a), f => f a
  | leaf (.error why), _ => leaf (.error why)
  | flip next, f => flip fun b => (next b).bind f

instance : Monad Prob where
  pure a := leaf (.ok a)
  bind := bind

instance : MonadLift Det Prob := ⟨leaf⟩

/-- 2.2: a uniformly random string of bits, and of bytes. -/
def random : (n : Nat) → Prob (Vector Bool n)
  | 0 => pure #v[]
  | n + 1 => do let r ← random n; flip fun b => pure (r.push b)

def randomBytes (n : Nat) : Prob (Vector Byte n) := bytesOfBitsMsb <$> random (8 * n)

/-- Equation 4, Equation 5: the result on the coins `r`, with those left over. The generator fails if they run out. -/
def run : Prob α → (r : Bits) → Det (α × Bits)
  | leaf result, r => (·, r) <$> result
  | flip _, [] => .error .generator
  | flip next, b :: r => (next b).run r

/-- 2.2: the probability that the algorithm gives a result in `E`. -/
def Pr (E : α → Bool) : Prob α → Rat
  | leaf (.ok a) => if E a then 1 else 0
  | leaf (.error _) => 0
  | flip next => ((next 0).Pr E + (next 1).Pr E) / 2

end Prob
open Prob (random randomBytes)

/-- Definition 1. -/
structure KEM where
  ParamSets : Type
  (EK DK C : ParamSets → Type)
  KeyGen : (p : ParamSets) → Prob (EK p × DK p)
  Encaps : (p : ParamSets) → EK p → Prob (Bits × C p)
  Decaps : (p : ParamSets) → DK p → C p → Det Bits

namespace KEM
variable (Γ : KEM)

/-- Definition 2: the experiment gives `K` and `K′`. -/
def experiment (p : Γ.ParamSets) : Prob (Bits × Bits) := do
  let (ek, dk) ← Γ.KeyGen p
  let (K, c) ← Γ.Encaps p ek
  return (K, ← Γ.Decaps p dk c)

/-- Definition 2: `ε` is the probability that counts as negligible. -/
def Correct (ε : Rat) : Prop := ∀ p, 1 - ε ≤ (Γ.experiment p).Pr fun (K, K') => K = K'

end KEM

/-- 2.2 Example 1, with keys of `r` and `s` bits. -/
def DONOTUSE (r s : Nat) : KEM where
  ParamSets := Unit
  EK _ := Vector Bool r
  DK _ := Vector Bool r
  C _ := Vector Bool s
  KeyGen _ := (fun r => (r, r)) <$> random r
  Encaps _ _ := (fun s => (s.toList, s)) <$> random s
  Decaps _ _ c := .ok c

/-- 2.2 Example 2: a public-key encryption scheme. -/
structure PKE where
  ParamSets : Type
  (EK DK C : ParamSets → Type)
  KeyGen : (p : ParamSets) → Prob (EK p × DK p)
  Encrypt : (p : ParamSets) → EK p → Bits → Prob (C p)
  Decrypt : (p : ParamSets) → DK p → C p → Det Bits

/-- 2.2 Example 2, with keys of `ℓ p` bits. -/
def KEMFROMPKE (E : PKE) (ℓ : E.ParamSets → Nat) : KEM :=
  { E with
    Encaps p ek := do let s ← random (ℓ p); return (s, ← E.Encrypt p ek s)
    Decaps := E.Decrypt }

/-- Figure 3: an adversary flips coins, puts questions of type `Q`, and at last guesses a bit. -/
inductive Adversary (Q : Type)
  | guess (b' : Bool)
  | flip (next : Bool → Adversary Q)
  | ask (question : Q) (next : Det Bits → Adversary Q)

/-- Figure 3: the adversary with its oracle. -/
def Adversary.against {Q : Type} (oracle : Q → Det Bits) : Adversary Q → Prob Bool
  | guess b' => pure b'
  | flip next => .flip fun b => (next b).against oracle
  | ask q next => (next (oracle q)).against oracle

namespace KEM
variable (Γ : KEM) (p : Γ.ParamSets)

/-- Figure 2, Figure 3: an adversary who is given `ek`, `c` and `K_b`, and may submit the `c*` with `allowed c c*`. -/
abbrev Strategy (allowed : Γ.C p → Γ.C p → Prop) := Γ.EK p → (c : Γ.C p) → Bits → Adversary {c' // allowed c c'}

/-- Figure 2, Figure 3: the challenger, who returns `true` for WIN. -/
def challenge {allowed : Γ.C p → Γ.C p → Prop} (A : Γ.Strategy p allowed) : Prob Bool := do
  let (ek, dk) ← Γ.KeyGen p
  let (K₀, c) ← Γ.Encaps p ek
  let K₁ ← random K₀.length
  .flip fun b => (· = b) <$> (A ek c (if b then K₁ else K₀)).against fun c' => Γ.Decaps p dk c'.val

/-- Definition 3, Definition 4: `bounded` stands for the bound on computation. -/
def Indistinguishable (allowed : ∀ p, Γ.C p → Γ.C p → Prop) (bounded : ∀ p, Γ.Strategy p (allowed p) → Prop)
    (ε : Rat) : Prop :=
  ∀ p A, bounded p A → ((Γ.challenge p A).Pr id - 1 / 2).abs ≤ ε

def IND_CPA := Γ.Indistinguishable fun _ _ _ => False
def IND_CCA := Γ.Indistinguishable fun _ c c' => c' ≠ c

/-! ## 4 Using KEMs -/

/-- Figure 4: `KA` and `KB`, where `toBob` and `toAlice` say what arrives of each message. -/
def establish (toBob : Γ.EK p → Γ.EK p) (toAlice : Γ.C p → Γ.C p) : Prob (Det Bits × Bits) := do
  let (ek, dk) ← Γ.KeyGen p
  let (KB, c) ← Γ.Encaps p (toBob ek)
  return (Γ.Decaps p dk (toAlice c), KB)

end KEM

/-- 4.3: the bits of `K` from position `start` on, `length` in number. -/
structure Segment (n : Nat) where
  start : Nat
  length : Nat
  inside : start + length ≤ n

/-- 4.3. -/
def Segment.of (K : Bits) (s : Segment K.length) : Vector Bool s.length :=
  have := s.inside
  .ofFn fun i => K[s.start + i.val]

def Segment.Apart {n : Nat} (segments : List (Segment n)) : Prop :=
  segments.Pairwise fun s t => s.start + s.length ≤ t.start ∨ t.start + t.length ≤ s.start

def truncate (K : Bits) (ℓ : Nat) (h : ℓ ≤ K.length := by bound) : Vector Bool ℓ := Segment.of K ⟨0, ℓ, by omega⟩

/-- 4.3: the security strength of a shorter key. -/
def derivedStrength (ofK length : Nat) (ofKDM : Option Nat) : Nat := ofKDM.toList.foldl min (min ofK length)

/-- 4.4.1: the two parties. -/
inductive Role
  | E | D

/-- 4.4.1. -/
def Role.other : Role → Role
  | E => D
  | D => E

/-- 4.4.1: `KC_Step_Label` for message 1 or 2, in ASCII. -/
def label (second : Bool) (provider : Role) : Vector Byte 6 :=
  #v['K', 'C', '_', if second then '2' else '1', '_', match provider with | .E => 'E' | .D => 'D'].map
    fun c => .ofNat 8 c.toNat

/-- 4.4.1: what each party contributes. -/
structure Contributions where
  (ID Eph Extra : Role → Bits)

/-- 4.4.1. -/
def MAC_Data (second : Bool) (P : Role) (x : Contributions) : Bits :=
  bits (label second P) ++ [x.ID, x.Eph, x.Extra].flatMap fun field => field P ++ field P.other

/-- 4.4.1: the ephemeral data of the decapsulator, for a targeted security strength of `s` bits. -/
inductive Fresh (s : Nat)
  | ephemeral (ek : Bits)
  | nonce (N : Bits) (long : s ≤ N.length)

/-- 4.4.1. -/
def Fresh.Eph {s : Nat} (c : Bits) : Fresh s → Role → Bits
  | _, .E => c
  | ephemeral ek, .D => ek
  | nonce N _, .D => N

/-- 4.4.2: `KC_Key` of `μ` bits and `Data_Key`. -/
def parse (μ : Nat) (material : Bits) : Det (Bits × Bits) :=
  if μ ≤ material.length then .ok (material.splitAt μ) else .error .refused

/-- 4.4: a MAC algorithm with the length of its tags fixed (C.1). -/
abbrev MAC := (key data : Bits) → Det Bits

/-- C.1: verification, as a step that aborts. -/
def MAC.Ver (mac : MAC) (key data t : Bits) : Det Unit := do
  if (← mac key data) ≠ t then throw .refused

/-- 4.4.1: encapsulation keys and ciphertexts as strings. -/
structure Wire (Γ : KEM) (p : Γ.ParamSets) where
  ek : Γ.EK p → Bits
  c : Γ.C p → Bits

section
variable {Γ : KEM} {p : Γ.ParamSets}

/-- Figure 5: the results of Alice and Bob. Without a derivation function, `KDF` is `pure` (4.4.2). -/
def confirmation (W : Wire Γ p) (KDF : Bits → Det Bits) (μ : Nat) (mac : MAC) (IDA ExtraA IDB ExtraB : Bits)
    (toBob : Γ.EK p × Bits × Bits → Γ.EK p × Bits × Bits)
    (toAlice : Γ.C p × Bits × Bits × Bits → Γ.C p × Bits × Bits × Bits) : Prob (Det Bits × Bits) := do
  let data ek c IDA IDB ExtraA ExtraB := MAC_Data false .E
    ⟨fun | .D => IDA | .E => IDB, (Fresh.ephemeral (s := 0) (W.ek ek)).Eph (W.c c), fun | .D => ExtraA | .E => ExtraB⟩
  let (ek, dk) ← Γ.KeyGen p
  let (ek', IDA', ExtraA') := toBob (ek, IDA, ExtraA)
  let (KB0, c) ← Γ.Encaps p ek'
  let (KBkc, KB1) ← (KDF KB0 >>= parse μ :)
  let t ← mac KBkc (data ek' c IDA' IDB ExtraA' ExtraB)
  let (c', t', IDB', ExtraB') := toAlice (c, t, IDB, ExtraB)
  let alice := do
    let (KAkc, KA1) ← Γ.Decaps p dk c' >>= KDF >>= parse μ
    mac.Ver KAkc (data ek c' IDA IDB' ExtraA ExtraB') t'
    return KA1
  return (alice, KB1)

end

/-- 4.5, 5.2.1: a symmetric-key encryption scheme. -/
structure Sym where
  Encrypt : (K m : Bits) → Prob Bits
  Decrypt : (K c : Bits) → Det Bits

/-- Figure 6: the certificate that the CA publishes, for a key pair that Alice holds. -/
def possession {Γ : KEM} {p : Γ.ParamSets} (Ξ : Sym) (H : Bits → Det Bits) (CertGen : Γ.EK p → Bits → Prob Bits)
    (ek : Γ.EK p) (dk : Γ.DK p) (ID : Bits) (toAlice : Γ.C p × Bits → Γ.C p × Bits) : Prob Bits := do
  let (K, c) ← Γ.Encaps p ek
  let cert ← CertGen ek ID
  let HB ← H cert
  let (c', ccert') := toAlice (c, ← Ξ.Encrypt K cert)
  let HA ← (Γ.Decaps p dk c' >>= (Ξ.Decrypt · ccert') >>= H :)
  if HA ≠ HB then (throw .refused : Det Unit)
  return cert

/-- 4.6.1: the parameter sets that are chosen, and the way back from `dk` to `ek` in each component. -/
structure Choice (Γ₁ Γ₂ : KEM) where
  chosen : Γ₁.ParamSets × Γ₂.ParamSets → Prop
  ek₁ : ∀ p, Γ₁.DK p → Γ₁.EK p
  ek₂ : ∀ p, Γ₂.DK p → Γ₂.EK p

/-- 4.6.1: the type of `KeyCombine`, with `p` first. -/
abbrev Combiner (Γ₁ Γ₂ : KEM) := (p : Γ₁.ParamSets × Γ₂.ParamSets) → (K₁ K₂ : Bits) → Γ₁.C p.1 → Γ₂.C p.2 →
  Γ₁.EK p.1 → Γ₂.EK p.2 → Det Bits

/-- 4.6.1: `C[Π₁, Π₂]`. -/
@[reducible] def composite {Γ₁ Γ₂ : KEM} (ch : Choice Γ₁ Γ₂) (KeyCombine : Combiner Γ₁ Γ₂) : KEM where
  ParamSets := {p // ch.chosen p}
  EK p := Γ₁.EK p.1.1 × Γ₂.EK p.1.2
  DK p := Γ₁.DK p.1.1 × Γ₂.DK p.1.2
  C p := Γ₁.C p.1.1 × Γ₂.C p.1.2
  KeyGen _ := do
    let (ek₁, dk₁) ← Γ₁.KeyGen _
    let (ek₂, dk₂) ← Γ₂.KeyGen _
    return ((ek₁, ek₂), (dk₁, dk₂))
  Encaps p := fun (ek₁, ek₂) => do
    let (K₁, c₁) ← Γ₁.Encaps _ ek₁
    let (K₂, c₂) ← Γ₂.Encaps _ ek₂
    return (← KeyCombine p K₁ K₂ c₁ c₂ ek₁ ek₂, (c₁, c₂))
  Decaps p := fun (dk₁, dk₂) (c₁, c₂) => do
    KeyCombine p (← Γ₁.Decaps _ dk₁ c₁) (← Γ₂.Decaps _ dk₂ c₂) c₁ c₂ (ch.ek₁ _ dk₁) (ch.ek₂ _ dk₂)

/-- 4.6.1: the composite strings `ek₁ ‖ ek₂` and `c₁ ‖ c₂`. -/
def Wire.composite {Γ₁ Γ₂ : KEM} {ch : Choice Γ₁ Γ₂} {KeyCombine} {p : (composite ch KeyCombine).ParamSets}
    (W₁ : Wire Γ₁ p.1.1) (W₂ : Wire Γ₂ p.1.2) : Wire (composite ch KeyCombine) p :=
  ⟨fun ek => W₁.ek ek.1 ++ W₂.ek ek.2, fun c => W₁.c c.1 ++ W₂.c c.2⟩

/-- 4.6.1: the same KEM with a copy of `ek` retained in `dk`. -/
@[reducible] def KEM.retaining (Γ : KEM) : KEM :=
  { Γ with
    DK p := Γ.DK p × Γ.EK p
    KeyGen p := (fun (ek, dk) => (ek, dk, ek)) <$> Γ.KeyGen p
    Decaps p dk := Γ.Decaps p dk.1 }

/-- 4.6.2: the interpretation of inputs separated by commas. -/
abbrev Encoding (α : Type) := List (List α) → List α

/-- Equation 11, Equation 14: `KDM` has `OtherInput` built in, as in SP 800-56A, and is one of Equations 12 and 13. -/
def combine {L : Nat} (KDM : Sp80056a.KeyDerivation L) (tuple : Encoding Byte) (S : List Bytes) : Det Bits :=
  (·.toList) <$> refusing (KDM (tuple S))

/-- 4.6.2: when a combiner is approved, given for each secret whether an approved method generated it. -/
def Approved.SP800_56C (approved : List Bool) : Bool := 1 < approved.length ∧ approved.any id
def Approved.SP800_133 (approved : List Bool) : Bool := approved.all id

/-- Equation 15. -/
def KeyCombine {Γ₁ Γ₂ : KEM} (H : Bits → Det Bits) (tuple : Encoding Bool) (W₁ : ∀ p, Wire Γ₁ p) (W₂ : ∀ p, Wire Γ₂ p)
    (domain_sep : Γ₁.ParamSets × Γ₂.ParamSets → Bits) : Combiner Γ₁ Γ₂ := fun p K₁ K₂ c₁ c₂ ek₁ ek₂ =>
  H (tuple [K₁, K₂, (W₁ _).c c₁, (W₂ _).c c₂, (W₁ _).ek ek₁, (W₂ _).ek ek₂, domain_sep p])

/-- Equation 16. -/
def keysOnly {Γ₁ Γ₂ : KEM} (KDF : Bits → Det Bits) (tuple : Encoding Bool) : Combiner Γ₁ Γ₂ :=
  fun _ K₁ K₂ _ _ _ _ => KDF (tuple [K₁, K₂])

/-! ## 5 Examples -/

/-- 5.1.1: a scheme in which each party sends one message, and derives the key from its own secret and the message of
the other. -/
structure Agreement where
  (Public Private : Type)
  generate : Prob (Public × Private)
  (U V : Private → Public → Det Bits)

/-- 5.1.1. -/
@[reducible] def Agreement.kem {P : Type} (A : P → Agreement) : KEM where
  ParamSets := P
  EK p := (A p).Public
  DK p := (A p).Private
  C p := (A p).Public
  KeyGen p := (A p).generate
  Encaps p ek := do let (Q, d) ← (A p).generate; return (← (A p).U d ek, Q)
  Decaps p := (A p).V

/-- 5.1.1: domain parameters with a security strength and a method of validation. -/
structure Curve where
  K : Fq
  D : Domain K
  [positive : NeZero D.n]
  s : Nat
  method : Sp80056a.ECC.Method D

attribute [instance] Curve.positive

open Sp80056a in
/-- 5.1.1: a point is sent as two numbers, which the recipient validates. -/
@[reducible] def ECDH_KEM {L : Nat} (KDM : KeyDerivation L) : KEM := Agreement.kem fun p : Curve =>
  { Public := Option (Nat × Nat)
    Private := ECC.KeyPair p.D
    generate := do
      let pair ← refusing (ECC.extraRandomBits p.D p.s (some (← random _)))
      return (Point.val (some pair.Q), pair)
    U pair Q := do (·.toList) <$> refusing (onePassDH.U KDM p.D (← refusing (ECC.fullValidation p.D Q)) pair)
    V pair Q := (·.toList) <$> refusing (onePassDH.V KDM p.D p.method pair.d (some Q)) }

/-- 5.1.2: a KEM whose output is a secret value `Z`, followed by a key-derivation method. -/
@[reducible] def KEM.derived (Γ : KEM) (KDM : Bits → Det Bits) : KEM :=
  { Γ with
    Encaps p ek := do let (Z, c) ← Γ.Encaps p ek; return (← KDM Z, c)
    Decaps p dk c := Γ.Decaps p dk c >>= KDM }

open Sp80056b in
/-- 5.1.2: the KEM whose output is `Z`, for a key-pair generator of SP 800-56B and a source of random strings. -/
@[reducible] def RSASVE (generate : (nBits e : Nat) → Prob (Rfc8017.PublicKey × PrivateKey))
    (strings : (ℓ : Nat) → Prob (Nat → RBG ℓ)) : KEM where
  ParamSets := {p : Nat × Nat // p.1 ∈ table2.map (·.1)}
  EK _ := Rfc8017.PublicKey
  DK _ := PrivateKey
  C _ := Bytes
  KeyGen p := generate p.1.1 p.1.2
  Encaps _ ek := do
    let (Z, C) ← (ending (RSASVE.GENERATE ek (← strings _)) >>= refusing :)
    return (bits Z, C)
  Decaps _ dk C := (fun Z : Vector Byte _ => bits Z) <$> refusing (RSASVE.RECOVER dk C)

/-- 5.1.2. -/
@[reducible] def RSASVE_KEM (generate : Nat → Nat → Prob (Rfc8017.PublicKey × Sp80056b.PrivateKey))
    (strings : (ℓ : Nat) → Prob (Nat → RBG ℓ)) (KDM : Bits → Det Bits) : KEM := (RSASVE generate strings).derived KDM

/-- 5.1.3. -/
inductive ML_KEM.ParamSets
  | ML_KEM_512 | ML_KEM_768 | ML_KEM_1024

/-- 5.1.3. -/
@[reducible] def ML_KEM.ParamSets.fips : ParamSets → Fips203.ParameterSet
  | ML_KEM_512 => Fips203.ML_KEM_512
  | ML_KEM_768 => Fips203.ML_KEM_768
  | ML_KEM_1024 => Fips203.ML_KEM_1024

open Fips203 in
/-- 5.1.3: a key that fails its check in FIPS 203 is refused. -/
@[reducible] def ML_KEM : KEM where
  ParamSets := ML_KEM.ParamSets
  EK p := Vector Byte (384 * p.fips.k + 32)
  DK p := Vector Byte (768 * p.fips.k + 96)
  C p := Vector Byte (32 * (p.fips.du * p.fips.k + p.fips.dv))
  KeyGen p := do
    let d ← randomBytes 32
    let z ← randomBytes 32
    (ending (@ML_KEM.KeyGen p.fips _ d z) >>= refusing :)
  Encaps p ek :=
    if h : _ then do
      let (K, c) ← (ending (@ML_KEM.Encaps p.fips _ ek (← randomBytes 32) h) >>= refusing :)
      return (bits K, c)
    else .leaf (.error .refused)
  Decaps p dk c :=
    if h : _ then (fun K : Vector Byte 32 => bits K) <$> ending (@ML_KEM.Decaps p.fips _ dk c h) else .error .refused

open Fips203 in
/-- 3.2: the same on strings of any length, with all input checks of FIPS 203. -/
def ML_KEM.checked : KEM where
  ParamSets := ML_KEM.ParamSets
  EK _ := Bytes
  DK _ := Bytes
  C _ := Bytes
  KeyGen p := (Prod.map Vector.toList Vector.toList) <$> KEM.KeyGen ML_KEM p
  Encaps p ek := do (Prod.map id Vector.toList) <$> KEM.Encaps ML_KEM p (← refusing (@EncapsulationKeyCheck p.fips ek))
  Decaps p dk c := do
    KEM.Decaps ML_KEM p (← refusing (@DecapsulationKeyCheck p.fips _ dk)) (← refusing (@CiphertextCheck p.fips c))

/-- 5.2.1. -/
@[reducible] def KD_PKE (Γ : KEM) (Ξ : Sym) : PKE :=
  { Γ with
    C p := Γ.C p × Bits
    Encrypt p ek m := do let (K, c) ← Γ.Encaps p ek; return (c, ← Ξ.Encrypt K m)
    Decrypt p dk c := Γ.Decaps p dk c.1 >>= (Ξ.Decrypt · c.2) }

/-- Figure 7: the message that Alice obtains. -/
def PKE.send (E : PKE) (p : E.ParamSets) (m : Bits) (toBob : E.EK p → E.EK p) (toAlice : E.C p → E.C p) :
    Prob Bits := do
  let (ek, dk) ← E.KeyGen p
  E.Decrypt p dk (toAlice (← E.Encrypt p (toBob ek) m))

/-- 5.2.2: the party who relies on a certificate checks it and extracts the key. -/
abbrev Opening (Key : Type) := (cert : Bits) → Det Key

/-- 5.2.3. -/
structure Signatures where
  (VK SK : Type)
  Sign : SK → Bits → Prob Bits
  Ver : VK → (σ m : Bits) → Bool

/-! In the following, `cert` is the certificate as it arrives. -/
section
variable {Γ ΓA ΓB : KEM} {p : Γ.ParamSets} {pA : ΓA.ParamSets} {pB : ΓB.ParamSets}

/-- Figure 8: the results of Alice and Bob. -/
def unilateral (W : Wire Γ p) (mac : MAC) (dk : Γ.DK p) (cert : Bits) («open» : Opening (Γ.EK p))
    (toAlice : Γ.C p → Γ.C p) (toBob : Bits → Bits) : Prob (Bits × Det Bits) := do
  let (KB, c) ← Γ.Encaps p (← «open» cert)
  let KA ← Γ.Decaps p dk (toAlice c)
  let t ← mac KA (W.c (toAlice c))
  return (KA, do mac.Ver KB (W.c c) (toBob t); return KB)

/-- Figure 9: the results of Alice and Bob. Here `cert` is the certificate that Bob sends. -/
def ephemeral (S : Signatures) (transcript : Γ.EK p → S.VK → Γ.C p → (cert : Bits) → Bits)
    (KDF : Bits → Det (Bits × Bits)) (vkB : S.VK) (skB : S.SK) (cert : Bits) («open» : Opening S.VK)
    (toBob : Γ.EK p → Γ.EK p) (toAlice : Bits × Bits × Γ.C p → Bits × Bits × Γ.C p) :
    Prob (Det (Bits × Bits) × Bits × Bits) := do
  let (ek, dk) ← Γ.KeyGen p
  let (KB, c) ← Γ.Encaps p (toBob ek)
  let σ ← S.Sign skB (transcript (toBob ek) vkB c cert)
  let bob ← KDF KB
  let (cert', σ', c') := toAlice (cert, σ, c)
  let alice := do
    let vk ← «open» cert'
    if !S.Ver vk σ' (transcript ek vk c' cert') then throw .refused
    Γ.Decaps p dk c' >>= KDF
  return (alice, bob)

/-- Figure 10: the results of Alice and Bob. -/
def staticEphemeral (H : List Bits → Det Bits) (dkB : Γ.DK p) (cert : Bits) («open» : Opening (Γ.EK p))
    (toBob : Γ.EK p × Γ.C p → Γ.EK p × Γ.C p) (toAlice : Γ.C p → Γ.C p) : Prob (Det Bits × Det Bits) := do
  let ekB ← «open» cert
  let (ek, dk) ← Γ.KeyGen p
  let (KB, cB) ← Γ.Encaps p ekB
  let (ek', cB') := toBob (ek, cB)
  let (K, c) ← Γ.Encaps p ek'
  let KB' ← Γ.Decaps p dkB cB'
  return (do H [← Γ.Decaps p dk (toAlice c), KB], H [K, KB'])

/-- Figure 11: the results of Alice and Bob. -/
def bilateral (H : List Bits → Det Bits) (dkA : ΓA.DK pA) (dkB : ΓB.DK pB) (certA certB : Bits)
    (openA : Opening (ΓA.EK pA)) (openB : Opening (ΓB.EK pB)) (toBob : Γ.EK p × ΓB.C pB → Γ.EK p × ΓB.C pB)
    (toAlice : Γ.C p × ΓA.C pA → Γ.C p × ΓA.C pA) : Prob (Det Bits × Det Bits) := do
  let ekB ← openB certB
  let ekA ← openA certA
  let (ek, dk) ← Γ.KeyGen p
  let (KB, cB) ← ΓB.Encaps pB ekB
  let (ek', cB') := toBob (ek, cB)
  let (K, c) ← Γ.Encaps p ek'
  let (KA, cA) ← ΓA.Encaps pA ekA
  let KB' ← ΓB.Decaps pB dkB cB'
  let (c', cA') := toAlice (c, cA)
  return (do H [← Γ.Decaps p dk c', ← ΓA.Decaps pA dkA cA', KB], H [K, KA, KB'])

end

/-! ## C Cryptographic components -/

/-- Table 1: the hash functions under HMAC. -/
inductive Hmac
  | SHA_256 | SHA_512_256 | SHA_384 | SHA_512 | SHA3_256 | SHA3_384 | SHA3_512

/-- Table 1. -/
def Hmac.hash : Hmac → Sp80056c.ApprovedHash
  | SHA_256 => Sp80056c.SHA_256 | SHA_512_256 => Sp80056c.SHA_512_256 | SHA_384 => Sp80056c.SHA_384
  | SHA_512 => Sp80056c.SHA_512 | SHA3_256 => Sp80056c.SHA3_256 | SHA3_384 => Sp80056c.SHA3_384
  | SHA3_512 => Sp80056c.SHA3_512

/-- Table 1: AES with a key of `128 + 64 * i` bits, if the key has that length. -/
def AES (i : Fin 3) (key : Bits) : Det (Vector Bool 128 → Vector Bool 128) :=
  let on {n} (f : Fips197.Block → Vector Byte n → Fips197.Block) : Det _ :=
    if h : key.length = 8 * n then .ok (onBits (n := 16) (f · (bytesOfBitsMsb (first _ key)))) else .error .refused
  match i with
  | 0 => on Fips197.AES_128
  | 1 => on Fips197.AES_192
  | 2 => on Fips197.AES_256

/-- Table 1: the rows, with the inputs that the table leaves open. -/
inductive Algorithm
  | HMAC (h : Hmac)
  | KMAC (v : Sp800108.Variant) (L : Fin (2 ^ 2040)) (S : Bits)
  | CMAC (i : Fin 3)
  | GMAC (i : Fin 3) (IV : Bits)

namespace Algorithm

/-- Table 1. -/
def MacOutputBits : Algorithm → Nat
  | HMAC h => 8 * h.hash.L
  | KMAC _ L _ => L
  | _ => 128

/-- Table 1: the largest security strength, and whether a key of `μ` bits is permissible at strength `s`. -/
def strongest : Algorithm → Nat
  | KMAC .KMAC128 .. => 128
  | CMAC i | GMAC i _ => 128 + 64 * i.val
  | _ => 256

def Permits (a : Algorithm) (μ s : Nat) : Bool :=
  128 ≤ s && s ≤ a.strongest && match a with
    | CMAC _ | GMAC .. => μ = a.strongest
    | _ => s ≤ μ ∧ μ ≤ 512

/-- C.1: all lengths that SP 800-38D permits. -/
def lengths : Sp80038d.Supported := open Sp80038d in
  ⟨fun ℓ => ℓ ≤ 2 ^ 39 - 256 ∧ 8 ∣ ℓ, fun ℓ => ℓ ≤ 2 ^ 64 - 1 ∧ 8 ∣ ℓ, fun ℓ => 1 ≤ ℓ ∧ ℓ ≤ 2 ^ 64 - 1 ∧ 8 ∣ ℓ,
    by simp [PermittedP], by simp [PermittedA], by simp [PermittedIV]⟩

/-- C.1: `MacOutput`, refused if the algorithm does not take its inputs. -/
def MacOutput : (a : Algorithm) → (key data : Bits) → Det (Vector Bool a.MacOutputBits)
  | HMAC h, key, data =>
    if hk : key.length < 2 ^ h.hash.B ∧ data.length < 2 ^ h.hash.B - 8 * h.hash.B then
      .ok ((Sp80056c.HMAC_hash h.hash).PRF ⟨key, hk.1⟩ data hk.2)
    else .error .refused
  | KMAC v L S, key, data =>
    if _ : key.length < 2 ^ 2040 ∧ S.length < 2 ^ 2040 then
      .ok (regrouped (v.KMAC (regroup key) · L (regroup S) (by have := L.isLt; simp; omega)) data)
    else .error .refused
  | CMAC i, key, data => do return Sp80038b.CMAC (← AES i key) data 128
  | GMAC i IV, key, data => do
    have : Sp80038d.TagLength 128 := ⟨by decide⟩
    if h : _ then return Sp80038d.GMAC (← AES i key) lengths 128 IV data h else throw Stop.refused

/-- C.1: `MacTag`. -/
def MacTag (a : Algorithm) (MacTagBits : Nat) (h : 64 ≤ MacTagBits ∧ MacTagBits ≤ a.MacOutputBits := by bound) :
    MAC := fun key data => do
  let out ← a.MacOutput key data
  return truncate out MacTagBits

end Algorithm

/-- C.2: a random nonce, by the strength of its generator and the length of its random string. -/
def RandomNonce.Adequate (s strength length : Nat) : Bool := s ≤ strength ∧ s ≤ length
def RandomNonce.Preferred (s strength length : Nat) : Bool := s ≤ strength ∧ 2 * s ≤ length

/-- C.2: component 4, for successive nonces given as a timestamp and a sequence number. -/
def Stamped : List (Nat × Nat) → Bool
  | (t, i) :: (t', i') :: rest => (if t' = t then i < i' else t < t' ∧ i' = 0) ∧ Stamped ((t', i') :: rest)
  | _ => true

end Standards.Sp800227Second
