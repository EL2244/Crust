import Run.Sec1
import Run.Sp80056c
import Standards.Sp80056a

/-! A number may be written in bytes. FFC domain parameters are `p q g`, or `b i` for row `i` of `safePrimes`. An
operation for a scheme reads the keys, a key-derivation method and what to do with its output. It first obtains the
assurances that the scheme assumes of static keys. -/
namespace Run.Sp80056a
open Standards Standards.Sp80056a Run.Domain
open Run.Sec1 (pick draws)
open Run.Sp800108 (hashes variants result)
open Run.Sp800186 (onDomain)
open Sec1 (Interval whole)

instance (s) : Decidable (PermittedStrength s) := by unfold PermittedStrength; infer_instance
instance (a s) : Decidable (PermittedGenerator a s) := by unfold PermittedGenerator; infer_instance
instance (e n x) : Decidable (PermittedEphemData e n x) := by unfold PermittedEphemData; infer_instance
instance (f a b s) : Decidable (RecommendedNonce f a b s) := by unfold RecommendedNonce; infer_instance
instance (D s) : Decidable (FFC.RecommendedClass D s) := by unfold FFC.RecommendedClass; infer_instance
instance (x) : Decidable (PermittedEphemeralKeys x) := by unfold PermittedEphemeralKeys; infer_instance
instance (P R) : Decidable (PermittedIdentifiers P R) := by unfold PermittedIdentifiers; infer_instance
deriving instance DecidableEq for Party, Subcategory, Primitive, Scheme, Purpose
instance (n x) : Decidable (RecommendedRandomNonce n x) := by unfold RecommendedRandomNonce; infer_instance
instance (K) : Decidable (ECC.PermittedField K) := by cases K <;> unfold ECC.PermittedField IsPrime <;> infer_instance
instance (D y) : Decidable (FFC.PermittedPublicKey D y) := by unfold FFC.PermittedPublicKey; infer_instance
instance (D N x y) : Decidable (FFC.PermittedKeyPair D N x y) := by unfold FFC.PermittedKeyPair; infer_instance
instance {K} (D : Domain K) (d Q) : Decidable (ECC.PermittedKeyPair D d Q) := by unfold ECC.PermittedKeyPair; infer_instance
instance (S P r) : Decidable (PermittedStaticPossession S P r) := by unfold PermittedStaticPossession; infer_instance
instance (S r a b) : Decidable (PermittedEphemeralPossession S r a b) := by
  unfold PermittedEphemeralPossession; infer_instance
instance (a b p) : Decidable (PermittedPurpose a b p) := by unfold PermittedPurpose; infer_instance
instance (x) : Decidable (RecommendedFixedInfo x) := by unfold RecommendedFixedInfo; infer_instance
instance (c P w x) : Decidable (Subcategory.PermittedIdentifier c P w x) := by
  unfold Subcategory.PermittedIdentifier; infer_instance
instance (U V x) : Decidable (RecommendedInput U V x) := by unfold RecommendedInput; infer_instance

def num : Reader Nat := do
  match ← value with
  | .int (.ofNat n) => pure n
  | .bytes x => pure (natOfBytesBE x)
  | _ => failure
def string : Reader Bits := do Modes.bits (← value)
def interval (n : Nat) : Reader (Interval n) := do
  let d ← num
  if h : _ then pure ⟨d, h⟩ else failure
/-- `fail`, or what `x` reads. -/
def optional {α : Type} (x : Reader α) : Reader (Option α) := do
  if (← get).head? == some .fail then let _ ← value; pure none else some <$> x
/-- A string of `l` bits is written as a number of `l + 1` bits that begins with 1. -/
def returned (l : Nat) : Reader (Returned l) := optional do
  let c ← num
  guard (c.log2 = l)
  pure (bitsMsb (.ofNat l c))
def counted {α : Type} (x : Reader α) : Reader (List α) := do (List.range (← nat)).mapM fun _ => x
def out {n : Nat} (x : Option (Vector Byte n)) : List Value := [x.elim .fail (.bytes ·)]
def number (x : Option Nat) : Value := x.elim .fail (.int ·)

/-- 0: `Z` itself. 1: its hash value. 2: one step. 3: the auxiliary function without a counter. 4: two steps with HMAC in
feedback mode, with the counter last. The nonce stands between the two parts of `FixedInfo`. -/
def method : Reader (Σ L, Bits → KeyDerivation L) := do
  let (kind, L) := (← nat, ← nat)
  if kind = 0 then return ⟨L, fun _ Z => vector? L (Sp80056c.bits Z)⟩
  if kind = 1 then
    let (_, H) ← pick hashes
    return ⟨_, fun _ Z => Sp800108.guard fun h => some (H.hash (Sp80056c.bits Z) h)⟩
  let (a, b) := (← string, ← string)
  if kind = 4 then
    let ((_, H), salt, IV, c) := (← pick hashes, ← bytes, ← string, ← Sp800108.counter (← nat))
    if h : _ ∧ _ then
      return ⟨L, fun N => twoStep (.HMAC H) {fields := [.value, .Context, .counter]} (mode := .feedback c)
        ⟨L, IV, ⟨[], a ++ N ++ b, []⟩, h.1⟩ ⟨salt, h.2⟩⟩
    else failure
  let ((_, choice), rest) := (← pick Sp80056c.choices, ← counted value)
  let A ← (← choice L 100000 rest)
  if kind = 2 then return ⟨L, fun N => oneStep A (a ++ N ++ b)⟩
  return ⟨L, fun N Z => Sp800108.guard fun h => vector? L ((A.H (Sp80056c.bits Z ++ a ++ N ++ b) h).toList.take L)⟩

/-- The rows of Table 5, with the hash functions in the order of SP 800-56C. A refusal of the parameters is the inner `none`. -/
def mac : Reader (Option (Σ μ, MACAlgorithm μ)) := do
  let i ← nat
  if i ≥ 13 then return ← [⟨_, AES_128_CMAC⟩, ⟨_, AES_192_CMAC⟩, ⟨_, AES_256_CMAC⟩][i - 13]?.map some
  let μ ← nat
  if let some (_, H) := hashes[i]? then return Sp800108.guard fun h => some ⟨μ, HMAC H μ h⟩
  let ((_, v), n, S) := (← variants[i - 11]?, ← nat, ← string)
  return Sp800108.guard fun h => some ⟨μ, KMAC v μ n S h⟩

/-- The formats of section 6 in order, then that of 5.9.1 with each string, then a string as it is. -/
def macData : Reader Bits := do
  let i ← nat
  if i = 17 then return ← string
  let (U, V, a, b, t) := (← string, ← string, ← bytes, ← bytes, ← bytes)
  let (a', b') := (Sp80056c.bits a, Sp80056c.bits b)
  [C2e2s.unilateralU U V a b t, C2e2s.unilateralV U V a b t, C2e2s.bilateralU U V a b t, C2e2s.bilateralV U V a b t,
    C1e2s.unilateralU U V a b' t, C1e2s.unilateralV U V a t, C1e2s.bilateralU U V a b' t, C1e2s.bilateralV U V a b' t,
    C1e1s.unilateralV U V a t,
    C0e2s.unilateralU U V a' b' t, C0e2s.unilateralV U V a' t, C0e2s.bilateralU U V a' b' t,
    C0e2s.bilateralV U V a' b' t,
    MacData KC_1_U U V a' b' t, MacData KC_1_V U V a' b' t, MacData KC_2_U U V a' b' t, MacData KC_2_V U V a' b' t][i]?

/-- 0: the keying material. 1: whether it is the next argument. 2: the provider's tag. 3: the recipient's result. -/
def finish {L : Nat} (DKM : Option (Vector Bool L)) : Reader (List Value) := do
  let kind ← nat
  if kind = 0 then return [result DKM]
  if kind = 1 then return [truth (result DKM == (← value))]
  let (M, n, data) := (← mac, ← nat, ← macData)
  let tag ← if kind = 3 then string else pure []
  pure [Option.getD (dflt := .fail) do
    let ⟨μ, M⟩ ← M
    let DKM ← vector? (μ + (L - μ)) (← DKM)
    Sp800108.guard fun h : M.Admits n data =>
      some (if kind = 2 then result (some (provide M n DKM data h)) else result (receive M n DKM data tag h))]

def scheme (f : {L : Nat} → (Bits → KeyDerivation L) → Option (Vector Bool L)) : Reader (List Value) := do
  let ⟨_, KDM⟩ ← method
  finish (f KDM)

namespace FFC

def domain : Reader FFC := do
  if (← get).head? == some (.bits []) then
    let (p, _) ← value *> pick safePrimes
    if h : _ then pure (.safe p h) else failure
  else
    let (p + 1) ← num | failure
    let (q + 1) ← num | failure
    pure { p := p + 1, q := q + 1, g := .ofNat _ (← num) }

def on (name : String) (f : FFC → Reader (List Value)) : Op := op ("ffc-" ++ name) do f (← domain)

variable (D : FFC)
def element : Reader (GF D.p) := do GF.ofNat? _ (← num)
def pair : Reader D.KeyPair := do pure ⟨← interval _, ← element D⟩
def validation : Reader D.Method := do
  if ← flag then if h : _ then pure (.partially h) else failure else pure .fully
/-- One's own static key pair and the other party's static public key. -/
def own : Reader (Option D.KeyPair) := do
  let (x, y) := (← num, ← num)
  pure do
    guard (D.fips186PrivateKey x ∧ D.consistent x y)
    Sp800108.guard fun h => do pure ⟨⟨x, h⟩, ← D.fullValidation y⟩
def other : Reader (Option (GF D.p)) := D.fullValidation <$> num
def shown (k : Option D.KeyPair) : List Value := k.elim [.fail] fun k => [.int k.x, .int k.y.val]

def ops : List Op := [
  on "domain" fun D => pure [.int D.p, .int D.q, .int D.g.val],
  on "strength" fun D => pure [number D.safeStrength, number D.fips186Strength, number D.strength],
  on "selectable" fun D => do pure [truth (D.selectable (← nat))],
  on "class" fun D => do pure [truth (D.RecommendedClass (← nat))],
  on "public" fun D => do pure [truth (D.PermittedPublicKey (← element D))],
  on "inputs" fun D => do let (N, s) := (← nat, ← nat); pure [truth (D.safeInputs N s), truth (D.fips186Inputs N s)],
  on "extra" fun D => do let (N, s) := (← nat, ← nat); pure (shown D (D.extraRandomBits N s (← returned _))),
  on "testing" fun D => do let (N, s) := (← nat, ← nat); pure (shown D (← D.testingCandidates N s (← draws (returned _)))),
  on "private" fun D => do let (N, x) := (← nat, ← num); pure [truth (D.fips186PrivateKey x), truth (D.safePrivateKey N x)],
  on "consistent" fun D => do pure [truth (D.consistent (← num) (← num))],
  on "key" fun D => do
    let (x, y) := (← num, ← num)
    pure [truth (D.safePrivateKey (len D.q) x && D.consistent x y && (D.fullValidation y).isSome)],
  on "pair" fun D => do pure [truth (D.PermittedKeyPair (← nat) (← num) (← num))],
  on "validate" fun D => do pure [number (((← validation D).validate (← num)).map GF.val)],
  on "DH" fun D => do pure (out (D.DH (← interval _) (← element D))),
  on "MQV" fun D => do pure (out (D.MQV (← interval _) (← element D) (← interval _) (← element D) (← element D))),
  on "EphemPubKey" fun D => do pure [.bytes (D.EphemPubKey (← element D))],
  on "dhHybrid1" fun D => do
    let (m, s, y, e, t) := (← validation D, ← own D, ← other D, ← pair D, ← optional num)
    scheme fun KDM => do dhHybrid1 (KDM []) D m (← s).x (← y) e t,
  on "mqv2" fun D => do
    let (m, s, y, e, t) := (← validation D, ← own D, ← other D, ← pair D, ← optional num)
    scheme fun KDM => do MQV2 (KDM []) D m (← s).x (← y) e t,
  on "dhEphem" fun D => do
    let (m, e, t) := (← validation D, ← pair D, ← optional num)
    scheme fun KDM => dhEphem (KDM []) D m e t,
  on "dhHybridOneFlow-U" fun D => do
    let (s, y, e) := (← own D, ← other D, ← pair D)
    scheme fun KDM => do dhHybridOneFlow.U (KDM []) D (← s).x (← y) e,
  on "dhHybridOneFlow-V" fun D => do
    let (m, s, y, t) := (← validation D, ← own D, ← other D, ← optional num)
    scheme fun KDM => do dhHybridOneFlow.V (KDM []) D m (← s).x (← y) t,
  on "mqv1-U" fun D => do
    let (s, y, e) := (← own D, ← other D, ← pair D)
    scheme fun KDM => do MQV1.U (KDM []) D (← s).x (← y) e,
  on "mqv1-V" fun D => do
    let (m, s, y, t) := (← validation D, ← own D, ← other D, ← optional num)
    scheme fun KDM => do MQV1.V (KDM []) D m (← s) (← y) t,
  on "dhOneFlow-U" fun D => do
    let (y, e) := (← other D, ← pair D)
    scheme fun KDM => do dhOneFlow.U (KDM []) D (← y) e,
  on "dhOneFlow-V" fun D => do
    let (m, s, t) := (← validation D, ← own D, ← optional num)
    scheme fun KDM => do dhOneFlow.V (KDM []) D m (← s).x t,
  on "dhStatic-U" fun D => do
    let (s, y, N) := (← own D, ← other D, ← string)
    scheme fun KDM => do dhStatic.U KDM D (← s).x (← y) N,
  on "dhStatic-V" fun D => do
    let (s, y, N) := (← own D, ← other D, ← optional string)
    scheme fun KDM => do dhStatic.V KDM D (← s).x (← y) N]

end FFC

namespace ECC
variable {K : Fq} (D : Domain K)

/-- A candidate, where `b` is the point at infinity. -/
def candidate : Reader (Option (Nat × Nat)) := do
  if (← get).head? == some (.bits []) then let _ ← value; pure none else pure (some (← num, ← num))
def affine (K : Fq) : Reader (K × K) := do pure (← K.ofNat? (← num), ← K.ofNat? (← num))
def pair : Reader (ECC.KeyPair D) := do pure ⟨← interval _, ← affine K⟩
def validation : Reader (ECC.Method D) := do
  if ← flag then if h : _ then pure (.partially h) else failure else pure .fully
def own : Reader (Option (ECC.KeyPair D)) := do
  let (d, Q) := (← num, ← candidate)
  pure do
    guard (ECC.privateKey D d ∧ ECC.consistent D d Q)
    Sp800108.guard fun h => do pure ⟨⟨d, h⟩, ← ECC.fullValidation D Q⟩
def other : Reader (Option (K × K)) := ECC.fullValidation D <$> candidate
def shown (k : Option (ECC.KeyPair D)) : List Value := k.elim [.fail] fun k => .int k.d :: showPoint (some k.Q)

def ops : List Op := List.flatten [
  onDomain "strength" fun D => pure [number (ECC.strength D)],
  onDomain "selectable" fun D => do pure [truth (ECC.selectable D (← nat))],
  onDomain "extra" fun D => do pure (shown D (ECC.extraRandomBits D (← nat) (← returned _))),
  onDomain "testing" fun D => do pure (shown D (← ECC.testingCandidates D (← nat) (← draws (returned _)))),
  onDomain "private" fun D => do pure [truth (ECC.privateKey D (← num))],
  onDomain "consistent" fun D => do pure [truth (ECC.consistent D (← num) (← candidate))],
  onDomain "pair" fun D => do pure [truth (ECC.PermittedKeyPair D (← num) (← candidate))],
  onDomain "validate" fun D => do pure (showPoint ((← validation D).validate (← candidate))),
  onDomain "partial" fun D => do pure (showPoint (ECC.partialValidation D (← candidate))),
  onDomain "CDH" fun {K} D => do pure (out (ECC.CDH D (← interval _) (← affine K))),
  onDomain "avf" fun {K} D => do pure [.int (ECC.avf D (← affine K))],
  onDomain "MQV" fun {K} D => do
    pure (out (ECC.MQV D (← interval _) (← affine K) (← interval _) (← affine K) (← affine K))),
  onDomain "EphemPubKey" fun {K} _ => do pure [.bytes (ECC.EphemPubKey (← affine K))],
  -- The other party's public key is encoded as in SEC 1.
  onDomain "encoded" fun D => do
    let (m, d, Q) := (← validation D, ← interval D.n, Sec1.octetsToPoint D.toCurve (← bytes))
    scheme fun KDM => onePassDH.V (KDM []) D m d (Q.map Point.val),
  onDomain "fullUnified" fun D => do
    let (m, s, Q, e, R) := (← validation D, ← own D, ← other D, ← pair D, ← optional candidate)
    scheme fun KDM => do fullUnified (KDM []) D m (← s).d (← Q) e R,
  onDomain "fullMqv" fun D => do
    let (m, s, Q, e, R) := (← validation D, ← own D, ← other D, ← pair D, ← optional candidate)
    scheme fun KDM => do fullMQV (KDM []) D m (← s).d (← Q) e R,
  onDomain "ephemeralUnified" fun D => do
    let (m, e, R) := (← validation D, ← pair D, ← optional candidate)
    scheme fun KDM => ephemeralUnified (KDM []) D m e R,
  onDomain "onePassUnified-U" fun D => do
    let (s, Q, e) := (← own D, ← other D, ← pair D)
    scheme fun KDM => do onePassUnified.U (KDM []) D (← s).d (← Q) e,
  onDomain "onePassUnified-V" fun D => do
    let (m, s, Q, R) := (← validation D, ← own D, ← other D, ← optional candidate)
    scheme fun KDM => do onePassUnified.V (KDM []) D m (← s).d (← Q) R,
  onDomain "onePassMqv-U" fun D => do
    let (s, Q, e) := (← own D, ← other D, ← pair D)
    scheme fun KDM => do onePassMQV.U (KDM []) D (← s).d (← Q) e,
  onDomain "onePassMqv-V" fun D => do
    let (m, s, Q, R) := (← validation D, ← own D, ← other D, ← optional candidate)
    scheme fun KDM => do onePassMQV.V (KDM []) D m (← s) (← Q) R,
  onDomain "onePassDh-U" fun D => do
    let (Q, e) := (← other D, ← pair D)
    scheme fun KDM => do onePassDH.U (KDM []) D (← Q) e,
  onDomain "onePassDh-V" fun D => do
    let (m, s, R) := (← validation D, ← own D, ← optional candidate)
    scheme fun KDM => do onePassDH.V (KDM []) D m (← s).d R,
  onDomain "staticUnified-U" fun D => do
    let (s, Q, N) := (← own D, ← other D, ← string)
    scheme fun KDM => do staticUnified.U KDM D (← s).d (← Q) N,
  onDomain "staticUnified-V" fun D => do
    let (s, Q, N) := (← own D, ← other D, ← optional string)
    scheme fun KDM => do staticUnified.V KDM D (← s).d (← Q) N]

end ECC

/-- `w Data`, where `none` says that the counter is too short. -/
def item : Reader (Option Counted) := do
  let (w, Data) := (← nat, ← bytes)
  pure (Sp800108.guard fun h => some ⟨w, Data, h⟩)
/-- A fixed-length string is given in bits. -/
def items : Reader (Option (List Item)) := List.mapM id <$> counted do
  if let some (.bits x) := (← get).head? then let _ ← value; pure (some (.fixed x)) else pure (.counted <$> (← item))

def subcategories : List Subcategory := [.C2e2s, .C2e0s, .C1e2s, .C1e1s, .C0e2s]
def primitives : List Primitive := [.FFC_DH, .ECC_CDH, .FFC_MQV, .ECC_MQV]
/-- In the order of Table 8. -/
def schemes : List Scheme := [.dhHybrid1, .fullUnified, .MQV2, .fullMQV, .dhEphem, .ephemeralUnified, .dhHybridOneFlow,
  .onePassUnified, .MQV1, .onePassMQV, .dhOneFlow, .onePassDH, .dhStatic, .staticUnified]
def party : Reader Party := pick [.U, .V]

def ops : List Op := FFC.ops ++ ECC.ops ++ [
  op "len" do pure [.int (len ((← nat) + 1))],
  op "T" do pure [.bits (T (← nat) (← bits))],
  op "C1" do let (C, n) := (← nat, ← nat); if h : _ then pure [.bytes (integerToByteString C n h)] else pure [.fail],
  op "C2" do let a ← elem (← field); pure [.bytes (fieldElementToByteString a), .int (fieldElementToInteger a)],
  op "C4" do pure [.int (bitStringToInteger (whole (← bits)))],
  op "tables" (pure ((table25.flatMap (fun r => [r.1.id, r.2]) ++ table26.flatMap (fun r => [r.1.value, r.2]) ++
    [FB, FC].flatMap fun S => [S.strength, S.len_p, S.len_q]).map fun n : Nat => .int n)),
  op "safe" do let p ← nat; if h : _ then pure [.int (FFC.safe p h).q] else pure [.fail],
  op "supports" do pure [truth (supports (← nat) (← nat))],
  op "nonce" do pure [truth (RecommendedNonce (← flag) (← nat) (← nat) (← nat))],
  op "ephemeral-keys" do pure [truth (PermittedEphemeralKeys (← counted nat))],
  op "identifiers" do pure [truth (PermittedIdentifiers (← string) (← string))],
  op "targeted" do pure [truth (PermittedStrength (← nat))],
  op "generator" do pure [truth (PermittedGenerator (← nat) (← nat))],
  op "EphemData" do pure [truth (PermittedEphemData (← flag) (← flag) (← string))],
  -- For U and then V, without and with key confirmation.
  op "requires-nonce" do
    let c ← pick subcategories
    pure ([Party.U, .V].flatMap fun P => [truth (c.requiresNonce P false), truth (c.requiresNonce P true)]),
  op "random-nonce" do pure [truth (RecommendedRandomNonce (← string) (← string))],
  op "field" do pure [truth (ECC.PermittedField (← field))],
  op "table8" do let (c, p) := (← pick schemes).classification; pure [.int (subcategories.idxOf c), .int (primitives.idxOf p)],
  op "schemes" do pure ((← pick primitives).schemes.map fun S => .int (schemes.idxOf S)),
  op "static-possession" do
    let (P, r) := (← party, ← flag)
    pure (schemes.map fun S => truth (PermittedStaticPossession S P r)),
  op "ephemeral-possession" do
    let (r, a, b) := (← flag, ← bytes, ← bytes)
    pure (schemes.map fun S => truth (PermittedEphemeralPossession S r a b)),
  op "purpose" do
    let (a, b) := (← flag, ← flag)
    pure ([Purpose.establishment, .request, .other].map fun p => truth (PermittedPurpose a b p)),
  op "FixedInfo-used" do pure [truth (RecommendedFixedInfo (← string))],
  op "retain" do
    let (μ, L) := (← nat, ← nat)
    pure [(retain (← vector? (μ + L) (← bits)) (← flag)).elim .fail (.bits ·)],
  op "message_string" do pure [.bytes (message_string (← flag) (← party))],
  op "identifier" do pure [truth ((← pick subcategories).PermittedIdentifier (← party) (← flag) (← string))],
  -- For each assurance, U and then V.
  op "table23" do
    let (c, a, b) := (← pick subcategories, ← flag, ← flag)
    pure ([Assurance.IKA, .KF, .FS, .K_CI, .KC].flatMap fun A => [Party.U, .V].map fun P => truth (c.obtains a b A P)),
  op "input" do pure [truth (RecommendedInput (← string) (← string) (← string))],
  op "FR" do pure [number (FR (← field))],
  op "row" do
    let (some ⟨μ, M⟩, s) := (← mac, ← nat) | pure [.fail]
    pure [.int μ, .int M.MacOutputBits, number M.limit, truth (M.supports s)],
  op "mac-selectable" do
    let (some ⟨_, M⟩, s) := (← mac, ← nat) | failure
    pure [truth (M.selectable s)],
  -- For U and then V: ephemeral, static, provider, nonce. Then bilateral.
  op "subcategory" do
    let c ← pick [Subcategory.C2e2s, .C2e0s, .C1e2s, .C1e1s, .C0e2s]
    pure ((([Party.U, .V].flatMap fun P => [c.ephemeral P, c.static P, c.unilateral P, c.nonce P]) ++ [c.bilateral]).map truth),
  op "includes" do
    let (some U, some V, some [a, b], some x, some y) := (← items, ← items, ← items, ← items, ← items) | failure
    Sp800108.guard fun h => some [truth (Concatenation.includes ⟨[.fixed [1]], U, V, [], [], h⟩ a b x.head? y.head?)],
  op "MacData" do pure [Fips180.output (← macData)],
  op "confirm" do finish (some (whole (← string))),
  op "FixedInfo" do
    let (a, U, V, x, y) := (← items, ← items, ← items, ← counted item, ← counted item)
    pure [Option.elim (do
      let (a, U, V, x, y) := (← a, ← U, ← V, ← x.mapM id, ← y.mapM id)
      Sp800108.guard fun h => some (Concatenation.FixedInfo ⟨a, U, V, x, y, h⟩)) .fail .bits],
  op "FixedInfo-required" do
    let (some a, some U, some V) := (← items, ← items, ← items) | failure
    pure [Option.elim (Sp800108.guard fun h => some (Concatenation.FixedInfo
      {AlgorithmID := a, PartyUInfo := U, PartyVInfo := V, required := h})) .fail .bits],
  op "ASN1" do
    let v : Reader X690.Value := do X690.Value.decode (← bytes)
    pure [(ASN1.FixedInfo (← v) (← v) (← v) (← optional v) (← optional v)).elim .fail Fips180.output]]

end Run.Sp80056a
