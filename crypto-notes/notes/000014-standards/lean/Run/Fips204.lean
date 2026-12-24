import Run.Accumulated
import Standards.Fips204.Fast
import Standards.Fips204.Requirements

/-! A polynomial is given as bytes, four for each coefficient in two's complement with the least significant first,
and a vector or matrix as the concatenation of its polynomials. A hint is given as bits, a message as bytes or bits,
and a Boolean as 0 or 1. A failure of the random bit generator is given as `fail`, and `rnd = 0` asks for the
deterministic variant. -/
namespace Run.Fips204
open Standards Standards.Fips204

/-- `k` parts of equal length. -/
def parts? {α β : Type} (k : Nat) (f : List α → Option β) (x : List α) : Option (Vector β k) := do
  let r := x.length / k
  if r * k ≠ x.length then none
  vector? k (← (List.range k).mapM fun i => f ((x.drop (r * i)).take r))

def z? (m : Nat) (x : Int) : Option (Z m) := if h : 0 ≤ x ∧ x.toNat < m then some ⟨x.toNat, h.2⟩ else none
def R? (x : Bytes) : Option R := parts? 256 (fun c => some (BitVec.ofNat 32 (natOfBytesLE c)).toInt) x
def Rq? (x : Bytes) : Option Rq := do (← R? x).mapM (z? q)
def hint? (k : Nat) (x : Bits) : Option (Vector R₂ k) := parts? k (vector? 256) x

def bytes (w : R) : Bytes := w.toList.flatMap fun c => (bytesLE (n := 4) (.ofInt _ c)).toList
def poly (w : R) : List Value := [.bytes (bytes w)]
def polys {k : Nat} (w : Vector R k) : List Value := [.bytes (w.toList.flatMap bytes)]
def lift (w : Rq) : R := w.map (·.val)
def hint {k : Nat} (h : Vector R₂ k) : List Value := [.bits (h.toList.flatMap (·.toList))]
def one {a : Nat} (x : 𝔹 a) : List Value := [.bytes x]
def pair {a b : Nat} (x : 𝔹 a × 𝔹 b) : List Value := [.bytes x.1, .bytes x.2]
def ints (x : Int × Int) : List Value := [.int x.1, .int x.2]
def bool (b : Bool) : List Value := [.int b.toNat]
def orFail {α : Type} (f : α → List Value) (x : Option α) : List Value := (x.map f).getD [.fail]

def random? : Value → Option (RBG 32)
  | .fail => some none
  | .int 0 => some deterministic
  | .bytes x => some <$> vector? 32 x
  | _ => none

def message? (bits : Bytes → Bits) : Value → Option Bits
  | .bytes x => some (bits x)
  | .bits x => some x
  | _ => none

/-- The hash function whose OID is 2.16.840.1.101.3.4.2.`n`, which accepts messages of fewer than `2^64` bits. -/
def preHash? (n : Nat) : Option {PH : PreHash // ∀ M, M.length < 2 ^ 64 → PH.Accepts M} :=
  let OID : Bytes := [0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, .ofNat 8 n]
  let sha2 {L} (f : (M : Bits) → M.length < 2 ^ 64 → Vector Bool (8 * L)) :=
    some ⟨.other OID bitsOfBytesMsb (·.length < 2 ^ 64) fun M h => (bytesOfBitsMsb (f M h)).toList, fun _ h => h⟩
  let sha3 {L} (f : Bits → Vector Bool (8 * L)) :=
    some ⟨.other OID bitsOfBytesLsb (fun _ => True) fun M _ => (bytesOfBitsLsb (f M)).toList, fun _ _ => trivial⟩
  match n with
  | 1 => some ⟨.SHA_256, fun _ h => h⟩
  | 2 => sha2 (L := 48) fun M _ => Fips180.SHA384 M
  | 3 => some ⟨.SHA_512, fun _ h => Nat.lt_trans h (by decide)⟩
  | 4 => sha2 (L := 28) fun M _ => Fips180.SHA224 M
  | 5 => sha2 (L := 28) fun M _ => Fips180.SHA512_224 M
  | 6 => sha2 (L := 32) fun M _ => Fips180.SHA512_256 M
  | 7 => sha3 (L := 28) Fips202.SHA3_224
  | 8 => sha3 (L := 32) Fips202.SHA3_256
  | 9 => sha3 (L := 48) Fips202.SHA3_384
  | 10 => sha3 (L := 64) Fips202.SHA3_512
  | 11 => some ⟨.SHAKE128, fun _ _ => trivial⟩
  | 12 => sha3 (L := 64) (Fips202.SHAKE256 · 512)
  | _ => none

/-- Absorbs the byte strings among the arguments and squeezes the lengths among them. -/
def incremental {X : XOF} (init : Absorbing X) (absorb : Absorbing X → Bytes → Absorbing X)
    (squeeze : Squeezing X → (ℓ : Nat) → Squeezing X × 𝔹 ℓ) (args : List Value) : Option (List Value) :=
  let ctx := (args.filterMap fun | .bytes x => some x | _ => none).foldl absorb init
  some ((args.filterMap fun | .int b => some b.toNat | _ => none).foldl (init := ((ctx : Squeezing X), []))
    fun (ctx, out) b => ((squeeze ctx b).1, out ++ one (squeeze ctx b).2)).2

deriving instance DecidableEq for Version
deriving instance DecidableEq for ParameterSet
instance [ParameterSet] (x) : Decidable (PermittedCommitments x) := by unfold PermittedCommitments; infer_instance
instance (x y) : Decidable (PermittedGenerator x y) := by unfold PermittedGenerator; infer_instance
instance (x) : Decidable (PermittedParameterSet x) := by unfold PermittedParameterSet; infer_instance
instance (x) : Decidable (PermittedOID x) := by unfold PermittedOID; infer_instance
instance (x y) : Decidable (MontgomeryForm x y) := by unfold MontgomeryForm; infer_instance
instance (x y) : Decidable (RecommendedLimits x y) := by unfold RecommendedLimits; infer_instance
instance (x) : Decidable (RecommendedVersions x) := by unfold RecommendedVersions; infer_instance
instance [ParameterSet] (x) : Decidable (PermittedDigest x) := by unfold PermittedDigest; infer_instance
instance (A x) : Decidable (PermittedIterations A x) := by unfold PermittedIterations; infer_instance
instance (A x) : Decidable (PermittedBytes A x) := by unfold PermittedBytes; infer_instance

def requirements : List Op := [
  -- The default, the hedged and the deterministic variant.
  ("rnd", fun
    | [x] => do
      let x ← random? x
      some ([Variant.default, .hedged, .deterministic].flatMap fun v => orFail one (v.rnd x))
    | _ => none),
  ("category", fun
    | [.int (.ofNat x)] =>
      if h : _ then some [.int (ML_DSA_44.category x h), .int ML_DSA_65.category, .int ML_DSA_87.category]
      else some [.fail]
    | _ => none),
  ("PermittedParameterSet", fun
    | [.int (.ofNat τ), .int (.ofNat lam), .int (.ofNat γ₁), .int (.ofNat γ₂), .int (.ofNat k), .int (.ofNat ℓ),
        .int (.ofNat η), .int (.ofNat ω)] =>
      if h : _ then some [.bits [PermittedParameterSet (.mk τ lam γ₁ γ₂ k ℓ η ω h)]] else none
    | _ => none),
  ("defaultContext", fun | [] => some [.bytes defaultContext] | _ => none),
  ("PermittedOID", fun | [.bytes x] => some [.bits [PermittedOID x]] | _ => none),
  ("modRanges", fun | [] => some (modRanges.flatMap ints) | _ => none),
  ("MontgomeryForm", fun | [.int a, .int r] => some [.bits [MontgomeryForm a r]] | _ => none),
  ("MontgomeryMultiply", fun
    | [.int a, .int b] => if h : _ then some [.int (MontgomeryMultiply a b h)] else some [.fail]
    | _ => none),
  ("normalize", fun | [.int r] => some [.int (normalize r)] | _ => none),
  -- No limit is given as `fail`.
  ("RecommendedLimits", fun
    | [x, y] =>
      let limit : Value → Option Nat := fun | .int n => some n.toNat | _ => none
      some [.bits [RecommendedLimits (limit x) (limit y)]]
    | _ => none),
  ("recommendedStrength", fun | [] => some [.int ML_DSA_44.recommendedStrength] | _ => none),
  -- A bit is set for each pre-hash signature.
  ("RecommendedVersions", fun
    | [.bits x] => some [.bits [RecommendedVersions (x.map (cond · .preHash .pure))]]
    | _ => none),
  -- For each row of Table 3, whether the limit is permitted on the iterations, and then on the bytes.
  ("PermittedLimit", fun
    | [.int (.ofNat x)] =>
      let rows : List Loop := [.Sign_internal, .RejBoundedPoly, .RejNTTPoly, .SampleInBall]
      some [.bits (rows.map (PermittedIterations · x)), .bits (rows.map (PermittedBytes · x))]
    | _ => none)]

def general : List Op := requirements ++ [
  ("constants", fun | [] => some [.int q, .int ζ, .int d] | _ => none),
  ("bitlen", fun | [.int (.ofNat a)] => some [.int (bitlen a)] | _ => none),
  ("modPM", fun | [.int m, .int (.ofNat (α + 1))] => some [.int (m mod± (α + 1))] | _ => none),
  -- The norms in ℤ and ℤ_q, and in R^k and R_q^k
  ("norm", fun
    | [.int w] => some [.int (‖w‖∞ :), .int (‖w mod q‖∞ :)]
    | [.int (.ofNat k), .bytes w] => do
      let w ← parts? k R? w
      some [.int (‖w‖∞ :), .int (‖cast w‖∞ :)]
    | _ => none),
  ("Within", fun | [.int a, .int b, .bytes w] => do bool (Within a b (← R? w)) | _ => none),
  ("H", fun
    | [.bytes s, .int (.ofNat ℓ)] => one (H s ℓ)
    | [.bits s, .int (.ofNat ℓ)] => one (H.bits s ℓ)
    | _ => none),
  ("G", fun | [.bytes s, .int (.ofNat ℓ)] => one (G s ℓ) | _ => none),
  ("H.incremental", incremental H.Init H.Absorb H.Squeeze),
  ("G.incremental", incremental G.Init G.Absorb G.Squeeze),
  ("IntegerToBits", fun | [.int (.ofNat x), .int (.ofNat α)] => some [.bits (IntegerToBits x α)] | _ => none),
  ("BitsToInteger", fun | [.bits y] => do some [.int (BitsToInteger (← vector? y.length y))] | _ => none),
  ("IntegerToBytes", fun | [.int (.ofNat x), .int (.ofNat α)] => one (IntegerToBytes x α) | _ => none),
  ("BitsToBytes", fun | [.bits y] => do one (BitsToBytes (← vector? y.length y)) | _ => none),
  ("BytesToBits", fun | [.bytes z] => some [.bits (BytesToBits z)] | _ => none),
  ("CoeffFromThreeBytes", fun
    | [.bytes [a, b, c]] => orFail (fun z => [.int z.val]) (CoeffFromThreeBytes a b c)
    | _ => none),
  ("SimpleBitPack", fun
    | [.bytes w, .int (.ofNat b)] => do
      let w ← R? w
      if h : _ then one (SimpleBitPack w b h) else none
    | _ => none),
  ("BitPack", fun
    | [.bytes w, .int (.ofNat a), .int (.ofNat b)] => do
      let w ← R? w
      if h : _ then one (BitPack w a b h) else none
    | _ => none),
  ("SimpleBitUnpack", fun | [.bytes v, .int (.ofNat b)] => do poly (SimpleBitUnpack b (← vector? _ v)) | _ => none),
  ("BitUnpack", fun
    | [.bytes v, .int (.ofNat a), .int (.ofNat b)] => do poly (BitUnpack a b (← vector? _ v))
    | _ => none),
  ("RejNTTPoly", fun | [.bytes ρ] => do poly (lift (← RejNTTPoly (← vector? _ ρ))) | _ => none),
  ("Power2Round", fun | [.int r] => do ints (Power2Round (← z? q r)) | _ => none),
  ("BitRev8", fun | [.int m] => do some [.int (BitRev8 (← z? 256 m))] | _ => none),
  ("zetas", fun | [] => some (zetas.toList.tail.map fun z => .int z.val) | _ => none),
  ("NTT", fun | [.bytes w] => do poly (lift (NTT (← Rq? w))) | _ => none),
  ("NTTinv", fun | [.bytes w] => do poly (lift (NTTinv (← Rq? w))) | _ => none),
  ("AddNTT", fun | [.bytes a, .bytes b] => do poly (lift (AddNTT (← Rq? a) (← Rq? b))) | _ => none),
  ("MultiplyNTT", fun | [.bytes a, .bytes b] => do poly (lift (MultiplyNTT (← Rq? a) (← Rq? b))) | _ => none),
  ("AddVectorNTT", fun
    | [.int (.ofNat ℓ), .bytes v, .bytes w] => do
      polys ((AddVectorNTT (← parts? ℓ Rq? v) (← parts? ℓ Rq? w)).map lift)
    | _ => none),
  ("ScalarVectorNTT", fun
    | [.int (.ofNat ℓ), .bytes c, .bytes v] => do polys ((ScalarVectorNTT (← Rq? c) (← parts? ℓ Rq? v)).map lift)
    | _ => none),
  ("MatrixVectorNTT", fun
    | [.int (.ofNat k), .int (.ofNat ℓ), .bytes M, .bytes v] => do
      polys ((MatrixVectorNTT (← parts? k (parts? ℓ Rq?) M) (← parts? ℓ Rq? v)).map lift)
    | _ => none),
  ("MontgomeryReduce", fun | [.int a] => if h : _ then some [.int (MontgomeryReduce a h)] else some [.fail] | _ => none),
  ("MontgomeryReduce.signed", fun
    | [.int a] => if h : _ then some [.int (MontgomeryReduce.signed a h)] else some [.fail]
    | _ => none)]

/-- A key of the wrong length is refused. With 64 bytes or fewer, it is taken for a seed. -/
def withKey [ParameterSet] (sk : Bytes) (f : PrivateKey → IfEnds (List Value)) : Option (List Value) := do
  if sk.length > 64 then ((vector? _ sk).map f).getD (some [.fail]) else
  let some ξ := vector? 32 sk | some [.fail]
  f (← ML_DSA.KeyGen_internal ξ).2

/-- One pass of the loop of Algorithm 7, or all of it, on given ŝ₁, ŝ₂, t̂₀ and Â. -/
def passes [ParameterSet] (f : Vector Tq ℓ → Vector Tq k → Vector Tq k → Vector (Vector Tq ℓ) k → 𝔹 64 → 𝔹 64 → Nat →
    IfEnds (Option Accepted)) : List Value → Option (List Value)
  | [.bytes s₁, .bytes s₂, .bytes t₀, .bytes A, .bytes μ, .bytes ρ, .int (.ofNat κ)] => do
    orFail (fun a => one a.ctilde ++ polys (a.z.map lift) ++ hint a.h) (← f (← parts? ℓ Rq? s₁) (← parts? k Rq? s₂)
      (← parts? k Rq? t₀) (← parts? k (parts? ℓ Rq?) A) (← vector? _ μ) (← vector? _ ρ) κ)
  | _ => none

/-- The public key and the deterministic signature of the empty message, which must verify, for each of `n` seeds. -/
def accumulated [ParameterSet] : Op :=
  ("accumulated", fun
    | [.int (.ofNat n)] => Accumulated.seeded n fun ξ => do
      let (pk, sk) ← ML_DSA.KeyGen_internal ξ
      let some σ ← ML_DSA.Sign sk [] [] deterministic | none
      guard (← ML_DSA.Verify pk [] σ [])
      return pk.toList ++ σ.toList
    | _ => none)

def parametrisedRequirements [ParameterSet] (strength : Nat) : List Op := [
  ("PermittedDigest", fun | [.bytes x] => some [.bits [PermittedDigest x]] | _ => none),
  ("PermittedGenerator", fun | [.int (.ofNat x)] => some [.bits [PermittedGenerator x strength]] | _ => none),
  -- A number stands for the `y` with that value in all coefficients, and the messages follow in the same order.
  ("PermittedCommitments", fun args =>
    let y : List (Vector R ℓ) := args.filterMap fun | .int y => some (.replicate _ (.replicate _ y)) | _ => none
    let M : List Bits := args.filterMap fun | .bits M => some M | _ => none
    some [.bits [PermittedCommitments (y.zip M)]])]

def parametrised [ParameterSet] (strength : Nat) : List Op := accumulated :: parametrisedRequirements strength ++ [
  ("strength", fun | [] => some [.int strength] | _ => none),
  ("Table1", fun | [] => some ([τ, lam, γ₁, γ₂, k, ℓ, η, β, ω].map fun x : Nat => .int x) | _ => none),
  ("CoeffFromHalfByte", fun | [.int b] => do orFail (fun z => [.int z.val]) (CoeffFromHalfByte (← z? 16 b)) | _ => none),
  ("HintBitPack", fun
    | [.bits h] => do
      let h ← hint? k h
      if hh : _ then one (HintBitPack h hh) else some [.fail]
    | _ => none),
  ("HintBitUnpack", fun | [.bytes y] => do orFail hint (HintBitUnpack (← vector? _ y)) | _ => none),
  ("pkEncode", fun
    | [.bytes ρ, .bytes t₁] => do
      let t₁ ← parts? k R? t₁
      if h : _ then one (pkEncode (← vector? _ ρ) t₁ h) else some [.fail]
    | _ => none),
  ("pkDecode", fun
    | [.bytes pk] => do
      let (ρ, t₁) := pkDecode (← vector? _ pk)
      one ρ ++ polys t₁
    | _ => none),
  ("skEncode", fun
    | [.bytes ρ, .bytes K, .bytes tr, .bytes s₁, .bytes s₂, .bytes t₀] => do
      let (s₁, s₂, t₀) := (← parts? ℓ R? s₁, ← parts? k R? s₂, ← parts? k R? t₀)
      if h : _ then one (skEncode (← vector? _ ρ) (← vector? _ K) (← vector? _ tr) s₁ s₂ t₀ h) else some [.fail]
    | _ => none),
  ("skDecode", fun
    | [.bytes sk] => do
      let (ρ, K, tr, s₁, s₂, t₀) := skDecode (← vector? _ sk)
      one ρ ++ one K ++ one tr ++ polys s₁ ++ polys s₂ ++ polys t₀
    | _ => none),
  ("sigEncode", fun
    | [.bytes c, .bytes z, .bits h] => do
      let (z, h) := (← parts? ℓ R? z, ← hint? k h)
      if hz : _ then one (sigEncode (← vector? _ c) z h hz) else some [.fail]
    | _ => none),
  ("sigDecode", fun
    | [.bytes σ] => do
      let (c, z, h) := sigDecode (← vector? _ σ)
      one c ++ polys z ++ orFail hint h
    | _ => none),
  ("w1Encode", fun
    | [.bytes w] => do
      let w ← parts? k R? w
      if h : _ then one (w1Encode w h) else some [.fail]
    | _ => none),
  ("SampleInBall", fun | [.bytes ρ] => do poly (← SampleInBall (← vector? _ ρ)) | _ => none),
  ("RejBoundedPoly", fun | [.bytes ρ] => do polys (Bounded.val #v[← RejBoundedPoly (← vector? _ ρ)]) | _ => none),
  ("ExpandA", fun | [.bytes ρ] => do polys ((← ExpandA (← vector? _ ρ)).flatten.map lift) | _ => none),
  ("ExpandS", fun
    | [.bytes ρ] => do
      let (s₁, s₂) ← ExpandS (← vector? _ ρ)
      polys (Bounded.val s₁) ++ polys (Bounded.val s₂)
    | _ => none),
  ("ExpandMask", fun | [.bytes ρ, .int (.ofNat μ)] => do polys (ExpandMask (← vector? _ ρ) μ) | _ => none),
  -- Decompose, HighBits and LowBits
  ("Decompose", fun
    | [.int r] => do let r ← z? q r; ints (Decompose r) ++ ints (HighBits r, LowBits r)
    | _ => none),
  ("MakeHint", fun | [.int z, .int r] => do bool (MakeHint (← z? q z) (← z? q r)) | _ => none),
  ("UseHint", fun | [.int h, .int r] => do some [.int (UseHint (h = 1) (← z? q r))] | _ => none),
  -- The six functions of 7.4 on vectors
  ("vec", fun
    | [.bytes z, .bytes r, .bits h] => do
      let (z, r, h) := (← parts? k Rq? z, ← parts? k Rq? r, ← hint? k h)
      polys (Power2Round.vec r).1 ++ polys (Power2Round.vec r).2 ++ polys (Decompose.vec r).1 ++
        polys (Decompose.vec r).2 ++ polys (HighBits.vec r) ++ polys (LowBits.vec r) ++ hint (MakeHint.vec z r) ++
        polys (UseHint.vec h r)
    | _ => none),
  ("KeyGen_internal", fun | [.bytes ξ] => do pair (← ML_DSA.KeyGen_internal (← vector? _ ξ)) | _ => none),
  ("KeyGen", fun | [ξ] => do orFail pair (← ML_DSA.KeyGen (← random? ξ)) | _ => none),
  ("publicKey", fun | [.bytes ξ] => do one (← ML_DSA.KeyGen_internal (← vector? _ ξ)).1 | _ => none),
  ("attempt", passes ML_DSA.Sign_internal.attempt),
  ("while", passes fun s₁ s₂ t₀ A μ ρ κ => some <$> ML_DSA.Sign_internal.while s₁ s₂ t₀ A μ ρ κ none),
  ("Sign_mu", fun
    | [.bytes sk, .bytes μ, .bytes rnd] => do
      let (μ, rnd) := (← vector? _ μ, ← vector? _ rnd)
      withKey sk fun sk => do one (← ML_DSA.Sign_μ sk μ rnd)
    | _ => none),
  ("Sign_internal", fun
    | [.bytes sk, M, .bytes rnd] => do
      let (M, rnd) := (← message? bitsOfBytesLsb M, ← vector? _ rnd)
      withKey sk fun sk => do one (← ML_DSA.Sign_internal sk M rnd)
    | _ => none),
  ("Sign", fun
    | [.bytes sk, M, .bytes ctx, rnd] => do
      let (M, rnd) := (← message? bitsOfBytesLsb M, ← random? rnd)
      withKey sk fun sk => do orFail one (← ML_DSA.Sign sk M ctx rnd)
    | [.bytes sk, M, .bytes ctx, .int (.ofNat n), rnd] => do
      let ⟨PH, accepts⟩ ← preHash? n
      let (M, rnd) := (← message? PH.bits M, ← random? rnd)
      if h : _ then withKey sk fun sk => do orFail one (← HashML_DSA.Sign sk M ctx PH rnd (accepts M h)) else none
    | _ => none),
  ("Verify_mu", fun
    | [.bytes pk, .bytes μ, .bytes σ] => do
      let μ ← vector? _ μ
      bool (← LengthChecked (ML_DSA.Verify_μ · μ ·) pk σ)
    | _ => none),
  ("Verify_internal", fun
    | [.bytes pk, M, .bytes σ] => do
      let M ← message? bitsOfBytesLsb M
      bool (← LengthChecked (ML_DSA.Verify_internal · M ·) pk σ)
    | _ => none),
  ("Verify", fun
    | [.bytes pk, M, .bytes σ, .bytes ctx] => do
      let M ← message? bitsOfBytesLsb M
      bool (← LengthChecked (ML_DSA.Verify · M · ctx) pk σ)
    | [.bytes pk, M, .bytes σ, .bytes ctx, .int (.ofNat n)] => do
      let ⟨PH, accepts⟩ ← preHash? n
      let M ← message? PH.bits M
      if h : _ then bool (← LengthChecked (HashML_DSA.Verify · M · ctx PH (accepts M h)) pk σ) else none
    | _ => none)]

/-- The ends of the ranges are allowed. -/
example : ParameterSet := {ML_DSA_44 with τ := 64, lam := 0, ω := 1, range := by decide}
example : ParameterSet := {ML_DSA_44 with ω := 255, range := by decide}

/-- Twelve values for an element of ℤ_q, the last eight for the two values of γ₂. -/
def rounding (r : Z q) : List Int :=
  [r.val mod± q, (‖r‖∞ :), (Power2Round r).1, ((Power2Round r).2 mod q).val] ++
    [ML_DSA_44, ML_DSA_65].flatMap fun (_ : ParameterSet) =>
      [HighBits r, UseHint true r, LowBits r, (‖LowBits r‖∞ :)]

def exhaustive : List Op := [
  ("rounding", fun | [.int r] => do some ((rounding (← z? q r)).map .int) | _ => none),
  ("rounding-all", fun | [] => Accumulated.digest q 4096 fun r => do Accumulated.decimals (rounding (← z? q r)) | _ => none)]

def ops : List Op :=
  let sets := [(44, @parametrised ML_DSA_44 ML_DSA_44.strength), (65, @parametrised ML_DSA_65 ML_DSA_65.strength),
    (87, @parametrised ML_DSA_87 ML_DSA_87.strength)]
  general ++ exhaustive ++ sets.flatMap fun (name, ops) => ops.map fun (op, f) => (s!"ML-DSA-{name}.{op}", f)

end Run.Fips204
