import Run.Accumulated
import Standards.Fips204Second.Fast

/-! A polynomial is given as bytes, four for each coefficient in two's complement with the least significant
first, and a vector or matrix as the concatenation of its polynomials. A hint is given as bits. NULL is given as
`fail`, and a Boolean as 0 or 1. A message is given as bits or as bytes. A pre-hash function is given by the last
arc of its OID, under 2.16.840.1.101.3.4.2. Each name begins with `second.`. -/
namespace Run.Fips204Second
open Standards Standards.Fips204Second
open Standards.Fips203 (𝔹 Z)

def parts? {α β : Type} (k : Nat) (f : List β → Option α) (x : List β) : Option (Vector α k) := do
  let r := x.length / k
  if r * k ≠ x.length then none
  let x := x.toArray
  vector? k (← (List.range k).mapM fun i => f (x.extract (r * i) (r * i + r)).toList)

def z? (m : Nat) (x : Int) : Option (Z m) := if h : 0 ≤ x ∧ x < m then some ⟨x.toNat, by omega⟩ else none
def range? (a b : Nat) (x : Int) : Option (Range a b) := if h : _ then some ⟨x, h⟩ else none
def poly? {α : Type} (f : Int → Option α) : Bytes → Option (Vector α 256) :=
  parts? 256 fun c => if c.length = 4 then f (BitVec.ofNat 32 (natOfBytesLE c)).toInt else none
def rq? := poly? (z? q)
def rIn? (a b : Nat) := poly? (range? a b)

def ints (w : List Int) : Value := .bytes (w.flatMap fun c => bytesLE (n := 4) (.ofInt 32 c))
def polys {α : Type} {k : Nat} (f : α → Int) (v : Vector (Vector α 256) k) : Value :=
  ints (v.toList.flatMap (·.toList.map f))
def rq (w : Rq) : Value := ints (w.toList.map (·.val))
def hint {k : Nat} (h : Vector R₂ k) : Value := .bits (h.toList.flatMap (·.toList))
def bool (b : Bool) : Value := .int b.toNat
def orFail {α : Type} (f : α → List Value) (x : Option α) : List Value := (x.map f).getD [.fail]
def one {a : Nat} (x : 𝔹 a) : List Value := [.bytes x]
def pair {a b : Nat} (x : 𝔹 a × 𝔹 b) : List Value := [.bytes x.1, .bytes x.2]

def random? : Value → Option (RBG 32)
  | .fail => some none
  | .int 0 => some deterministic
  | .bytes x => some <$> vector? 32 x
  | _ => none

def message? (ofBytes : Bytes → Bits) : Value → Option Bits
  | .bits M => some M
  | .bytes M => some (ofBytes M)
  | _ => none

def preHash? (arc : Nat) (M : Value) : Option ((PH : PreHash) × {M : Bits // PH.Takes M}) := do
  let OID : Bytes := [0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, .ofNat 8 arc]
  let sha2 {n max} (f : (M : Bits) → M.length < max → Vector Bool (8 * n)) :
      Option ((PH : PreHash) × {M : Bits // PH.Takes M}) := do
    let M ← message? bitsOfBytesMsb M
    if h : M.length < max then some ⟨.other OID (·.length < max) fun M h => bytesOfBitsMsb (f M h), M, h⟩ else none
  let sha3 {n} (f : Bits → Vector Bool n) : Option ((PH : PreHash) × {M : Bits // PH.Takes M}) := do
    some ⟨.other OID (fun _ => True) fun M _ => BitsToBytes (f M), ← message? BytesToBits.list M, trivial⟩
  match arc with
  | 1 => let M ← message? bitsOfBytesMsb M; if h : M.length < 2 ^ 64 then some ⟨.SHA_256, M, h⟩ else none
  | 3 => let M ← message? bitsOfBytesMsb M; if h : M.length < 2 ^ 128 then some ⟨.SHA_512, M, h⟩ else none
  | 11 => some ⟨.SHAKE128, ← message? BytesToBits.list M, trivial⟩
  | 2 => sha2 (n := 48) @Fips180.SHA384
  | 4 => sha2 (n := 28) @Fips180.SHA224
  | 5 => sha2 (n := 28) @Fips180.SHA512_224
  | 6 => sha2 (n := 32) @Fips180.SHA512_256
  | 7 => sha3 Fips202.SHA3_224
  | 8 => sha3 Fips202.SHA3_256
  | 9 => sha3 Fips202.SHA3_384
  | 10 => sha3 Fips202.SHA3_512
  | 12 => sha3 (Fips202.SHAKE256 · 512)
  | _ => none

/-- Absorbs the strings and squeezes these numbers of bytes. -/
def incremental (init : Fips203.Absorbing) (absorb : Fips203.Absorbing → Bytes → Fips203.Absorbing)
    (squeeze : Fips203.Squeezing → (ℓ : Nat) → Fips203.Squeezing × 𝔹 ℓ) (args : List Value) : Option (List Value) :=
  let ctx := (args.filterMap fun | .bytes x => some x | _ => none).foldl absorb init
  some ((args.filterMap fun | .int b => some b.toNat | _ => none).foldl
    (fun (s : Fips203.Squeezing × List Value) b => ((squeeze s.1 b).1, s.2 ++ one (squeeze s.1 b).2)) (ctx, [])).2

def general : List Op := [
  ("constants", fun | [] => some [.int q, .int ζ, .int d] | _ => none),
  ("bitlen", fun | [.int (.ofNat a)] => some [.int (bitlen a)] | _ => none),
  ("modPM", fun | [.int m, .int (.ofNat (α + 1))] => some [.int (modPM m (α + 1))] | _ => none),
  -- The norms in R^2 and R_q^2, and the typecast.
  ("norm", fun
    | [.bytes w] => do
      let w ← parts? 2 (poly? some) w
      some [.int ‖w‖∞, .int ‖w.map R.cast‖∞, polys (·.val) (w.map R.cast)]
    | _ => none),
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
  ("BytesToBits", fun | [.bytes z] => some [.bits (BytesToBits.list z)] | _ => none),
  ("CoeffFromThreeBytes", fun
    | [.bytes [b₀, b₁, b₂]] => orFail (fun z => [.int z.val]) (CoeffFromThreeBytes b₀ b₁ b₂)
    | _ => none),
  ("SimpleBitPack", fun | [.bytes w, .int (.ofNat b)] => do one (SimpleBitPack b (← rIn? 0 b w)) | _ => none),
  ("BitPack", fun
    | [.bytes w, .int (.ofNat a), .int (.ofNat b)] => do one (BitPack a b (← rIn? a b w))
    | _ => none),
  ("SimpleBitUnpack", fun
    | [.bytes v, .int (.ofNat b)] => do some [ints (SimpleBitUnpack b (← vector? _ v))]
    | _ => none),
  ("BitUnpack", fun
    | [.bytes v, .int (.ofNat a), .int (.ofNat b)] => do some [ints (BitUnpack a b (← vector? _ v))]
    | _ => none),
  ("RejNTTPoly", fun | [.bytes ρ] => do some [rq (← RejNTTPoly (← vector? _ ρ))] | _ => none),
  ("Power2Round", fun
    | [.int r] => do let (r₁, r₀) := Power2Round (← z? q r); some [.int r₁, .int r₀]
    | _ => none),
  ("zetas", fun | [] => some [rq zetas] | _ => none),
  ("NTT", fun | [.bytes w] => do some [rq (NTT (← rq? w))] | _ => none),
  ("NTTinv", fun | [.bytes w] => do some [rq (NTTinv (← rq? w))] | _ => none),
  ("BitRev8", fun | [.int m] => do some [.int (BitRev8 (← z? 256 m))] | _ => none),
  ("AddNTT", fun | [.bytes a, .bytes b] => do some [rq (AddNTT (← rq? a) (← rq? b))] | _ => none),
  ("MultiplyNTT", fun | [.bytes a, .bytes b] => do some [rq (MultiplyNTT (← rq? a) (← rq? b))] | _ => none),
  ("AddVectorNTT", fun
    | [.int (.ofNat ℓ), .bytes v, .bytes w] => do
      some [polys (·.val) (AddVectorNTT (← parts? ℓ rq? v) (← parts? ℓ rq? w))]
    | _ => none),
  ("ScalarVectorNTT", fun
    | [.int (.ofNat ℓ), .bytes c, .bytes v] => do some [polys (·.val) (ScalarVectorNTT (← rq? c) (← parts? ℓ rq? v))]
    | _ => none),
  ("MatrixVectorNTT", fun
    | [.int (.ofNat k), .int (.ofNat ℓ), .bytes M, .bytes v] => do
      some [polys (·.val) (MatrixVectorNTT (← parts? k (parts? ℓ rq?) M) (← parts? ℓ rq? v))]
    | _ => none),
  ("MontgomeryReduce", fun | [.int a] => do some [.int (MontgomeryReduce (← range? _ _ a))] | _ => none)]

/-- Twelve values for an element of ℤ_q, the last eight for the two values of γ₂. -/
def rounding (r : Z q) : List Int :=
  [modPM r.val q, (‖r‖∞ :), (Power2Round r).1, (((Power2Round r).2 : Int) mod q).val] ++
    [ML_DSA_44, ML_DSA_65].flatMap fun (_ : ParameterSet) =>
      [HighBits r, UseHint true r, LowBits r, (‖(LowBits r : Int)‖∞ :)]

def exhaustive : List Op := [
  ("rounding", fun | [.int r] => do some ((rounding (← z? q r)).map .int) | _ => none),
  ("rounding-all", fun | [] => Accumulated.digest q 4096 fun r => do Accumulated.decimals (rounding (← z? q r)) | _ => none)]

variable [ParameterSet]

def hint? (h : Bits) : Option Hint := do
  let h ← parts? k (vector? 256) h
  if hω : _ then some ⟨h, hω⟩ else none

/-- A private key is given whole or as the seed. Other lengths are refused. -/
def withKey (sk : Bytes) (f : PrivateKey → Option (List Value)) : Option (List Value) := do
  if let some ξ := vector? 32 sk then f (← ML_DSA.KeyGen_internal ξ).2
  else if let some sk := vector? _ sk then f sk else some [.fail]

/-- The public key and the deterministic signature of the empty message, which must verify, for each of `n` seeds. -/
def accumulated : Op :=
  ("accumulated", fun
    | [.int (.ofNat n)] => Accumulated.seeded n fun ξ => do
      let (pk, sk) ← ML_DSA.KeyGen_internal ξ
      let some σ ← ML_DSA.Sign sk [] [] deterministic | none
      guard (← ML_DSA.Verify pk [] σ [])
      return pk.toList ++ σ.toList
    | _ => none)

def parametrised : List Op := accumulated :: [
  ("Table1", fun | [] => some ([τ, lam, γ₁, γ₂, k, ℓ, η, β, ω].map fun x : Nat => .int x) | _ => none),
  ("CoeffFromHalfByte", fun | [.int b] => do orFail (fun z => [.int z]) (CoeffFromHalfByte (← z? 16 b)) | _ => none),
  ("HintBitPack", fun | [.bits h] => do one (HintBitPack (← hint? h)) | _ => none),
  ("HintBitUnpack", fun | [.bytes y] => do orFail ([hint ·]) (HintBitUnpack (← vector? _ y)) | _ => none),
  ("pkEncode", fun | [.bytes ρ, .bytes t₁] => do one (pkEncode (← vector? _ ρ) (← parts? k (rIn? _ _) t₁)) | _ => none),
  ("pkDecode", fun
    | [.bytes pk] => do let (ρ, t₁) := pkDecode (← vector? _ pk); some [.bytes ρ, polys id t₁]
    | _ => none),
  ("skEncode", fun
    | [.bytes ρ, .bytes K, .bytes tr, .bytes s₁, .bytes s₂, .bytes t₀] => do
      one (skEncode (← vector? _ ρ) (← vector? _ K) (← vector? _ tr) (← parts? ℓ (rIn? _ _) s₁)
        (← parts? k (rIn? _ _) s₂) (← parts? k (rIn? _ _) t₀))
    | _ => none),
  ("skDecode", fun
    | [.bytes sk] => do
      let (ρ, K, tr, s₁, s₂, t₀) := skDecode (← vector? _ sk)
      some [.bytes ρ, .bytes K, .bytes tr, polys id s₁, polys id s₂, polys id t₀]
    | _ => none),
  ("sigEncode", fun
    | [.bytes c, .bytes z, .bits h] => do one (sigEncode (← vector? _ c) (← parts? ℓ (rIn? _ _) z) (← hint? h))
    | _ => none),
  ("sigDecode", fun
    | [.bytes σ] => do
      let (c, z, h) := sigDecode (← vector? _ σ)
      some ([.bytes c, polys id z] ++ orFail ([hint ·]) h)
    | _ => none),
  ("w1Encode", fun | [.bytes w] => do one (w1Encode (← parts? k (rIn? _ _) w)) | _ => none),
  ("SampleInBall", fun | [.bytes ρ] => do some [ints (← SampleInBall (← vector? _ ρ))] | _ => none),
  ("RejBoundedPoly", fun
    | [.bytes ρ] => do some [ints ((← RejBoundedPoly (← vector? _ ρ)).toList.map (·.val))]
    | _ => none),
  ("ExpandA", fun | [.bytes ρ] => do some ((← ExpandA (← vector? _ ρ)).toList.map (polys (·.val))) | _ => none),
  ("ExpandS", fun
    | [.bytes ρ] => do let (s₁, s₂) ← ExpandS (← vector? _ ρ); some [polys (·.val) s₁, polys (·.val) s₂]
    | _ => none),
  ("ExpandMask", fun | [.bytes ρ, .int (.ofNat μ)] => do some [polys id (ExpandMask (← vector? _ ρ) μ)] | _ => none),
  -- Decompose, HighBits, LowBits, and UseHint with both hints.
  ("Decompose", fun
    | [.int r] => do
      let r ← z? q r
      some [.int (Decompose r).1, .int (Decompose r).2, .int (HighBits r), .int (LowBits r),
        .int (UseHint false r), .int (UseHint true r)]
    | _ => none),
  ("MakeHint", fun | [.int z, .int r] => do some [bool (MakeHint (← z? q z) (← z? q r))] | _ => none),
  ("KeyGen_internal", fun | [.bytes ξ] => do pair (← ML_DSA.KeyGen_internal (← vector? _ ξ)) | _ => none),
  ("KeyGen", fun | [ξ] => do orFail pair (← ML_DSA.KeyGen (← random? ξ)) | _ => none),
  ("Sign_internal", fun
    | [.bytes sk, M, .bytes rnd] => withKey sk fun sk => do
      one (← ML_DSA.Sign_internal sk (← message? BytesToBits.list M) (← vector? _ rnd))
    | _ => none),
  ("Sign_mu", fun
    | [.bytes sk, .bytes μ, .bytes rnd] => withKey sk fun sk => do
      one (← ML_DSA.Sign_internal sk [] (← vector? _ rnd) (some (← vector? _ μ)))
    | _ => none),
  ("Sign", fun
    | [.bytes sk, M, .bytes ctx, rnd] => withKey sk fun sk => do
      orFail one (← ML_DSA.Sign sk (← message? BytesToBits.list M) ctx (← random? rnd))
    | _ => none),
  ("HashSign", fun
    | [.bytes sk, M, .bytes ctx, .int (.ofNat arc), rnd] => withKey sk fun sk => do
      let ⟨PH, M, h⟩ ← preHash? arc M
      orFail one (← HashML_DSA.Sign sk M ctx PH (← random? rnd) h)
    | _ => none),
  ("Verify_internal", fun
    | [.bytes pk, M, .bytes σ] => do
      let M ← message? BytesToBits.list M
      some [bool (← lengthChecked (ML_DSA.Verify_internal · M ·) pk σ)]
    | _ => none),
  ("Verify_mu", fun
    | [.bytes pk, .bytes μ, .bytes σ] => do
      let μ ← vector? _ μ
      some [bool (← lengthChecked (ML_DSA.Verify_internal · [] · (some μ)) pk σ)]
    | _ => none),
  ("Verify", fun
    | [.bytes pk, M, .bytes σ, .bytes ctx] => do
      let M ← message? BytesToBits.list M
      some [bool (← lengthChecked (ML_DSA.Verify · M · ctx) pk σ)]
    | _ => none),
  ("HashVerify", fun
    | [.bytes pk, M, .bytes σ, .bytes ctx, .int (.ofNat arc)] => do
      let ⟨PH, M, h⟩ ← preHash? arc M
      some [bool (← lengthChecked (HashML_DSA.Verify · M · ctx PH h) pk σ)]
    | _ => none)]

def under (s : String) (ops : List Op) : List Op := ops.map fun (name, f) => (s ++ name, f)

def ops : List Op :=
  let sets := [(44, @parametrised ML_DSA_44), (65, @parametrised ML_DSA_65), (87, @parametrised ML_DSA_87)]
  (general ++ exhaustive ++ sets.flatMap fun (name, ops) => under s!"ML-DSA-{name}." ops) |> under "second."

end Run.Fips204Second
