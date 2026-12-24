import Run.Value
import Standards.Fips203.Fast
import Standards.Fips203.Requirements

/-! An array of integers modulo `m` is given as bytes, two for each entry with the less significant first, and
a vector or matrix as the concatenation of its arrays. NULL is given as `fail`. -/
namespace Run.Fips203
open Standards Standards.Fips203

def array? (m : Nat) (x : Bytes) : Option (Vector (Z m) 256) := do
  let a ← vector? 512 x
  vector? 256 (← (List.finRange 256).mapM fun i =>
    let v := a[2 * i.val].toNat + 256 * a[2 * i.val + 1].toNat
    if h : v < m then some ⟨v, h⟩ else none)

/-- `k` parts of equal length. -/
def parts? {α : Type} (k : Nat) (f : Bytes → Option α) (x : Bytes) : Option (Vector α k) := do
  let r := x.length / k
  if r * k ≠ x.length then none
  vector? k (← (List.range k).mapM fun i => f ((x.drop (r * i)).take r))

def arrayBytes {m : Nat} (F : Vector (Z m) 256) : Bytes :=
  F.toList.flatMap fun a => [.ofNat 8 a.val, .ofNat 8 (a.val / 256)]

def array {m : Nat} (F : Vector (Z m) 256) : List Value := [.bytes (arrayBytes F)]
def arrays {m k : Nat} (F : Vector (Vector (Z m) 256) k) : List Value := [.bytes (F.toList.flatMap arrayBytes)]
def one {a : Nat} (x : 𝔹 a) : List Value := [.bytes x]
def pair {a b : Nat} (x : 𝔹 a × 𝔹 b) : List Value := [.bytes x.1, .bytes x.2]
def orFail {α : Type} (f : α → List Value) (x : Option α) : List Value := (x.map f).getD [.fail]
def z? (m : Nat) (x : Nat) : Option (Z m) := if h : x < m then some ⟨x, h⟩ else none

def random? : Value → Option (RBG 32)
  | .fail => some none
  | .bytes x => some <$> vector? 32 x
  | _ => none

def withModulus {α : Type} (d : Nat) (f : (m : Nat) → [Modulus d m] → Option α) : Option α :=
  if h : 1 ≤ d ∧ d < 12 then have : Modulus d (2 ^ d) := ⟨.inl ⟨h.1, h.2, rfl⟩⟩; f (2 ^ d)
  else if h : d = 12 then have : Modulus d q := ⟨.inr ⟨h, rfl⟩⟩; f q
  else none

deriving instance DecidableEq for ParameterSet
instance (x y) : Decidable (PermittedGenerator x y) := by unfold PermittedGenerator; infer_instance
instance (x) : Decidable (PermittedParameterSet x) := by unfold PermittedParameterSet; infer_instance
instance (x) : Decidable (RecommendedLimit x) := by unfold RecommendedLimit; infer_instance
instance (x) : Decidable (PermittedLimit x) := by unfold PermittedLimit; infer_instance

def general : List Op := [
  ("recommendedDefault", fun
    | [] => let P := recommendedDefault; some ([P.k, P.η₁, P.η₂, P.du, P.dv].map fun x : Nat => .int x)
    | _ => none),
  ("PermittedParameterSet", fun
    | [.int (.ofNat k), .int (.ofNat η₁), .int (.ofNat η₂), .int (.ofNat du), .int (.ofNat dv)] =>
      if h : _ then some [.bits [PermittedParameterSet (.mk k η₁ η₂ du dv h)]] else none
    | _ => none),
  ("category", fun
    | [] => some [.int ML_KEM_512.category, .int ML_KEM_768.category, .int ML_KEM_1024.category]
    | _ => none),
  ("RecommendedLimit", fun
    | [] => some [.bits [RecommendedLimit none]]
    | [.int (.ofNat x)] => some [.bits [RecommendedLimit (some x)]]
    | _ => none),
  ("PermittedLimit", fun | [.int (.ofNat x)] => some [.bits [PermittedLimit x]] | _ => none),
  ("slice", fun
    | [.bytes x, .int (.ofNat k), .int (.ofNat m)] => do
      if h : _ then one (slice (← vector? x.length x) k m (s := m - k) h) else none
    | _ => none),
  ("round", fun | [.int a, .int b] => some [.int (round (a / b))] | _ => none),
  ("BitRev7", fun | [.int (.ofNat r)] => do some [.int (BitRev7 (← z? 128 r))] | _ => none),
  ("ForExample", fun | [] => some ((ForExample.1.toList ++ ForExample.2.1.toList ++ [ForExample.2.2]).map fun x : Nat => .int x) | _ => none),
  ("PRF", fun
    | [.int (.ofNat η), .bytes s, .bytes [b]] => do one (PRF η (← vector? 32 s) b)
    | _ => none),
  ("H", fun | [.bytes s] => one (H s) | _ => none),
  ("J", fun | [.bytes s] => one (J s) | _ => none),
  ("G", fun | [.bytes s] => pair (G s) | _ => none),
  ("SHAKE128example", fun args => some [.bytes (SHAKE128example
    (args.filterMap fun | .bytes x => some x | _ => none) (args.filterMap fun | .int b => some b.toNat | _ => none))]),
  ("BitsToBytes", fun | [.bits b] => do one (BitsToBytes (← vector? (8 * (b.length / 8)) b)) | _ => none),
  ("BytesToBits", fun | [.bytes x] => do some [.bits (BytesToBits (← vector? x.length x))] | _ => none),
  ("Compress", fun
    | [.int (.ofNat d), .int (.ofNat x)] => do some [.int (Compress d (← z? _ x))]
    | _ => none),
  ("Decompress", fun
    | [.int (.ofNat d), .int (.ofNat y)] => do some [.int (Decompress d (← z? _ y))]
    | _ => none),
  ("ByteEncode", fun
    | [.int (.ofNat d), .bytes F] => withModulus d fun m _ => do one (ByteEncode d (← array? m F))
    | [.int (.ofNat d), .int (.ofNat k), .bytes F] =>
      withModulus d fun m _ => do one (ByteEncode.vec d (← parts? k (array? m) F))
    | _ => none),
  ("ByteDecode", fun
    | [.int (.ofNat d), .bytes B] => withModulus d fun _ _ => do array (ByteDecode d (← vector? _ B))
    | [.int (.ofNat d), .int (.ofNat k), .bytes B] =>
      withModulus d fun _ _ => do arrays (ByteDecode.vec d (k := k) (← vector? _ B))
    | _ => none),
  ("SampleNTT", fun | [.bytes B] => do array (← SampleNTT (← vector? _ B)) | _ => none),
  -- The loop entered with zeros in â.
  ("SampleNTT.while", fun
    | [.bytes B, .int (.ofNat j)] => do array (← SampleNTT.while (XOF.Absorb XOF.Init B) 0 j)
    | _ => none),
  ("SamplePolyCBD", fun | [.int (.ofNat η), .bytes B] => do array (SamplePolyCBD η (← vector? _ B)) | _ => none),
  ("NTT", fun | [.bytes f] => do array (NTT (← array? q f)) | _ => none),
  ("NTTinv", fun | [.bytes f] => do array (NTTinv (← array? q f)) | _ => none),
  ("MultiplyNTTs", fun | [.bytes f, .bytes g] => do array ((← array? q f) ×T (← array? q g)) | _ => none),
  ("BaseCaseMultiply", fun
    | [.int (.ofNat a₀), .int (.ofNat a₁), .int (.ofNat b₀), .int (.ofNat b₁), .int (.ofNat γ)] => do
      let (c₀, c₁) := BaseCaseMultiply (← z? _ a₀) (← z? _ a₁) (← z? _ b₀) (← z? _ b₁) (← z? _ γ)
      some [.int c₀, .int c₁]
    | _ => none),
  ("scale", fun
    | [.int (.ofNat k), .bytes f, .bytes u] => do arrays (scale (← array? q f) (← parts? k (array? q) u))
    | _ => none),
  -- Â ∘ û, Âᵀ ∘ û and ûᵀ ∘ v̂
  ("products", fun
    | [.int (.ofNat k), .bytes A, .bytes u, .bytes v] => do
      let (A, u, v) := (← parts? k (parts? k (array? q)) A, ← parts? k (array? q) u, ← parts? k (array? q) v)
      arrays (mulVec A u) ++ arrays (transposeMulVec A u) ++ array (dot u v)
    | _ => none),
  ("ParameterSet", fun
    | [.int (.ofNat k), .int (.ofNat η₁), .int (.ofNat η₂), .int (.ofNat du), .int (.ofNat dv)] =>
      if h : _ then some [.int (ParameterSet.mk k η₁ η₂ du dv h).k] else some [.fail]
    | _ => none),
  ("constants", fun | [] => some [.int n, .int q, .int ζ] | _ => none)]

/-- Lines of Algorithms 13 to 15 that join several functions: a noise polynomial, t̂, u, v and w. -/
def steps : List Op :=
  let vec (k : Nat) : Bytes → Option (Vector Rq k) := parts? k (array? q)
  [("noise", fun
    | [.int (.ofNat η), .bytes s, .bytes [b]] => do array (SamplePolyCBD η (PRF η (← vector? 32 s) b))
    | _ => none),
  ("t", fun
    | [.int (.ofNat k), .bytes A, .bytes s, .bytes e] => do
      let t : Vector Tq k := mulVec (← parts? k (vec k) A) (← vec k s) + (← vec k e)
      arrays t
    | _ => none),
  ("u", fun
    | [.int (.ofNat k), .bytes A, .bytes y, .bytes e₁] => do
      let u : Vector Rq k := (transposeMulVec (← parts? k (vec k) A) (← vec k y)).map NTTinv + (← vec k e₁)
      arrays u
    | _ => none),
  ("v", fun
    | [.int (.ofNat k), .bytes t, .bytes y, .bytes e₂, .bytes μ] => do
      let v : Rq := NTTinv (dot (← vec k t) (← vec k y)) + (← array? q e₂) + (← array? q μ)
      array v
    | _ => none),
  ("w", fun
    | [.int (.ofNat k), .bytes s, .bytes u, .bytes v] => do
      let w : Rq := (← array? q v) - NTTinv (dot (← vec k s) ((← vec k u).map NTT))
      array w
    | _ => none)]

def parametrised [ParameterSet] (strength : Nat) : List Op := [
  ("Table2", fun | [] => some ([k, η₁, η₂, du, dv, strength].map fun x : Nat => .int x) | _ => none),
  ("PermittedGenerator", fun | [.int (.ofNat x)] => some [.bits [PermittedGenerator x strength]] | _ => none),
  ("K-PKE.KeyGen", fun | [.bytes d] => do pair (← K_PKE.KeyGen (← vector? _ d)) | _ => none),
  ("K-PKE.Encrypt", fun
    | [.bytes ek, .bytes m, .bytes r] => do one (← K_PKE.Encrypt (← vector? _ ek) (← vector? _ m) (← vector? _ r))
    | _ => none),
  ("K-PKE.Decrypt", fun
    | [.bytes dk, .bytes c] => do one (K_PKE.Decrypt (← vector? _ dk) (← vector? _ c))
    | _ => none),
  ("KeyGen_internal", fun
    | [.bytes d, .bytes z] => do pair (← ML_KEM.KeyGen_internal (← vector? _ d) (← vector? _ z))
    | _ => none),
  ("Encaps_internal", fun
    | [.bytes ek, .bytes m] => do pair (← ML_KEM.Encaps_internal (← vector? _ ek) (← vector? _ m))
    | _ => none),
  ("Decaps_internal", fun
    | [.bytes dk, .bytes c] => do one (← ML_KEM.Decaps_internal (← vector? _ dk) (← vector? _ c))
    | _ => none),
  ("KeyGen", fun | [d, z] => do orFail pair (← ML_KEM.KeyGen (← random? d) (← random? z)) | _ => none),
  ("EncapsulationKeyCheck", fun | [.bytes ek] => orFail one (EncapsulationKeyCheck ek) | _ => none),
  ("DecapsulationKeyCheck", fun | [.bytes dk] => orFail one (DecapsulationKeyCheck dk) | _ => none),
  ("CiphertextCheck", fun | [.bytes c] => orFail one (CiphertextCheck c) | _ => none),
  ("KeyPairCheck", fun
    | [.bytes ek, .bytes dk, .bytes m] => do orFail pair (← KeyPairCheck ek dk none (← vector? _ m))
    | [.bytes ek, .bytes dk, .bytes d, .bytes z, .bytes m] => do
      orFail pair (← KeyPairCheck ek dk (some (← vector? _ d, ← vector? _ z)) (← vector? _ m))
    | _ => none),
  -- The operations below fail where the precondition does not hold.
  ("Encaps", fun
    | [.bytes ek, m] => do
      let some ek := vector? _ ek | some [.fail]
      if h : _ then orFail pair (← ML_KEM.Encaps ek (← random? m) h) else some [.fail]
    | _ => none),
  ("Decaps", fun
    | [.bytes dk, .bytes c] => do
      let (some dk, some c) := (vector? _ dk, CiphertextCheck c) | some [.fail]
      if h : _ then one (← ML_KEM.Decaps dk c h) else some [.fail]
    | _ => none),
  -- Expands the key from the seed d ‖ z, and gives the encapsulation key too.
  ("Decaps-seed", fun
    | [.bytes seed, .bytes c] => do
      let (some seed, some c) := (vector? 64 seed, CiphertextCheck c) | some [.fail]
      let (ek, dk) ← ML_KEM.KeyGen_internal (slice seed 0 32) (slice seed 32 64)
      if h : _ then pair (ek, ← ML_KEM.Decaps dk c h) else none
    | _ => none)]

def ops : List Op :=
  let sets := [(512, @parametrised ML_KEM_512 ML_KEM_512.strength),
    (768, @parametrised ML_KEM_768 ML_KEM_768.strength), (1024, @parametrised ML_KEM_1024 ML_KEM_1024.strength)]
  general ++ steps ++ sets.flatMap fun (name, ops) => ops.map fun (op, f) => (s!"ML-KEM-{name}.{op}", f)

end Run.Fips203
