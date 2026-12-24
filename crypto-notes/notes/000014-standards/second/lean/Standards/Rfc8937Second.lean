import Standards.Rfc5869

/-!
# RFC 8937, Randomness Improvements for Security Protocols (October 2020), second text

The wrapper is a map on the outputs of `G`. It is fixed by a salt, which is computed once, and by a request.
-/
namespace Standards.Rfc8937Second

/-! ## 3 Randomness wrapper -/

/-- 3: `Extract` for salts of `M` bytes and keys of `L` bytes, and `Expand` on the `info` and `n` that it takes. -/
structure KDF (M L : Nat) where
  Extract : (salt : Vector Byte M) → (IKM : Vector Byte L) → Vector Byte L
  Takes : (info : Bytes) → (n : Nat) → Prop
  Expand : (k : Vector Byte L) → (info : Bytes) → (n : Nat) → Takes info n → Vector Byte n

variable {M L : Nat}

/-- 3: `H(Sig(sk, tag1))`. -/
def salt {SK Message : Type} (H : Hash) (Sig : SK → Message → Bytes) (sk : SK) (tag1 : Message)
    (h : (Sig sk tag1).length < H.max := by bound) : Vector Byte H.L :=
  H (Sig sk tag1) h

/-- 3: a request for `n` bytes under `tag2`, whose length is `L'`. -/
structure Request (F : KDF M L) where
  tag2 : Bytes
  n : Nat
  bounded : (L : Int) ≥ n - tag2.length
  taken : F.Takes tag2 n

/-- 3: the map from `G(L)` to `G'(n)`. -/
def wrap (F : KDF M L) (salt : Vector Byte M) (r : Request F) : Vector Byte L → Vector Byte r.n :=
  (F.Expand · r.tag2 r.n r.taken) ∘ F.Extract salt

/-- 3: `G'(n)`, given `G(L)`. -/
def G' {SK Message : Type} (H : Hash) (Sig : SK → Message → Bytes) (F : KDF H.L L) (sk : SK) (tag1 : Message)
    (r : Request F) (G : RBG L) (h : (Sig sk tag1).length < H.max := by bound) : RBG r.n :=
  G.map (wrap F (salt H Sig sk tag1) r)

/-! ## 4 Tag generation -/

/-- 4: the values that one invocation combines. -/
structure Use (SK Message : Type) (L : Nat) where
  G : Vector Byte L
  tag1 : Message
  sk : SK
  tag2 : Bytes

/-- 4: `tag2` is a nonce in a run of invocations: two that agree in the other values differ in it. -/
def Nonce {SK Message : Type} (run : List (Use SK Message L)) : Prop :=
  run.Pairwise fun u v => u.G = v.G ∧ u.tag1 = v.tag1 ∧ u.sk = v.sk → u.tag2 ≠ v.tag2

/-- 4: "both tags never collide" between the runs of two owners of a key, read of each tag and read of the pair. -/
def ApartInEach {SK Message : Type} (run run' : List (Use SK Message L)) : Prop :=
  ∀ u ∈ run, ∀ v ∈ run', u.sk = v.sk → u.tag1 ≠ v.tag1 ∧ u.tag2 ≠ v.tag2
def ApartInPair {SK Message : Type} (run run' : List (Use SK Message L)) : Prop :=
  ∀ u ∈ run, ∀ v ∈ run', u.sk = v.sk → u.tag1 ≠ v.tag1 ∨ u.tag2 ≠ v.tag2

/-- 4: a counter of `L'` bytes as `tag2`. -/
def counter (L' : Nat) (j : Fin (2 ^ (8 * L'))) : Vector Byte L' := bytesBE (.ofFin j)

/-! ## 5 Application to TLS -/

/-- 5: HKDF-Extract and HKDF-Expand, for which `L` is `HashLen`. -/
def HKDF (Hash : Hash) (M : Nat) (h : M < Hash.max := by bound) : KDF M Hash.L where
  Extract salt IKM := have := Hash.sizes; Rfc5869.HKDF_Extract Hash salt IKM
  Takes info n := n ≤ 255 * Hash.L ∧ Hash.B + Hash.L + info.length + 1 < Hash.max
  Expand k info n h := have := Hash.sizes; Rfc5869.HKDF_Expand Hash k info n

/-! ## 6 Implementation guidance -/

/-- 6: the results of several invocations, each with its own request and draw, one after the other. -/
def concatenated (F : KDF M L) (salt : Vector Byte M) (calls : List (Request F × RBG L)) : Option Bytes :=
  List.flatten <$> calls.mapM fun (r, G) => G.map fun g => (wrap F salt r g).toList

/-- 6: the sizes of the parts if `n` bytes are cut into parts of `c` bytes and a rest. -/
def parts (n c : Nat) [NeZero c] : Vector Nat (ceilDiv n c) := .ofFn fun j => min c (n - c * j.val)

end Standards.Rfc8937Second
