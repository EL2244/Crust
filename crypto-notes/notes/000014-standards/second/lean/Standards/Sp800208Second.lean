import Standards.Rfc8391
import Standards.Rfc8554

/-!
# SP 800-208, Stateful Hash-Based Signature Schemes (October 2020), second text

A parameter set is a point of a product, a hash function with one or two small numbers, and the columns of the
tables are formulas in these. Trees are those of Section 3, given by the value at each height and index. A key
holds its seeds, its place and a count, and the rest is a function of them. The loops of 7.2 are in closed form.
`Theorems/Sp800208Second` compares the formulas with the tables and the algorithms of the two RFCs.
-/
namespace Standards.Sp800208Second
open Rfc8391 (𝔹 toByte Address)

/-! ## 2 Mathematical symbols -/

/-- 2.3. -/
def T192 (X : Bits) (h : 192 ≤ X.length := by bound) : Vector Bool 192 := first 192 X

/-- 2.3: the four hash functions, in the order of the subsections of 4 and 5. -/
inductive Fn
  | SHA256 | SHA256_192 | SHAKE256_256 | SHAKE256_192
  deriving DecidableEq

namespace Fn

/-- 2.3: the place in that order, and the function at a place. -/
def rank : Fn → Fin 4
  | SHA256 => 0 | SHA256_192 => 1 | SHAKE256_256 => 2 | SHAKE256_192 => 3

def all : List Fn := [SHA256, SHA256_192, SHAKE256_256, SHAKE256_192]

/-- 2.3: the number of bytes in an output. -/
@[reducible] def n : Fn → Nat
  | SHA256 | SHAKE256_256 => 32
  | SHA256_192 | SHAKE256_192 => 24

theorem n_eq (f : Fn) : f.n = 32 ∨ f.n = 24 := by cases f <;> simp

/-- 2.3: the lengths in bytes of the messages that a function takes. -/
@[reducible] def Takes : Fn → Nat → Prop
  | SHA256, ℓ | SHA256_192, ℓ => ℓ < 2 ^ 61
  | _, _ => True

theorem takes (f : Fn) {ℓ : Nat} (h : ℓ < 2 ^ 61) : f.Takes ℓ := by cases f <;> simp [Takes, h]

/-- 2.3: the functions on bytes, whose bits stand in the order of FIPS 180-4 or of FIPS 202. -/
def hash : (f : Fn) → (M : Bytes) → f.Takes M.length → 𝔹 f.n
  | SHA256, M, h => Fips180.SHA256.bytes M h
  | SHA256_192, M, h => bytesOfBitsMsb (n := 24) (T192 (bitsOfBytesMsb (Fips180.SHA256.bytes M h)))
  | SHAKE256_256, M, _ => bytesOfBitsLsb (Fips202.SHAKE256 (bitsOfBytesLsb M) 256)
  | SHAKE256_192, M, _ => bytesOfBitsLsb (n := 24) (Fips202.SHAKE256 (bitsOfBytesLsb M) 192)

end Fn

/-! ## 3 General discussion -/

namespace Winternitz
variable {α : Type} (H : α → α) {b : Nat}

/-- 3.1: one chain. `N.rev` is `b - 1 - N`. -/
def pub (b : Nat) [NeZero b] (x : α) : α := Nat.repeat H (0 : Fin b).rev x
def sign (x : α) (N : Fin b) : α := Nat.repeat H N x
def Valid [DecidableEq α] (pub : α) (N : Fin b) (s : α) : Bool := pub = Nat.repeat H N.rev s

/-- 3.1. -/
def checksum (N : List (Fin b)) : Nat := (N.map fun Nₖ => Nₖ.rev.val).sum

/-- Figure 3: the digits that are signed, those of the digest and the last `c` of the checksum. -/
def digits [NeZero b] (c : Nat) (N : List (Fin b)) : List (Fin b) :=
  N ++ List.ofFn fun i : Fin c => .ofNat b (checksum N / b ^ i.rev.val)

/-- 3.4: a chain with the prefixes `p₁, p₂, …`. -/
def prefixed {n : Nat} (H : Bytes → 𝔹 n) (p : List Bytes) (x : 𝔹 n) : 𝔹 n := p.foldl (fun x pⱼ => H (pⱼ ++ x)) x

end Winternitz

/-- 3.2: a hash tree. `join x y` hashes two values of height `x` to the value with index `y` above them. -/
structure Merkle (α : Type) where
  leaf : Nat → α
  join : (x y : Nat) → α → α → α

namespace Merkle
variable {α : Type}

/-- 3.2: the value at height `x` and index `y`. The root of a tree of height `h` is `node h 0`. -/
def node (T : Merkle α) : (x y : Nat) → α
  | 0, y => T.leaf y
  | x + 1, y => T.join x y (node T x (2 * y)) (node T x (2 * y + 1))

/-- Figure 4: what the signer provides for leaf `i`, the sibling at each height. -/
def path (T : Merkle α) (h i : Nat) : Vector α h := .ofFn fun x => T.node x (i / 2 ^ x.val ^^^ 1)

/-- Figure 4: what the verifier computes at height `x` from a value for leaf `i`. -/
def climb (join : Nat → Nat → α → α → α) {h : Nat} (path : Vector α h) (i : Nat) (leaf : α) : (x : Nat) → x ≤ h → α
  | 0, _ => leaf
  | x + 1, hx =>
    let below := climb join path i leaf x (by omega)
    if i / 2 ^ x % 2 = 0 then join x (i / 2 ^ (x + 1)) below path[x] else join x (i / 2 ^ (x + 1)) path[x] below

end Merkle

/-- Figure 6: `H t` is the hash function after the number `t` at the head of its input. -/
def masked {n : Nat} (H : Fin 5 → Bytes → 𝔹 n) (SEED ADDR ADDR' : Bytes) (input : 𝔹 n) : 𝔹 n :=
  H 0 (H 3 (SEED ++ ADDR) ++ (input ^^^ H 3 (SEED ++ ADDR')) : 𝔹 (n + n))

/-! ## 4 LMS parameter sets -/

/-- 4: a function as RFC 8554 takes it, with the limit of SHA-256 on all four. -/
abbrev Fn.toHash (f : Fn) : Hash :=
  ⟨if f.rank < 2 then 64 else 136, f.n, 2 ^ 61, fun M h => f.hash M (f.takes h), by cases f <;> decide⟩

/-- 4: the part of a name that stands for the function. -/
def Fn.family (f : Fn) (sha shake : String) : String := if f.rank < 2 then sha else shake

/-- Table 1, Table 3, Table 5, Table 7: row `e` of the table for `f`. -/
structure OtsSet where
  f : Fn
  e : Fin 4
  deriving DecidableEq

namespace OtsSet
variable (s : OtsSet)

/-- Table 1: `p` counts the digits of the digest and of its largest checksum (3.1) in base `2^w`. -/
def w : Nat := 2 ^ s.e.val
def u : Nat := 8 * s.f.n / s.w
def v : Nat := (s.u * (2 ^ s.w - 1)).log2 / s.w + 1
def p : Nat := s.u + s.v
def name : String := s!"LMOTS_{s.f.family "SHA256" "SHAKE"}_N{s.f.n}_W{s.w}"

/-- Table 1: the numeric identifier, as the registry that 4 names has it and as the tables print it. -/
def id : Nat := 4 * s.f.rank.val + s.e.val + 1
def printed : Option Nat := if s.f = .SHA256 then some s.id else none

instance : NeZero s.w := ⟨Nat.ne_of_gt (Nat.two_pow_pos _)⟩

/-- 4: the parameters as RFC 8554 takes them. The shift `ls` puts the `v` digits at the head of 16 bits. -/
@[reducible] def rfc : Rfc8554.LMOTS.ParameterSet where
  type := ⟨s.id, by unfold id; omega⟩
  hash := s.f.toHash
  n := s.f.n
  w := s.w
  p := s.p
  ls := 16 - s.v * s.w
  valid := by obtain ⟨f, e⟩ := s; revert e; cases f <;> decide

end OtsSet

/-- Table 2, Table 4, Table 6, Table 8: row `k` of the table for `f`. -/
structure LmsSet where
  f : Fn
  k : Fin 5
  deriving DecidableEq

namespace LmsSet
variable (s : LmsSet)

/-- Table 2. -/
def h : Nat := 5 * (s.k.val + 1)
def name : String := s!"LMS_{s.f.family "SHA256" "SHAKE"}_M{s.f.n}_H{s.h}"
def id : Nat := 5 * s.f.rank.val + s.k.val + 5
def printed : Option Nat := if s.f = .SHA256 then some s.id else none

/-- 4. -/
@[reducible] def rfc : Rfc8554.LMS.ParameterSet where
  type := ⟨s.id, by unfold id; omega⟩
  hash := s.f.toHash
  m := s.f.n
  h := s.h
  valid := by obtain ⟨f, k⟩ := s; revert k; cases f <;> decide

end LmsSet

/-- 4: all approved sets. -/
def OtsSet.all : List OtsSet := Fn.all.flatMap fun f => (List.finRange 4).map (⟨f, ·⟩)
def LmsSet.all : List LmsSet := Fn.all.flatMap fun f => (List.finRange 5).map (⟨f, ·⟩)

/-- 4: the parameter sets of an LMS instance. -/
structure Lms where
  ots : OtsSet
  lms : LmsSet
  same : ots.f = lms.f
  deriving DecidableEq

/-- 4: the trees of an HSS instance, each with its level. -/
def Hss.Approved (trees : List (Nat × Lms)) : Bool :=
  trees.all fun (i, a) => trees.all fun (j, b) => a.lms.f = b.lms.f ∧ (i = j → a = b)

/-! ## 5 XMSS parameter sets -/

namespace Fn
variable (f : Fn)

/-- 5.1, 5.2, 5.3, 5.4: the five functions differ in the number `t` that is put first, in `pad` bytes. -/
def pad : Nat := if f.n = 32 then 32 else 4

theorem pad_eq : f.pad = 32 ∨ f.pad = 4 := by unfold pad; split <;> simp

def keyed (t : Fin 5) (KEY M : Bytes) (h : f.Takes (f.pad + KEY.length + M.length) := by bound) : 𝔹 f.n :=
  f.hash (toByte t f.pad (by rcases f.pad_eq with e | e <;> rw [e] <;> omega) ++ KEY ++ M)
    (by simpa [Nat.add_assoc] using h)

theorem short {a b : Nat} (h : a ≤ 3 * f.n ∧ b ≤ f.n + 32) : f.Takes (f.pad + a + b) := by
  have := f.n_eq; have := f.pad_eq; exact f.takes (by omega)

/-- Table 9: the functions as RFC 8391 takes them. -/
@[reducible] def rfc : Rfc8391.Functions where
  n := f.n
  w := 16
  F KEY M := f.keyed 0 KEY M (f.short (by bound))
  H KEY M := f.keyed 1 KEY M (f.short (by have := f.n_eq; bound))
  fits ℓ := f.Takes (f.pad + 3 * f.n + ℓ)
  H_msg KEY M h := f.keyed 2 KEY M (by simpa using h)
  PRF KEY M := f.keyed 3 KEY M (f.short (by have := f.n_eq; bound))
  range := by cases f <;> decide
  size := by have := f.n_eq; omega

/-- 5.1. -/
def PRFkeygen (KEY : 𝔹 f.n) (M : 𝔹 (f.n + 32)) : 𝔹 f.n := f.keyed 4 KEY M (f.short (by bound))

/-- Table 9: two digits for each byte of a digest, and three for the checksum. -/
def len : Nat := 2 * f.n + 3
def wotsName : String := s!"WOTSP-{f.family "SHA2" "SHAKE256"}_{8 * f.n}"
def wotsId : Nat := if f = SHA256 then 1 else 4 + f.rank.val

end Fn

/-- 5: the shape of a multi-tree, `d` layers of trees of height `k = h / d`. XMSS has `d = 1` (6.2). -/
structure Shape where
  f : Fn
  k : Nat
  d : Nat
  OID : BitVec 32
  range : 0 < k ∧ k ≤ 32 ∧ 0 < d ∧ d * k ≤ 64

/-- 5. -/
abbrev Shape.h (S : Shape) : Nat := S.d * S.k

/-- Table 10, Table 12, Table 14, Table 16: row `r` of the table for `f`. -/
structure XmssSet where
  f : Fn
  r : Fin 3

namespace XmssSet
variable (s : XmssSet)

/-- Table 10. -/
def h : Nat := #v[10, 16, 20].get s.r
def name : String := s!"XMSS-{s.f.family "SHA2" "SHAKE256"}_{s.h}_{8 * s.f.n}"
def id : Nat := (if s.f = .SHA256 then 0x01 else 0x0A + 3 * s.f.rank.val) + s.r.val
def shape : Shape := ⟨s.f, s.h, 1, .ofNatLT s.id (by unfold id; split <;> omega), by
  obtain ⟨f, r⟩ := s; simp only [h]; revert r; decide⟩
def all : List XmssSet := Fn.all.flatMap fun f => (List.finRange 3).map (⟨f, ·⟩)

end XmssSet

/-- Table 11, Table 13, Table 15, Table 17: row `r` of the table for `f`. -/
structure MtSet where
  f : Fn
  r : Fin 8

namespace MtSet
variable (s : MtSet)

/-- Table 11: the total height is 20, 40 or 60, and that of one tree is 20, 10 or 5, with more than one layer. -/
def h : Nat := 20 * ((s.r.val + 1) / 3 + 1)
def k : Nat := 20 / 2 ^ ((s.r.val + 1) % 3)
def d : Nat := s.h / s.k
def name : String := s!"XMSSMT-{s.f.family "SHA2" "SHAKE256"}_{s.h}/{s.d}_{8 * s.f.n}"
def id : Nat := (if s.f = .SHA256 then 0x01 else 0x19 + 8 * s.f.rank.val) + s.r.val
def shape : Shape := ⟨s.f, s.k, s.d, .ofNatLT s.id (by unfold id; split <;> omega), by
  obtain ⟨f, r⟩ := s; simp only [d, h, k]; revert r; decide⟩
def all : List MtSet := Fn.all.flatMap fun f => (List.finRange 8).map (⟨f, ·⟩)

end MtSet

/-! ## 6 Random number generation -/

/-- 6: why an operation gives no result. -/
inductive Refusal
  | generator | exhausted | length | unsigned
  deriving DecidableEq

/-- 6: `ℓ` bytes from a generator whose instantiation supports at least `s` bits of security strength. -/
structure Draw (ℓ s : Nat) where
  strength : Nat
  enough : s ≤ strength
  output : RBG ℓ

/-- 6. -/
def Draw.get {ℓ s : Nat} (r : Draw ℓ s) : Except Refusal (𝔹 ℓ) := r.output.elim (.error .generator) .ok

/-- 6: every draw but that of `I`. -/
abbrev Fn.Draw (f : Fn) := Sp800208Second.Draw f.n (8 * f.n)

namespace Lms
variable {P : Lms}
open Rfc8554

/-- 6.1: a private key, of which `q` one-time keys are spent. -/
structure Key (P : Lms) where
  I : 𝔹 16
  SEED : 𝔹 P.lms.f.n
  q : Fin (2 ^ P.lms.h + 1)

/-- 6.1. -/
def keyGen (P : Lms) (I : Draw 16 128) (SEED : P.lms.f.Draw) : Except Refusal P.Key := do
  return ⟨← I.get, ← SEED.get, 0⟩

/-- 6.1: the key with all its private elements. -/
def Key.rfc (K : P.Key) : @LMS.PrivateKey P.lms.rfc P.ots.rfc :=
  have := @LMS.bounds P.lms.rfc
  @LMS.PrivateKey.mk P.lms.rfc P.ots.rfc K.I (.ofFn fun q => @LMOTS.PrivateKey.mk P.ots.rfc K.I ⟨q, by omega⟩
    (.ofFn fun i => @LMS.x P.lms.rfc P.ots.rfc K.SEED K.I q i)) K.q

/-- 6.1. -/
def Key.publicKey (K : P.Key) : 𝔹 (24 + P.lms.f.n) := @LMS.publicKey P.lms.rfc P.ots.rfc K.rfc

/-- 6.1: a signature and the next state of the key. -/
def Key.sign (K : P.Key) (M : Bytes) (C : P.ots.f.Draw) : Except Refusal (Bytes × P.Key) :=
  if hM : M.length < limit then do
    let C ← C.get
    let some (S, next) := @LMS.sign P.lms.rfc P.ots.rfc K.rfc M (some C) hM | throw .exhausted
    return (S, {K with q := @LMS.PrivateKey.q P.lms.rfc P.ots.rfc next})
  else throw .length

end Lms

/-- 6.1: the keys of several instances, each from draws of its own. -/
def Hss.keyGen {L : Nat} (P : Fin L → Lms) (I : Fin L → Draw 16 128) (SEED : (i : Fin L) → (P i).lms.f.Draw) :
    Except Refusal (Vector ((P : Lms) × P.Key) L) :=
  Vector.ofFnM fun i => do return ⟨P i, ← (P i).keyGen (I i) (SEED i)⟩

/-! ## 7 Distributed multi-tree signatures -/

/-- 7.1: what the external device puts together for two levels. -/
def Hss.publicKey (top : Bytes) : Bytes := Rfc8554.u32str 2 ++ top
def Hss.signature (onBottom bottom onMessage : Bytes) : Bytes := Rfc8554.u32str 1 ++ onBottom ++ bottom ++ onMessage

section
open Rfc8391
variable {S : Shape}

/-- Algorithm 10': the range of `L` and `t`. -/
structure Place (S : Shape) where
  L : Fin S.d
  t : Fin (2 ^ ((S.d - 1 - L.val) * S.k))

/-- Algorithm 10': the one tree of the top layer. -/
def Place.top (S : Shape) : Place S := ⟨⟨S.d - 1, by have := S.range; omega⟩, ⟨0, Nat.two_pow_pos _⟩⟩

/-- Algorithm 10': the address with these values of the type and the three words after it. -/
def Place.address (P : Place S) (type a b c : Nat) : Address :=
  ⟨#v[.ofNat 32 P.L, .ofNat 32 (P.t.val / 2 ^ 32), .ofNat 32 P.t,
    .ofNat 32 type, .ofNat 32 a, .ofNat 32 b, .ofNat 32 c, 0]⟩

theorem Place.index_lt (P : Place S) (i : Fin (2 ^ S.k)) : P.t.val * 2 ^ S.k + i.val < 2 ^ S.h ∧ 2 ^ S.h ≤ 2 ^ 64 := by
  refine ⟨?_, Nat.pow_le_pow_right (by omega) S.range.2.2.2⟩
  have := Nat.mul_le_mul_right (2 ^ S.k) P.t.isLt
  have : 2 ^ ((S.d - 1 - P.L) * S.k) * 2 ^ S.k ≤ 2 ^ S.h := by
    rw [← Nat.pow_add, ← Nat.succ_mul]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))
  simp only [Nat.succ_mul] at *; omega

/-- Algorithm 10': the number `idx` of one-time key `i` of a tree among those of its layer. -/
def Place.index (P : Place S) (i : Fin (2 ^ S.k)) : Fin (2 ^ S.h) := ⟨P.t.val * 2 ^ S.k + i.val, (P.index_lt i).1⟩

/-- Algorithm 10': a public key without its identifier. -/
structure Public (S : Shape) where
  root : 𝔹 S.f.n
  SEED : 𝔹 S.f.n

/-- Algorithm 10': `OID || root || SEED`. -/
def Public.bytes (PK : Public S) : 𝔹 (4 + S.f.n + S.f.n) := bytesBE (n := 4) S.OID ++ PK.root ++ PK.SEED

/-- Algorithm 10': what determines a tree. -/
structure Tree (S : Shape) where
  place : Place S
  S_XMSS : 𝔹 S.f.n
  SEED : 𝔹 S.f.n

namespace Tree
variable (T : Tree S)

/-- 6.2: `sk[j]` of one-time key `i`. -/
def sk (i j : Nat) : 𝔹 S.f.n := S.f.PRFkeygen T.S_XMSS (T.SEED ++ (T.place.address 0 i j 0).bytes)

/-- Algorithm 10': `wots_sk[i]`. -/
def wots_sk (i : Nat) : @WOTS.Array S.f.rfc.toWOTS := .ofFn fun j => T.sk i j

/-- Algorithm 10': the hash tree over the one-time keys, with the functions of RFC 8391. -/
def merkle : Merkle (𝔹 S.f.n) :=
  let _ := S.f.rfc
  { leaf i := ltree (WOTS_genPK (T.wots_sk i) T.SEED (T.place.address 0 i 0 0)) T.SEED (T.place.address 1 i 0 0)
    join x y left right := RAND_HASH left right T.SEED (T.place.address 2 0 x y) }

/-- Algorithm 10': `PK`. -/
def «public» : Public S := ⟨T.merkle.node S.k 0, T.SEED⟩

end Tree

/-- Algorithm 10': `SK`, where `root` is that of the top tree and `spent` is `idx - t * 2^(h / d)`. -/
structure Module (S : Shape) extends Tree S where
  SK_PRF : 𝔹 S.f.n
  root : 𝔹 S.f.n
  spent : Fin (2 ^ S.k + 1)

/-- Algorithm 10': the inputs. `SEED` is drawn for the top tree only. -/
inductive Request (S : Shape)
  | top (SEED : S.f.Draw)
  | below (P : Place S) (h : P.L.val ≠ S.d - 1) (PK_MT : Public S)

/-- Algorithm 10'. -/
def keyGen (S_XMSS SK_PRF : S.f.Draw) : Request S → Except Refusal (Module S)
  | .top SEED => do
    let T : Tree S := ⟨.top S, ← S_XMSS.get, ← SEED.get⟩
    return ⟨T, ← SK_PRF.get, T.public.root, 0⟩
  | .below P _ PK_MT => do
    return ⟨⟨P, ← S_XMSS.get, PK_MT.SEED⟩, ← SK_PRF.get, PK_MT.root, 0⟩

/-- Algorithm 12': `Sig`. -/
structure Signature (S : Shape) where
  idx : Fin (2 ^ S.h)
  r : 𝔹 S.f.n
  ots : @WOTS.Array S.f.rfc.toWOTS
  auth : Vector (𝔹 S.f.n) S.k

/-- Algorithm 12': the output of `treeSig`, and the whole with an index of `width` bytes. -/
def Signature.reduced (Sig : Signature S) : Bytes := (Sig.ots ++ Sig.auth).flatten
def Signature.bytes (Sig : Signature S) (width : Nat) (h : S.h ≤ 8 * width := by bound) : Bytes :=
  toByte Sig.idx width (Nat.lt_of_lt_of_le Sig.idx.isLt (Nat.pow_le_pow_right (by omega) h)) ++ Sig.r ++ Sig.reduced

instance (f : Fn) (ℓ : Nat) : Decidable (f.Takes ℓ) := by cases f <;> infer_instance

/-- Algorithm 12': `r` and `M'`. -/
def Module.digest (K : Module S) (i : Fin (2 ^ S.k)) (M : Bytes) : Except Refusal (𝔹 S.f.n × 𝔹 S.f.n) :=
  have := K.place.index_lt i
  have : 2 ^ 64 ≤ 2 ^ (8 * S.f.n) := @two_pow_n S.f.rfc
  let idx := K.place.index i
  if K.place.L.val > 0 then
    if h : M.length = S.f.n then .ok (.replicate _ 0, first _ M) else .error .length
  else if h : S.f.Takes (S.f.pad + 3 * S.f.n + M.length) then
    let r := S.f.rfc.PRF K.SK_PRF (toByte idx 32 (by have := idx.isLt; omega))
    .ok (r, S.f.rfc.H_msg ((r ++ K.root ++ toByte idx S.f.n (by have := idx.isLt; omega)).cast (by bound)) M h)
  else .error .length

/-- Algorithm 12': the signature and the next state. -/
def Module.sign (K : Module S) (M : Bytes) : Except Refusal (Signature S × Module S) :=
  if h : K.spent.val < 2 ^ S.k then do
    let i : Fin (2 ^ S.k) := ⟨K.spent, h⟩
    let (r, M') ← K.digest i M
    let ots := @WOTS_sign S.f.rfc.toWOTS (K.wots_sk i) M' K.SEED (K.place.address 0 i 0 0)
    return (⟨K.place.index i, r, ots, K.merkle.path S.k i⟩, {K with spent := i.succ})
  else throw .exhausted

/-! In 7.2.2 the top module passes over `skip j` indices before it answers request `j`. -/
namespace Device
variable (skip : Nat → Nat)

/-- 7.2.2: the value of `t` at request `j`, which is one more than the index of the answer before it. -/
def target (j : Nat) : Nat := j + ((List.range j).map skip).sum

/-- 7.2.2: the requests that are answered with the expected index. -/
def answered (k : Nat) : List {j // target skip j < 2 ^ k} :=
  (List.range (2 ^ k)).filterMap fun j => if h : skip j = 0 ∧ target skip j < 2 ^ k then some ⟨j, h.2⟩ else none

/-- 7.2.2: a module of the bottom layer with `SigPK[t]`. -/
structure Bottom (S : Shape) where
  module : Module S
  SigPK : Signature S

/-- 7.2.2: key generation for `count` bottom trees under a fresh top module. Request `j` has its own draws. The
result ends with the number of indices that the top module has spent. -/
def keyGen (two : S.d = 2) (top : Module S) (count : Nat) (S_XMSS SK_PRF : Nat → S.f.Draw) :
    Except Refusal (List (Bottom S) × Nat) := do
  let kept := (answered skip S.k).take count
  if kept.length < count then throw .exhausted
  let requests := (kept.getLast?.map (·.val + 1)).getD 0
  if (List.range requests).any fun j => (S_XMSS j).output.isNone || (SK_PRF j).output.isNone then throw .generator
  let bottoms ← kept.mapM fun ⟨j, hj⟩ => do
    let P : Place S := ⟨⟨0, by omega⟩, ⟨target skip j, by simpa [two] using hj⟩⟩
    let K ← Sp800208Second.keyGen (S_XMSS j) (SK_PRF j) (.below P (by simp [P, two]) top.public)
    let (SigPK, _) ← {top with spent := ⟨target skip j, by omega⟩}.sign K.public.root
    return ⟨K, SigPK⟩
  return (bottoms, target skip requests)

/-- 7.2.2: the signature that the device returns for `Sig_tmp`. -/
def sign (SigPK : List (Signature S)) (Sig_tmp : Signature S) : Except Refusal Bytes :=
  match SigPK.find? fun s => s.idx.val = Sig_tmp.idx.val / 2 ^ S.k with
  | some s => .ok (Sig_tmp.bytes (ceilDiv S.h 8) (by unfold ceilDiv; omega) ++ s.reduced)
  | none => .error .unsigned

end Device
end

/-! ## 8 Conformance -/

/-- 8.1: the index in nonvolatile storage, and the leaf of the request in hand. -/
structure Counter where
  stored : Nat
  pending : Option Nat

/-- 8.1: what happens to a module. A request may pass over indices (7.2.2), and power may be lost (9.1). -/
inductive Event
  | accept (leaf : Nat) | store | «export» | powerLoss

/-- 8.1: the next state and the leaf of an exported signature, if a conforming module may take the step. -/
def Counter.step : Counter → Event → Option (Counter × Option Nat)
  | ⟨stored, pending⟩, .accept leaf =>
    if stored ≤ leaf ∧ ∀ p ∈ pending, p < stored then some (⟨stored, some leaf⟩, none) else none
  | ⟨_, some leaf⟩, .store => some (⟨leaf + 1, some leaf⟩, none)
  | ⟨stored, some leaf⟩, .export => if leaf < stored then some (⟨stored, none⟩, some leaf) else none
  | ⟨stored, _⟩, .powerLoss => some (⟨stored, none⟩, none)
  | ⟨_, none⟩, _ => none

/-- 8.1: the leaves of the signatures that a history exports. -/
def Counter.exports : Counter → List Event → Option (List Nat)
  | _, [] => some []
  | c, e :: history => do
    let (c, out) ← c.step e
    return out.toList ++ (← exports c history)

/-- 8.1, 8.2: what a module supports of LMS, and of XMSS or XMSS^MT. -/
def SupportsLms (ots : List OtsSet) (lms : List LmsSet) : Bool :=
  ots ≠ [] ∧ ots.all fun o => lms.any fun l => l.f = o.f
def SupportsOne {α : Type} (sets : List α) : Bool := !sets.isEmpty

/-- 8.1: the first sentence. -/
def Generates {α : Type} [DecidableEq α] (signing keyGeneration : List α) : Bool := signing.all (· ∈ keyGeneration)

/-- 8.2: the verifiers, with the approved sets. -/
def Lms.verify := @Rfc8554.LMS.verify (OtsSet.all.map (·.rfc)) (LmsSet.all.map (·.rfc))
def Hss.verify := @Rfc8554.HSS.verify (OtsSet.all.map (·.rfc)) (LmsSet.all.map (·.rfc))

/-- 8.2: a shape as RFC 8391 takes it. -/
@[reducible] def Shape.xmss (S : Shape) : Rfc8391.XMSS := {S.f.rfc with h := S.k, OID := S.OID, height := S.range.2.1}
@[reducible] def Shape.xmssmt (S : Shape) : Rfc8391.XMSSMT :=
  {S.f.rfc with
    h := S.h, d := S.d, OID := S.OID
    layers := have ⟨hk, _, hd, _⟩ := S.range
      ⟨Nat.mul_pos hd hk, by omega, Nat.dvd_mul_right .., by rwa [Nat.mul_div_cancel_left _ hd]⟩}

/-! ## Appendices A and B -/

/-- A: the lengths in bytes of `lmots_signature`, of the nodes in `lms_path` and of `lms_public_key`. -/
def OtsSet.signatureBytes (s : OtsSet) : Nat := 4 + s.f.n + s.p * s.f.n
def LmsSet.pathBytes (s : LmsSet) : Nat := s.h * s.f.n
def LmsSet.publicKeyBytes (s : LmsSet) : Nat := 4 + 4 + 16 + s.f.n

/-- B.3: the bytes of an index, and the strings of a reduced signature. -/
def MtSet.indexBytes (s : MtSet) : Nat := ceilDiv s.h 8
def MtSet.reducedStrings (s : MtSet) : Nat := s.f.len + s.k

end Standards.Sp800208Second
