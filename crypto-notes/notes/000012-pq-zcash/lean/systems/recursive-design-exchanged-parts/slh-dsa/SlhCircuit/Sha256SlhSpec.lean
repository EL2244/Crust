import Standards.Fips205
/-! slh_verify of FIPS 205 for SLH-DSA-SHA2-128f on bit strings (first bit = top bit of byte 0), the constants of the circuit, and the form of SHA-256 and slh_verify that the proofs follow. -/
namespace SlhRows
abbrev W := BitVec 32
abbrev B := List Bool
def toN (l : B) : Nat := l.foldl (fun a b => 2 * a + b.toNat) 0
def nb (n v : Nat) : B := (List.range n).map fun j => v.testBit (n - 1 - j)
def zs (n : Nat) : B := List.replicate n false
@[irreducible] def Kc (t : Nat) : W := Standards.Fips180.SHA256.K.toArray.getD t 0
@[ext] structure St (α : Type) where (a b c d e f g h : α) deriving DecidableEq
/-- the bits that the circuit appends to a message of n bits -/
def pad (n : Nat) : B := true :: (zs ((959 - n % 512) % 512) ++ nb 64 n)
section
open Standards Standards.Fips205
attribute [local instance] SLH_DSA_SHA2_128f
/-- the whole bytes of a string -/
def bytes (x : B) : Bytes := (bytesOfBitsMsb (n := x.length / 8) (first _ x (by omega))).toList
/-- False for strings that are not whole bytes and for messages too long for SHA-256. -/
def verify (M sig ctx pk : B) : Bool :=
  if h : (∀ x ∈ [M, sig, ctx, pk], x.length % 8 = 0) ∧ 82 + ctx.length / 8 + M.length / 8 < 2 ^ 61 then
    (PublicKeyCheck (bytes pk)).any (slh_verify (bytes M) (bytes sig) (bytes ctx) ·
      (decide_eq_true (show 64 + 16 + _ < _ by simp only [bytes, Vector.length_toList]; omega)))
  else false
end
namespace Fast
def S0 (x : W) := x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22
def S1 (x : W) := x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25
def s0 (x : W) := x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ x >>> 3
def s1 (x : W) := x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ x >>> 10
def ch (x y z : W) := (x &&& y) ^^^ (~~~x &&& z)
def maj (x y z : W) := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
def IV : St W := ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩
def rnd (s : St W) (k w : W) : St W :=
  let t1 := s.h + S1 s.e + ch s.e s.f s.g + k + w
  ⟨t1 + (S0 s.a + maj s.a s.b s.c), s.a, s.b, s.c, s.d + t1, s.e, s.f, s.g⟩
/-- the last 16 schedule words, newest first -/
def nxt (l : List W) : W := s1 (l.getD 1 0) + l.getD 6 0 + s0 (l.getD 14 0) + l.getD 15 0
def stp (p : St W × List W) (t : Nat) : St W × List W := (rnd p.1 (Kc t) (nxt p.2), nxt p.2 :: p.2.take 15)
def comp (h : St W) (m : Nat → W) : St W :=
  let s := ((List.range' 16 48).foldl stp ((List.range 16).foldl (fun s t => rnd s (Kc t) (m t)) h, ((List.range 16).map m).reverse)).1
  ⟨h.a + s.a, h.b + s.b, h.c + s.c, h.d + s.d, h.e + s.e, h.f + s.f, h.g + s.g, h.h + s.h⟩
def w32 (f : Nat → Bool) (o : Nat) : W := BitVec.ofNat 32 (toN ((List.range 32).map fun j => f (o + j)))
def blocks (f : Nat → Bool) : Nat → St W → Nat → St W
  | 0, s, _ => s
  | n+1, s, o => blocks f n (comp s fun i => w32 f (o + 32 * i)) (o + 512)
def outB (s : St W) : B := nb 32 s.a.toNat ++ nb 32 s.b.toNat ++ (nb 32 s.c.toNat ++ nb 32 s.d.toNat) ++ (nb 32 s.e.toNat ++ nb 32 s.f.toNat ++ (nb 32 s.g.toNat ++ nb 32 s.h.toNat))
def sha256 (m : B) : B := let a := (m ++ pad m.length).toArray; outB (blocks (fun j => a.getD j false) (a.size / 512) IV 0)
/-- ADRSc -/
def adr (layer tree ty a b c : Nat) : B := nb 8 layer ++ nb 64 tree ++ nb 8 ty ++ nb 32 a ++ nb 32 b ++ nb 32 c
variable (seed : B)
/-- F, H, T_l -/
def th (a x : B) : B := (sha256 (seed ++ zs 384 ++ (a ++ x))).take 128
def chain (L T kp i : Nat) : Nat → Nat → B → B
  | 0, _, x => x
  | n+1, s, x => chain L T kp i n (s + 1) (th seed (adr L T 0 kp i s) x)
def base2b (b : Nat) : Nat → B → List Nat
  | 0, _ => []
  | n+1, x => toN (x.take b) :: base2b b n (x.drop b)
def digits (m : B) : List Nat := let d := base2b 4 32 m; d ++ base2b 4 3 (nb 16 ((d.map (15 - ·)).sum <<< 4))
def ends (L T kp : Nat) : Nat → List Nat → List B → B
  | i, d :: ds, x :: xs => chain seed L T kp i (15 - d) d x ++ ends L T kp (i + 1) ds xs
  | _, _, _ => []
/-- z = height of x, ix = its tree index -/
def climb (f : Nat → Nat → B) : Nat → Nat → B → List B → B
  | _, _, x, [] => x
  | z, ix, x, u :: us => climb f (z + 1) (ix / 2) (th seed (f (z + 1) (ix / 2)) (if ix % 2 = 0 then x ++ u else u ++ x)) us
def xmss (L T lf : Nat) (m : B) (g : List B) : B :=
  climb seed (adr L T 2 0) 0 lf (th seed (adr L T 1 lf 0 0) (ends seed L T lf 0 (digits m) (g.take 35))) ((g.drop 35).take 3)
def ht : Nat → Nat → Nat → Nat → B → List B → B
  | 0, _, _, _, x, _ => x
  | n+1, L, T, lf, x, g => ht n (L + 1) (T / 8) (T % 8) (xmss seed L T lf x g) (g.drop 38)
def fors (T lf : Nat) : Nat → List Nat → List B → B
  | _, [], _ => []
  | i, d :: ds, g => climb seed (adr 0 T 3 lf) 0 (i * 64 + d) (th seed (adr 0 T 3 lf 0 (i * 64 + d)) (g.headD [])) ((g.drop 1).take 6) ++ fors T lf (i + 1) ds (g.drop 7)
def chunks : Nat → B → List B
  | 0, _ => []
  | n+1, x => x.take 128 :: chunks n (x.drop 128)
def hmsg (R pk M : B) : B := let s := R ++ pk.take 128 ++ sha256 (R ++ pk ++ M); (sha256 (s ++ nb 32 0) ++ sha256 (s ++ nb 32 1)).take 272
def inner (M : B) (g : List B) (pk : B) : Bool :=
  let dg := hmsg (g.headD []) pk M
  let T := toN ((dg.drop 200).take 64) % 2 ^ 63
  let lf := toN ((dg.drop 264).take 8) % 8
  let seed := pk.take 128
  ht seed 22 0 T lf (th seed (adr 0 T 4 lf 0 0) (fors seed T lf 0 (base2b 6 33 (dg.take 200)) (g.drop 1))) (g.drop 232) == pk.drop 128
def rawVerify (M sig ctx pk : B) : Bool :=
  sig.length == 8 * 17088 && pk.length == 256 && ctx.length ≤ 8 * 255 && inner (nb 8 0 ++ nb 8 (ctx.length / 8) ++ ctx ++ M) (chunks 1068 sig) pk
def verify (M sig ctx pk : B) : Bool :=
  M.length % 8 = 0 && ctx.length % 8 = 0 && 82 + ctx.length / 8 + M.length / 8 < 2 ^ 61 && rawVerify M sig ctx pk
end Fast
end SlhRows
