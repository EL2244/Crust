import Theorems.Rfc9382
import Theorems.Rfc9382Second.Mathematics

/-! The two texts of RFC 9382 agree. Names without a prefix are those of the second text. -/
namespace Standards.Rfc9382Second
open Process
open Rfc9382 (Ciphersuite Points)
open Rfc8032 (ascii)
set_option exponentiation.threshold 448

/-- A group of the first text as a setting. -/
abbrev setting (G : Rfc9382.Group) : Setting G := ⟨G.p, G.h, G.P, G.encode, G.decode⟩

def pair {α : Type} (a b : α) : Role → α
  | .A => a
  | .B => b

/-- What the first text shows of a run: no reason for an abort. -/
def seen {μ ε α : Type} : List μ × Option (Except ε α) → Option α × List μ
  | (sent, result) => (result.bind Except.toOption, sent)

namespace Agree

theorem len (S : Bytes) (h) : len S = Rfc9382.len S h := by rw [len_eq, Rfc9382.len, BitVec.ofNatLT_eq_ofNat]

theorem halves {n : ℕ} (X : Vector Byte (n + n)) {Y : Bytes} (e : X.toList = Y) (h) :
    (halves X .A, halves X .B) = Rfc9382.halves n Y h := by
  subst e; ext1 <;> ext1 <;> simp [Rfc9382Second.halves, Rfc9382.halves]

theorem otherCurve {α : Type} (f : Bytes → Option α) (x : String) :
    otherCurve f (ascii x) = pair (Rfc9382.otherM f x) (Rfc9382.otherN f x) := by
  funext r; cases r <;> simp [Rfc9382Second.otherCurve, pair, Rfc9382.otherM, Rfc9382.otherN, Role.letter, ascii]

theorem w (S : Ciphersuite) (MHF pw) : (setting S.G).w (MHF pw).toList = S.w MHF pw :=
  Fin.ext (by rw [Setting.w, Fin.val_ofNat, Ciphersuite.w, val_mod]; norm_cast)

theorem scalar (G : Rfc9382.Group) (prime : G.p.Prime) (w) : ((setting G).scalar w).toList = G.encodeScalar w := by
  have size : G.p.log2 / 8 + 1 = G.scalarSize := by
    change _ = ceilDiv (Sec1.clog2 G.p) 8
    obtain e | odd := prime.eq_two_or_odd
    · rw [e]; rfl
    have := prime.two_le
    have a := Nat.log2_self_le prime.ne_zero
    have : G.p.log2 ≠ 0 := by have := (Nat.le_log2 prime.ne_zero (k := 1)).2 this; omega
    have := dvd_pow_self 2 this
    have := @Nat.lt_log2_self G.p
    rw [Sec1.clog2, if_no (by omega), (Nat.log2_eq_iff (n := G.p - 1) (k := G.p.log2) (by omega)).2 (by omega), ceilDiv]
    omega
  exact List.reverse_injective (natOfBytesLE_injective (by simp [size])
    (((setting G).scalar_spec w).2.trans (G.natOfBytesBE_encodeScalar w).symm))

end Agree

variable {S : Ciphersuite} {Γ : Type} [AddCommGroup Γ] {φ : Γ → S.G}

/-- `F` has the values of these functions wherever they are defined. -/
structure Primitives.Extends {n k : ℕ} (F : Primitives n k) (H : Standards.Hash)
    (KDF : (ikm salt info : Bytes) → (L : ℕ) → Rfc9382.Takes H ikm salt info L → Vector Byte L)
    (MAC : Vector Byte k → (message : Bytes) → H.B + message.length < H.max → Bytes) : Prop where
  Hash : ∀ X h, ∃ Y ∈ F.Hash X, Y.toList = H X h
  KDF : ∀ ikm salt info L h, F.KDF ikm salt info L = some (KDF ikm salt info L h)
  MAC : ∀ key message h, F.MAC key message = some (MAC key message h)

abbrev shared (S : Ciphersuite) (A B : Bytes) (aad : AAD) (w : GF S.G.p) : Shared (setting S.G) :=
  ⟨pair S.M S.N, pair A B, aad, w⟩

/-- The processes behave as the parties of `S`, whatever arrives. -/
def Agrees (S : Ciphersuite)
    (party : Bytes → Bytes → AAD → GF S.G.p → Role → GF S.G.p → Process Bytes Abort (Vector Byte (S.Hash.L / 2))) : Prop :=
  ∀ A B aad w x h arriving, seen ((party A B aad w .A x).run arriving) = (S.partyA A B aad w x h).on arriving ∧
    seen ((party A B aad w .B x).run arriving) = (S.partyB A B aad w x h).on arriving

namespace Agree
variable (A B : Bytes) (aad : AAD) (w x : GF S.G.p)

theorem share : (shared S A B aad w).share .A x = S.pA w x ∧ (shared S A B aad w).share .B x = S.pB w x := ⟨rfl, rfl⟩

theorem K (h : S.G.IsGroup φ) {M N} (hM : φ M = S.M) (hN : φ N = S.N) (X) :
    (shared S A B aad w).K .A x (φ X) = S.KA w x (φ X) ∧ (shared S A B aad w).K .B x (φ X) = S.KB w x (φ X) := by
  simp only [Shared.K, Ciphersuite.KA, Ciphersuite.KB, Role.peer, pair, ← hM, ← hN, h.mul, h.sub, smul_smul]
  constructor <;> rw [mul_comm] <;> rfl

theorem TT (prime : S.G.p.Prime) (share K h) :
    (shared S A B aad w).TT share K = some (S.TT A B (share .A) (share .B) K w h) := by
  have := S.sizes; have := S.G.length_encode
  rw [Shared.TT, scalar _ prime, framed, if_yes (by simp [pair]; grind)]
  simp [Ciphersuite.TT, ← len, pair]

variable {F : Primitives (S.Hash.L / 2 + S.Hash.L / 2) S.k} (e : F.Extends S.Hash (@S.KDF) @S.MAC)
include e

theorem keys (TT h) : (shared S A B aad w).keys F TT = some ((S.secrets TT h).1,
    pair (S.confirmationKeys (S.secrets TT h).2 aad).1 (S.confirmationKeys (S.secrets TT h).2 aad).2) := by
  have cast {a b} (e : a = b) {ikm salt info h h'} : (S.KDF ikm salt info a h).toList = S.KDF ikm salt info b h' := by
    subst e; rfl
  have := S.sizes; have := S.Hash.sizes; have := aad.2
  obtain ⟨Y, (a : _ = _), b⟩ := e.Hash TT h
  simp only [Shared.keys, a, Ciphersuite.secrets, ← halves Y b, Option.bind_eq_bind, Option.bind_some]
  have t : Rfc9382.Takes S.Hash (Rfc9382Second.halves Y .B) [] (ascii "ConfirmationKeys" ++ aad) (S.k + S.k) := by
    simp [Rfc9382.Takes, ascii]; omega
  rw [e.KDF _ _ _ _ t, Ciphersuite.confirmationKeys, ← halves _ (cast (h := t) (two_mul _).symm)]
  congr 2

theorem secrets (h : S.G.IsGroup φ) {M N} (hM : φ M = S.M) (hN : φ N = S.N) (short X) :
    (shared S A B aad w).secrets F .A x (φ X) = some (S.results A B aad (S.pA w x) (φ X) (S.KA w x (φ X)) w short) ∧
    (shared S A B aad w).secrets F .B x (φ X) = (some (S.results A B aad (φ X) (S.pB w x) (S.KB w x (φ X)) w short)).map
      fun (Ke, cA, cB) => (Ke, cB, cA) := by
  constructor <;> simp only [Shared.secrets, TT A B aad w h.prime _ _ short, K A B aad w x h hM hN, ↓reduceIte,
    reduceCtorEq, Option.bind_eq_bind, Option.bind_some] <;>
    rw [keys A B aad w e _ (Nat.lt_of_add_left_lt (S.length_TT ..))] <;>
    simp only [Option.bind_some, e.MAC _ _ (S.length_TT ..)] <;> rfl

theorem party (h : S.G.IsGroup φ) {M N} (hM : φ M = S.M) (hN : φ N = S.N) :
    Agrees S fun A B aad w => (shared S A B aad w).party F := by
  intro A B aad w x short arriving
  rw [S.partyA_on, S.partyB_on]
  simp only [Shared.party]; steps
  obtain _ | ⟨m, arriving⟩ := arriving; · exact ⟨rfl, rfl⟩
  simp only [run, List.head?_cons, Option.bind_some, List.tail_cons]
  cases d : S.G.decode m with
  | none => exact ⟨rfl, rfl⟩
  | some X =>
    obtain ⟨X, rfl⟩ := ((h.decode ..).1 d).1
    steps
    simp only [secrets A B aad w x e h hM hN short, Option.map_some]; steps
    obtain _ | ⟨c, arriving⟩ := arriving; · exact ⟨rfl, rfl⟩
    simp only [run, List.head?_cons, Option.some.injEq]
    constructor <;> split <;> rfl

omit e

theorem perUser {α : Type} (f : Bytes → Option α) (g : SHA) (m k) (A B h) :
    perUser f (Rfc9382Second.primitives g m k) (pair A B) =
      pair (Rfc9382.perUserM f g.H A B h) (Rfc9382.perUserN f g.H A B h) := by
  funext r
  simp only [Rfc9382Second.perUser, framed, primitives, Sec1.hash, Option.bind_eq_bind]
  rw [if_yes (by simp [pair]; omega), Option.bind_some, dif_yes (by cases r <;> simp [pair, ascii, Role.letter] <;> omega)]
  cases r <;> simp [pair, Rfc9382.perUserM, Rfc9382.perUserN, ← len, Role.letter, ascii] <;> rfl

theorem symmetric {α : Type} (f : Bytes → Option α) (g : SHA) (m k r h) :
    symmetric f (Rfc9382Second.primitives g m k) r = Rfc9382.symmetricM f g.H h := by
  simp only [Rfc9382Second.symmetric, primitives, Sec1.hash, Option.bind_eq_bind]
  rw [dif_yes (by simpa [ascii])]; rfl

theorem sec1 {K : Fq} (D : Domain K) : sec1 D = setting (Rfc9382.weierstrass D false) := rfl

private theorem twisted {q n} [NeZero q] (E : Edwards (GF q)) (P l h) [NeZero l] (encode : _ → Vector Byte n) (decode) :
    (⟨l, h, P, (encode ·), ofLength n decode⟩ : Setting (Twisted E)) =
      setting (Rfc9382.edwards E P l h encode decode) := rfl

theorem ed25519 : ed25519 = setting Rfc9382.edwards25519 := twisted ..
theorem ed448 : ed448 = setting Rfc9382.edwards448 := twisted ..

open Rfc9382 in
theorem printed : (fun r => bytesBE (Group.P256.printed r)) = pair P256.M P256.N ∧
    (fun r => bytesBE (Group.P384.printed r)) = pair P384.M P384.N ∧
    (fun r => bytesBE (Group.P521.printed r)) = pair P521.M P521.N ∧
    (fun r => bytesBE (Group.edwards25519.printed r)) = pair edwards25519.M edwards25519.N ∧
    (fun r => bytesBE (Group.edwards448.printed r)) = pair edwards448.M edwards448.N := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> funext r <;> cases r <;> decide +kernel

open Rfc9382 in
theorem name : [Group.P256, .P384, .P521, .edwards25519, .edwards448].map Group.name =
    [P256.name, P384.name, P521.name, edwards25519.name, edwards448.name] := rfl

theorem seed (g : Group) : g.seed = pair (Rfc9382.seedM g.name) (Rfc9382.seedN g.name) := by
  funext r; cases r <;> simp [Group.seed, pair, Rfc9382.seedM, Rfc9382.seedN, Role.letter, ascii]

open Rfc9382 in
theorem element : Group.P256.element = pair P256.points.M P256.points.N ∧
    Group.P384.element = pair P384.points.M P384.points.N ∧ Group.P521.element = pair P521.points.M P521.points.N ∧
    Group.edwards25519.element = pair edwards25519.points.M edwards25519.points.N ∧
    Group.edwards448.element = pair edwards448.points.M edwards448.points.N := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> funext r <;> cases r <;>
    exact @of_decide_eq_true _ ((inferInstance : DecidableEq (Group.Element _)) _ _) (by decide +kernel)

theorem HKDF (H : Hash) (ikm salt info L h) : HKDF H ikm salt info L = some (Rfc9382.HKDF H ikm salt info L h) :=
  dif_yes ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩ ..

theorem primitives (f : SHA) (k) (hk : k < f.H.max) :
    (primitives f .HMAC k).Extends f.H (@Rfc9382.HKDF _)
      (fun key message h => Rfc2104.HMAC f.H key message ⟨by simpa, h⟩) ∧
    (primitives f .CMAC k).Extends f.H (@Rfc9382.HKDF _) fun key message _ => Rfc9382.CMAC_AES_128 key message :=
  have hash (m X h) : ∃ Y ∈ (Rfc9382Second.primitives f m k).Hash X, Y.toList = f.H X h :=
    ⟨_, congrArg (Option.map _) (dif_yes h ..), rfl⟩
  ⟨⟨hash _, HKDF _, fun _ _ _ => dif_yes _ ..⟩, hash _, HKDF _, fun _ _ _ => rfl⟩

end Agree

/-- The parties of a ciphersuite. -/
def row (g : Group) (f : SHA) (m : MAC) (A B : Bytes) (aad : AAD) (w : Fin g.setting.p) :=
  (⟨g.element, pair A B, aad, w⟩ : Shared g.setting).party (suite f m)

attribute [local irreducible] Rfc8032.Ed25519.encode Rfc8032.Ed448.encode Rfc2104.HMAC Rfc9382.CMAC_AES_128 in
open Rfc9382 in
theorem Agree.table1 : Agrees P256_SHA256_HKDF_HMAC (row .P256 .SHA256 .HMAC) ∧
    Agrees P256_SHA512_HKDF_HMAC (row .P256 .SHA512 .HMAC) ∧ Agrees P384_SHA256_HKDF_HMAC (row .P384 .SHA256 .HMAC) ∧
    Agrees P384_SHA512_HKDF_HMAC (row .P384 .SHA512 .HMAC) ∧ Agrees P521_SHA512_HKDF_HMAC (row .P521 .SHA512 .HMAC) ∧
    Agrees edwards25519_SHA256_HKDF_HMAC (row .edwards25519 .SHA256 .HMAC) ∧
    Agrees edwards448_SHA512_HKDF_HMAC (row .edwards448 .SHA512 .HMAC) ∧
    Agrees P256_SHA256_HKDF_CMAC (row .P256 .SHA256 .CMAC) ∧ Agrees P256_SHA512_HKDF_CMAC (row .P256 .SHA512 .CMAC) := by
  have one {S : Ciphersuite} (v : Points.Valid ⟨S.G, S.M, S.N⟩) {F} (e : Primitives.Extends F S.Hash (@S.KDF) @S.MAC) :
      Agrees S fun A B aad w => (shared S A B aad w).party F :=
    let ⟨_, _, _, g, _, _, _, hM, hN, _⟩ := v
    party e g hM hN
  have short := primitives .SHA256 16 (by decide)
  have long := primitives .SHA512 32 (by decide)
  unfold row
  simp only [element]
  exact ⟨one P256.valid short.1, one P256.valid long.1, one P384.valid short.1, one P384.valid long.1,
    one P521.valid long.1, one edwards25519.valid short.1, one edwards448.valid long.1, one P256.valid short.2,
    one P256.valid long.2⟩

/-! ## Point generation -/

namespace Agree

theorem hashBlock (seed h i) : hashBlock seed h i = Rfc9382.later (Fips180.SHA256.bytes seed h) i := by
  rw [hashBlock_eq]
  generalize Fips180.SHA256.bytes seed h = X
  induction i generalizing X with
  | zero => rw [Rfc9382.later]; rfl
  | succ i ih => rw [Function.iterate_succ_apply, Rfc9382.later, ih]

theorem blocks (X i n j) (h : j < 32 * n) :
    (Rfc9382.blocks (Rfc9382.later X i) n)[j] = (Rfc9382.later X (i + j / 32))[j % 32] := by
  have step (X i) : Rfc9382.later X (i + 1) = Fips180.SHA256.bytes (Rfc9382.later X i) (by simp) := by
    induction i generalizing X with
    | zero => simp only [Rfc9382.later]
    | succ i ih => rw [Rfc9382.later, ih, ← Rfc9382.later]
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    rw [Rfc9382.blocks, ← step, Vector.getElem_cast, Vector.getElem_append]
    split
    · simp [Nat.div_eq_of_lt, Nat.mod_eq_of_lt, *]
    · rw [ih]; congr 1 <;> [congr 1; skip] <;> omega

open Rfc9382 in
theorem format : (∀ s, s.mapIdx Group.P256.format = formatWeierstrass (n := 32) s) ∧
    (∀ s, s.mapIdx Group.P384.format = formatWeierstrass (n := 48) s) ∧
    (∀ s, s.mapIdx Group.P521.format = formatWeierstrass (n := 66) s) ∧
    (∀ s : Vector Byte 32, s.mapIdx Group.edwards25519.format = s) ∧
    (∀ s, s.mapIdx Group.edwards448.format = formatEdwards448 s) := by
  have sign : ∀ b : Byte, .ofNat 8 (2 + b.toNat % 2) = b &&& 0x01 ||| 0x02 := by decide
  have top : ∀ b : Byte, .ofNat 8 (b.toNat / 128 * 128) = b &&& 0x80 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro s <;> ext1 j <;>
    simp only [Vector.getElem_mapIdx, Group.format, formatWeierstrass, formatEdwards448, Vector.getElem_set, sign, top] <;>
    grind

/-- The first text also refuses the second encoding of a point that is its own negative, which has order 2. -/
theorem suitable_sec1 {K : Fq} [K.Valid] (D : Domain K) [h : D.Valid] (X : Bytes) (size : X.length = Sec1.mlen K + 1) :
    ((Sec1.octetsToPoint D.toCurve X).any fun Y => Y ≠ none ∧ D.mul D.n Y = none) =
      ((Rfc9382.weierstrass D true).decode X).any (Rfc9382.weierstrass D true).hasOrderP := by
  change _ = ((Sec1.octetsToPoint D.toCurve X).filter _).any fun Y => Y ≠ none ∧ D.mul D.n Y = none
  cases e : Sec1.octetsToPoint D.toCurve X with
  | none => rfl
  | some Y =>
    obtain ⟨on, rfl | rfl | ⟨x, y, rfl, n, -⟩⟩ := (Sec1.octetsToPoint_eq_some_iff _).1 e
    · simp
    · have := Sec1.mlen_pos (K := K)
      cases Y <;> simp [Sec1.pointToOctets] at size <;> omega
    · have : D.mul D.n (some (x, y)) ≠ none := fun c => by
        have := Fact.mk h.prime
        let P : D.Point := ⟨_, on⟩
        have a : D.n • P = 0 := Curve.Point.val_eq_none.1 ((Curve.Point.val_nsmul ..).trans c)
        have b : 2 • P = 0 := by
          rw [two_nsmul, add_eq_zero_iff_neg_eq]; exact Subtype.ext ((Curve.Point.val_neg _).trans n)
        have := addOrderOf_eq_prime a (mt Curve.Point.val_eq_none.2 nofun) ▸ addOrderOf_dvd_of_nsmul_eq_zero b
        exact absurd (Nat.le_of_dvd two_pos this) h.two_lt.not_ge
      simp [Option.filter_some, apply_ite (Option.any _), this]

open Rfc9382 in
theorem generate (seed h) : Group.P256.generate seed h = generate (P256 true) formatWeierstrass seed h ∧
    Group.P384.generate seed h = generate (P384 true) formatWeierstrass seed h ∧
    Group.P521.generate seed h = generate (P521 true) formatWeierstrass seed h ∧
    Group.edwards25519.generate seed h = generate edwards25519 id seed h ∧
    Group.edwards448.generate seed h = generate edwards448 formatEdwards448 seed h := by
  have general (g : Group) (G : Rfc9382.Group) (format) (e : ∀ s : Vector Byte g.size, s.mapIdx g.format = format s)
      (e' : ∀ s, g.suitable s = (G.decode s).any G.hasOrderP) : g.generate seed h = Rfc9382.generate G format seed h := by
    have same (i) : candidate format (later (Fips180.SHA256.bytes seed h) i) = g.candidate seed h i := by
      rw [candidate, ← e]; ext1 j hj
      simp [Group.getElem_candidate, hashBlock, blocks]
    ext X
    simp only [Group.generate_iff, Rfc9382.generate, search_eq_some, same, ← e', IsLeast, lowerBounds, Set.mem_ofPred_eq]
    exact exists_congr fun i => ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨c, c ▸ a, fun j hj d => hj.not_ge (b d)⟩,
      fun ⟨a, b, c⟩ => ⟨⟨a ▸ b, fun j d => not_lt.1 (c j · d)⟩, a⟩⟩
  have whole {n} (s : Vector Byte n) (h) : first n s.toList h = s := by ext1; simp
  exact ⟨general _ _ _ format.1 fun s => suitable_sec1 _ _ (by simp; decide +kernel),
    general _ _ _ format.2.1 fun s => suitable_sec1 _ _ (by simp; decide +kernel),
    general _ _ _ format.2.2.1 fun s => suitable_sec1 _ _ (by simp; decide +kernel),
    general _ _ _ format.2.2.2.1 fun s => by
      simp only [edwards25519, edwards, Vector.length_toList, ↓reduceDIte, whole]; rfl,
    general _ _ _ format.2.2.2.2 fun s => by
      simp only [edwards448, edwards, Vector.length_toList, ↓reduceDIte, whole]; rfl⟩

end Agree
end Standards.Rfc9382Second
