import Theorems.Rfc9383
import Theorems.Rfc9382Second.Agree
import Theorems.Rfc9383Second.Mathematics

/-! The two texts of RFC 9383 agree. Names without a prefix are those of the second text. -/
namespace Standards.Rfc9383Second
open Rfc9382Second Rfc9382Second.Process
open Rfc9383 (Ciphersuite)
open Rfc8032 (ascii)
set_option exponentiation.threshold 448

instance {G : Rfc9382.Group} : Zero G := ⟨G.I⟩

abbrev shared (S : Ciphersuite) (context : Option Bytes) (P V : Bytes) (w0 : GF S.G.p) : Shared (setting S.G) :=
  ⟨context, pair P V, pair S.M S.N, w0⟩

/-- The processes behave as the parties of `S`, whatever arrives, for every record in the group. -/
def Agrees (S : Ciphersuite)
    (prover : Bytes → Bytes → Bytes → (w0 w1 x : GF S.G.p) → Process Bytes Abort (Vector Byte S.Hash.L))
    (verifier : Bytes → Bytes → Bytes → GF S.G.p → S.G → GF S.G.p → Process Bytes Abort (Vector Byte S.Hash.L)) : Prop :=
  ∀ C P V w0 w1 x h arriving,
    seen ((prover C P V w0 w1 x).run arriving) = (Rfc9383.A.Prover S C P V w0 w1 x h).on arriving ∧
    ∀ L, S.G.decode (S.G.encode L) = some L →
      seen ((verifier C P V w0 L x).run arriving) = (Rfc9383.A.Verifier S C P V w0 L x h).on arriving

namespace Agree

theorem scrypt : scrypt = Rfc9383.scryptParameters := rfl
theorem leastOutput : leastOutput = Rfc9383.minimumLength := rfl

/-- The first text takes outputs of an even number of bytes. -/
theorem register (G : Rfc9382.Group) {n} (PBKDF : Bytes → Vector Byte (2 * n)) (pw P V h h') :
    register (setting G) (fun X => some (PBKDF X)) pw (pair P V) h' = some (Rfc9383.derive G PBKDF pw P V h h') := by
  have cast {m} (e : m = n + n) (X : Vector Byte m) (h h') : scalars (setting G) X h = scalars _ (X.cast e) h' := by
    subst e; rfl
  simp only [Rfc9383Second.register, framed, Option.bind_eq_bind]
  rw [if_yes (by simp [pair]; omega), Option.bind_some, Option.bind_some, cast (two_mul n) _ _ (by rwa [← two_mul]),
    ← halves_append (Vector.cast ..), scalars_append]
  simp only [Rfc9383.derive, ← Agree.len]
  rw [← Agree.halves (Vector.cast (two_mul n) _) (Vector.toList_cast _)]
  simp [pair]; rfl

variable {S : Ciphersuite} {Γ : Type} [AddCommGroup Γ] {φ : Γ → S.G} (C : Option Bytes) (P V : Bytes) (w0 w1 x : GF S.G.p)

theorem L : L (setting S.G) w1 = S.L w1 := rfl

theorem share : (shared S C P V w0).share Prover x = S.shareP w0 x ∧
    (shared S C P V w0).share Verifier x = S.shareV w0 x := ⟨rfl, rfl⟩

theorem accept (G : Rfc9382.Group) (m) : accept (setting G) m = (G.decode m).filter (!Rfc9383.not_in_subgroup ·) := by
  simp [Rfc9383Second.accept, Rfc9383.not_in_subgroup]; rfl

theorem values (h : S.G.IsGroup φ) {M N} (hM : φ M = S.M) (hN : φ N = S.N) (X L) :
    (shared S C P V w0).proverValues w1 x (φ X) = (S.proverZ w0 x (φ X), S.proverV w0 w1 (φ X)) ∧
    (shared S C P V w0).verifierValues (φ L) x (φ X) = (S.verifierZ w0 x (φ X), S.verifierV x (φ L)) := by
  simp only [Shared.proverValues, Shared.verifierValues, Shared.unmasked, Ciphersuite.proverZ, Ciphersuite.proverV,
    Ciphersuite.verifierZ, Ciphersuite.verifierV, pair, ← hM, ← hN, h.mul, h.sub, smul_smul, mul_comm S.G.h]
  exact ⟨rfl, rfl⟩

theorem TT (prime : S.G.p.Prime) (X Y Z W h) :
    (shared S C P V w0).TT X Y (Z, W) = some (S.TT C P V X Y Z W w0 h) := by
  have := S.sizes
  have short (X) : (S.G.encode X).length < 18446744073709551616 := by have := S.G.length_encode X; omega
  rw [Shared.TT, Agree.scalar _ prime, framed, if_yes (by cases C <;> simp [pair, short] at h ⊢ <;> omega)]
  unfold Ciphersuite.TT
  cases C <;> simp [← Agree.len, pair]

variable {F : Primitives S.Hash.L S.k} (e : F.Extends S.Hash (fun ikm salt => @S.KDF salt ikm) @S.MAC)
include e

theorem keys (TT h) : keys F TT =
    some (pair (S.K_confirm (S.K_main TT h)).1 (S.K_confirm (S.K_main TT h)).2, S.K_shared (S.K_main TT h)) := by
  have cast {a b} (e : a = b) {ikm salt info h h'} : (S.KDF ikm salt info a h).toList = S.KDF ikm salt info b h' := by
    subst e; rfl
  have := S.sizes; have := S.Hash.sizes
  obtain ⟨Y, (a : _ = _), b⟩ := e.Hash TT h
  obtain rfl : Y = S.K_main TT h := Vector.toList_inj.1 b
  have t : Rfc9382.Takes S.Hash (S.K_main TT h) [] (ascii "ConfirmationKeys") (S.k + S.k) := by
    simp [Rfc9382.Takes, ascii]; omega
  simp only [Rfc9383Second.keys, a, Option.bind_eq_bind, Option.bind_some]
  rw [e.KDF _ _ _ _ t, e.KDF _ _ _ _ (by simp [Rfc9382.Takes, ascii]; omega), Ciphersuite.K_confirm,
    ← Agree.halves _ (cast (h := t) (two_mul _).symm)]
  congr 2

theorem secrets (prime : S.G.p.Prime) (C X Y Z W short) : (shared S (some C) P V w0).secrets F X Y (Z, W) =
    (some (Rfc9383.A.results S C P V X Y Z W w0 short)).map fun (K, cP, cV) => (cP, cV, K) := by
  have := S.sizes; have := S.G.length_encode X; have := S.G.length_encode Y
  simp only [Shared.secrets, TT (some C) P V w0 prime _ _ _ _ short, Option.bind_eq_bind, Option.bind_some]
  rw [keys e _ (Rfc9383.A.ComputeTranscript_eq .. ▸ Rfc9383.A.length_ComputeTranscript ..), Option.bind_some,
    e.MAC _ _ (by omega), e.MAC _ _ (by omega)]
  simp only [Rfc9383.A.results, Ciphersuite.confirmP, Ciphersuite.confirmV, pair, Option.bind_some, Option.map_some]
  rfl

theorem parties (h : S.G.IsGroup φ) {M N} (hM : φ M = S.M) (hN : φ N = S.N) :
    Agrees S (fun C P V w0 => (shared S (some C) P V w0).prover F)
      fun C P V w0 => (shared S (some C) P V w0).verifier F := by
  intro C P V w0 w1 x short arriving
  refine ⟨?_, fun L hL => ?_⟩
  on_goal 2 => obtain ⟨L, rfl⟩ := ((h.decode ..).1 hL).1
  all_goals
    simp only [Rfc9383.A.Prover_on, Rfc9383.A.Verifier_on, Shared.prover, Shared.verifier]; steps
    obtain _ | ⟨m, arriving⟩ := arriving; · rfl
    simp only [run, List.head?_cons, Option.bind_some, List.tail_cons, accept]
    cases d : (S.G.decode m).filter (!Rfc9383.not_in_subgroup ·); · rfl
    obtain ⟨X, rfl⟩ := ((h.decode ..).1 (Option.filter_eq_some_iff.1 d).1).1
    steps
    first | rw [(values _ P V w0 w1 x h hM hN X 0).1] | rw [(values _ P V w0 w1 x h hM hN X _).2]
    simp only [secrets P V w0 e h.prime C _ _ _ _ short, Option.map_some, share]
    generalize Rfc9383.A.results .. = r
    steps
    obtain _ | ⟨c, arriving⟩ := arriving; · rfl
    simp only [run, List.head?_cons, Option.some.injEq]
    split <;> rfl

end Agree

/-- The parties of a ciphersuite. -/
def prover (g : Group) (f : SHA) (m : MAC) (C P V : Bytes) (w0 : Fin g.setting.p) :=
  (⟨some C, pair P V, g.element, w0⟩ : Shared g.setting).prover (suite f m)
def verifier (g : Group) (f : SHA) (m : MAC) (C P V : Bytes) (w0 : Fin g.setting.p) :=
  (⟨some C, pair P V, g.element, w0⟩ : Shared g.setting).verifier (suite f m)

attribute [local irreducible] Rfc8032.Ed25519.encode Rfc8032.Ed448.encode Rfc2104.HMAC Rfc9382.CMAC_AES_128 in
open Rfc9383 in
theorem Agree.table1 : Agrees P256_SHA256_HKDF_HMAC (prover .P256 .SHA256 .HMAC) (verifier .P256 .SHA256 .HMAC) ∧
    Agrees P256_SHA512_HKDF_HMAC (prover .P256 .SHA512 .HMAC) (verifier .P256 .SHA512 .HMAC) ∧
    Agrees P384_SHA256_HKDF_HMAC (prover .P384 .SHA256 .HMAC) (verifier .P384 .SHA256 .HMAC) ∧
    Agrees P384_SHA512_HKDF_HMAC (prover .P384 .SHA512 .HMAC) (verifier .P384 .SHA512 .HMAC) ∧
    Agrees P521_SHA512_HKDF_HMAC (prover .P521 .SHA512 .HMAC) (verifier .P521 .SHA512 .HMAC) ∧
    Agrees edwards25519_SHA256_HKDF_HMAC (prover .edwards25519 .SHA256 .HMAC) (verifier .edwards25519 .SHA256 .HMAC) ∧
    Agrees edwards448_SHA512_HKDF_HMAC (prover .edwards448 .SHA512 .HMAC) (verifier .edwards448 .SHA512 .HMAC) ∧
    Agrees P256_SHA256_HKDF_CMAC (prover .P256 .SHA256 .CMAC) (verifier .P256 .SHA256 .CMAC) ∧
    Agrees P256_SHA512_HKDF_CMAC (prover .P256 .SHA512 .CMAC) (verifier .P256 .SHA512 .CMAC) := by
  have one {S : Ciphersuite} (v : Rfc9382.Points.Valid ⟨S.G, S.M, S.N⟩) {F}
      (e : Primitives.Extends F S.Hash (fun ikm salt => @S.KDF salt ikm) @S.MAC) :
      Agrees S (fun C P V w0 => (shared S (some C) P V w0).prover F)
        fun C P V w0 => (shared S (some C) P V w0).verifier F :=
    let ⟨_, _, _, g, _, _, _, hM, hN, _⟩ := v
    parties e g hM hN
  have short := Agree.primitives .SHA256 32 (by decide)
  have long := Agree.primitives .SHA512 64 (by decide)
  unfold prover verifier
  simp only [Agree.element]
  open Rfc9382 in
  exact ⟨one P256.valid short.1, one P256.valid long.1, one P384.valid short.1, one P384.valid long.1,
    one P521.valid long.1, one edwards25519.valid short.1, one edwards448.valid long.1, one P256.valid short.2,
    one P256.valid long.2⟩

end Standards.Rfc9383Second
