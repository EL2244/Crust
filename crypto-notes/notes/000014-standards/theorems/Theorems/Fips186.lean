import Theorems.Fips186.Ecdsa
import Theorems.Fips186.Eddsa
import Theorems.Fips186.Methods
import Theorems.Fips186.Rabin
import Theorems.Fips186.Random
import Theorems.Fips186.Requirements
import Theorems.Fips186.Rounds
import Theorems.Fips186.Rsa
import Theorems.Fips186.Tables
import Theorems.Sp800186.Curves

/-!
# FIPS 186-5 beside the documents that define the same schemes

| Document | Agreement | Differences in FIPS 186-5 |
|---|---|---|
| SEC 1, 4.1 | `ECDSA.sign_eq_Sec1`, `ECDSA.verify_eq_Sec1`, `keyPairRejection_eq_some`, `randomNumber_eq` | Messages are bit strings, and XOFs may hash them. `len(n)` is at least 224. There are no further criteria on `r`, no verification with the private key and no recovery of the public key. A number out of range is an error in A.4.2, where SEC 1, 3.10.3, draws again. The signer compares `hashlen` with `len(n)`, which matters for `n = 2` only (`ECDSA.e_eq`). |
| RFC 6979 | `ECDSA.sign_eq_Rfc6979`, `secretDeterministic_eq`, `ECDSA.signDeterministic_Rfc6979` | If `r` or `s` is 0 the output is failure, where the RFC takes the next `k`. A hash value whose leftmost bits are `n` enters the seed unreduced. `Example.deterministic` shows both. DSA and the variants of 3.6 are absent. |
| RFC 8017 | `KeyPair.rfc8017`, `RSASSA_PSS_VERIFY_iff`, `recoveredHash_afterPadding` | Two primes of equal length, an even `nlen` from 2048 on, `2^16 < e < 2^256` and the other criteria of A.1.1. The salt is no longer than the hash value. SHAKE128 and SHAKE256 may serve as hash and as mask generation function. Rules for a verifier that decodes, of which the first way leaves the padding unread (`recoveredHash_rightmost`). |
| RFC 8032, 5 | `EdDSA.sign_Ed25519`, `EdDSA.verify_Ed25519` and so on | Ed25519ctx is absent. The signer takes `Q` as an input, and the agreement is for the `Q` that belongs to `d`. The verifier's `Q` is to be valid for the domain parameters, which no step checks beyond decoding. |

The examples below show that the procedures succeed on some inputs.
-/
namespace Standards.Fips186.Example

/-- A function with the shape of a hash function, and a curve with 13 points. -/
def toy : HashFunction := { B := 8, L := 1, Hash M _ := bitsMsb (.ofNat 8 (natOfBitsMsb M ^ 3 % 251)) }
instance : Takes toy 16 := ⟨by decide⟩

def small : Domain (.prime 11) := { a := 1, b := 6, G := (2, 7), n := 13, h := 1 }

/-- B.6, B.10. -/
theorem provable : (ST_Random_Prime toy 33 81#16).map (·.1.val) = some 4675962437 ∧
    Provable_Prime_Construction.construct toy 24 3 4 0#16 3 = some (13177691, 5, 11, 12#16) := by
  decide +kernel

/-- B.9. -/
theorem probable : probablePrimeFactor ⟨5, by decide⟩ ⟨7, by decide⟩ 32 3 (some ⟨3, by decide⟩)
    (fun _ => ⟨⟨50000, by decide +kernel⟩, fun _ => (some <| trialDivision ·)⟩) = some (some (50651, 50000)) := by
  unfold probablePrimeFactor probablePrimeFactor.search; decide +kernel

/-- 6.4.1, 11: the first `k` gives `s = 0`. -/
theorem random : ECDSA.sign small toy [0, 0, 0, 0, 0, 1, 0, 1] ⟨3, by decide⟩
    (fun i => if i = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩) (by decide) = some (some (5, 11)) := by
  unfold ECDSA.sign ECDSA.sign.repeat ECDSA.sign.repeat; decide +kernel

open Rfc6979 in
private theorem generate_eq_some {q : ℕ} {H : Standards.Hash} {S} {X : Bytes} {h : H.B + H.L + 1 + X.length < H.max} (k : Range q) (i : ℕ)
    (e : Rfc6979.candidate H q (later H q (by omega) (seed H X h) i) = k ∧ S k ∧
      ∀ j < i, ¬Rfc6979.Accepts S (Rfc6979.candidate H q (later H q (by omega) (seed H X h) j))) : generate H S X h = some k :=
  (search_eq_some ..).2 ⟨i, e⟩

/-- 6.3.2: the two differences from RFC 6979. -/
theorem deterministic :
    let fips (d) (m : Byte) := ECDSA.signDeterministic small toy (bitsOfBytesMsb [m]) d (by simp [toy]; decide)
    let rfc (d) (m : Byte) := (Rfc6979.signDeterministic toy.bytes (ECDSA.rfc6979 small).r d [m]
      (by simp [toy]; decide)).map (Prod.map GF.val GF.val)
    (fips ⟨1, by decide⟩ 7 = some none ∧ rfc ⟨1, by decide⟩ 7 = some (2, 7)) ∧
    (fips ⟨3, by decide⟩ 6 = some (some (10, 1)) ∧ rfc ⟨3, by decide⟩ 6 = some (8, 5)) := by
  have f (d m k i h hd h') e := (secretDeterministic_eq_generate toy (n := 13) d (toy.Hash (bitsOfBytesMsb [m]) h) (by decide) hd h').trans
    (generate_eq_some k i e)
  have f₁ := f ⟨1, by decide⟩ 7 ⟨10, by decide⟩ 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  have f₂ := f ⟨3, by decide⟩ 6 ⟨4, by decide⟩ 0 (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  have g₁ : Rfc6979.k toy.bytes (ECDSA.rfc6979 small).r ⟨1, by decide⟩ [7] (by decide) = some ⟨1, by decide⟩ :=
    generate_eq_some (h := by decide +kernel) _ 2 (by decide +kernel)
  have g₂ : Rfc6979.k toy.bytes (ECDSA.rfc6979 small).r ⟨3, by decide⟩ [6] (by decide) = some ⟨10, by decide⟩ :=
    generate_eq_some (h := by decide +kernel) _ 0 (by decide +kernel)
  simp only [ECDSA.signDeterministic, Rfc6979.signDeterministic, g₁, g₂]
  exact ⟨⟨(congrArg (· >>= _) f₁).trans (by decide +kernel), by decide +kernel⟩,
    (congrArg (· >>= _) f₂).trans (by decide +kernel), by decide +kernel⟩

/-- 6.1: the recommended curves meet the hypotheses of the theorems on ECDSA. -/
theorem valid : Sp800186.P256.Valid ∧ len Sp800186.P256.n = 256 := ⟨inferInstance, by decide +kernel⟩

/-- 6.1: the examples on `small` meet the hypotheses of the theorems on ECDSA. -/
theorem small_valid : ∃ _ : (Fq.prime 11).Valid, small.Valid :=
  have : GF.OddPrime 11 := ⟨by norm_num, by norm_num⟩
  have : small.toCurve.Smooth := ⟨by decide +kernel⟩
  have : Fact small.n.Prime := ⟨by decide⟩
  ⟨inferInstance, by decide +kernel, by decide, by decide, addOrderOf_eq_prime
    (Curve.Point.val_eq_none.1 ((Curve.Point.val_nsmul ..).trans (by decide +kernel)))
    (mt Curve.Point.val_eq_none.2 nofun), (Curve.card_eq _).trans (by decide +kernel)⟩

/-- A.1.6: the search from 15 ends at 17. -/
theorem longer : (Search.mk (bitlen := 4) ⟨⟨15, by decide⟩, by decide⟩ fun _ => (some <| trialDivision ·)).prime =
    some ⟨17, by decide⟩ := by
  unfold Search.prime firstPrime firstPrime; decide +kernel

end Standards.Fips186.Example
