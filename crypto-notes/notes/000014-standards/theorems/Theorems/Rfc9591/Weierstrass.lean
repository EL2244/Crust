import Theorems.Rfc9591.Edwards
import Theorems.Sec1.Conversions
import Theorems.Sec1.Schemes
import Theorems.Sp800186.Curves

/-! RFC 9591, 6.4 and 6.5: the groups are as 3.1 asks. -/
namespace Standards.Rfc9591
open Sec1 Curve.Point

section
variable {p : ℕ} [NeZero p] [GF.OddPrime p] (T : Domain (.prime p)) [v : T.Valid]

private theorem kill (one : T.h = 1) (P : T.Point) : T.n • P = 0 := by
  have := card_nsmul_eq_zero' (x := P)
  rwa [v.card, one, one_mul] at this

theorem weierstrassGroup_lawful (one : T.h = 1) (h) :
    (weierstrassGroup T T.n h).Lawful fun A k => A = (weierstrassGroup T T.n h).ScalarBaseMult k := by
  have : GF.OddPrime (weierstrassGroup T T.n h).Order := inferInstanceAs (GF.OddPrime T.n)
  have := Fact.mk v.prime
  let encode (P : T.Point) : Vector Byte 33 := ((weierstrassGroup T T.n h).SerializeElement P.1).getD (.replicate 33 0)
  have compressed {P : T.Point} (n : P ≠ 0) {buf : Vector Byte 33} :
      encode P = buf ↔ buf.toList = pointToOctets true P.1 := by
    obtain ⟨_ | A, hA⟩ := P
    · exact absurd (val_eq_none.1 rfl) n
    · have := length_pointToOctets true (some A)
      simp [encode, weierstrassGroup, ← Vector.toList_inj, first, Vector.toList, List.take_of_length_le, this, h, eq_comm]
  refine Group.lawful_of_points (A := T.Point) Subtype.val Subtype.val_injective T.addOrderOf_base v.card
    (one ▸ v.prime.not_dvd_one) val_zero.symm rfl (fun P Q => (val_add P Q).symm) (fun P => (val_neg P).symm)
    (fun P k => (val_nsmul k.val P).symm) (fun (X Y : Point (.prime p)) => decide_eq_true_iff (p := X = Y)) encode
    (fun P buf => ?_) (fun P hP Q hQ e => ?_) (fun (buf : Vector Byte 33) (X : Point (.prime p)) => ?_) fun buf s => ?_
  · obtain ⟨_ | A, hA⟩ := P
    · exact iff_of_false nofun fun e => e.1 (val_eq_none.1 rfl)
    · exact ⟨fun e => ⟨mt val_eq_none.2 nofun, Option.some.inj e⟩, fun e => congrArg some e.2⟩
  · exact Subtype.ext (Option.some.inj ((octetsToPoint_pointToOctets _ true P.2).symm.trans (by
      rw [← (compressed hP).1 e, (compressed hQ).1 rfl, octetsToPoint_pointToOctets _ true Q.2])))
  · change ((octetsToPoint T.toCurve buf.toList).bind fun A =>
      Option.bind (guard (validatePublicKey T A.val)) fun _ => some A) = some X ↔
      ∃ P : T.Point, X = P.1 ∧ T.n • P = 0 ∧ P ≠ 0 ∧ encode P = buf
    simp only [Option.bind_eq_some_iff, Option.guard_eq_some', Option.some.injEq, exists_const, validatePublicKey_eq,
      Sp800186.fullValidation_iff]
    constructor
    · rintro ⟨_, e, ⟨P, o, eP⟩, rfl⟩
      obtain rfl := Point.val_injective eP
      have n : P ≠ 0 := by rintro rfl; have := v.two_lt; simp at o; omega
      refine ⟨P, rfl, kill T one P, n, (compressed n).2 ?_⟩
      obtain ⟨-, e | e | ⟨x, y, -, e, -⟩⟩ := (octetsToPoint_eq_some_iff _).1 e
      · exact e
      · have := length_pointToOctets false P.1
        simp [← e, mt val_eq_none.1 n, h] at this
      · have two : 2 • P = 0 := by rw [two_nsmul, add_eq_zero_iff_neg_eq]; exact Subtype.ext ((val_neg P).trans e)
        have := Nat.le_of_dvd two_pos (o ▸ addOrderOf_dvd_of_nsmul_eq_zero two)
        have := v.two_lt; omega
    · rintro ⟨P, rfl, o, n, e⟩
      exact ⟨_, (compressed n).1 e ▸ octetsToPoint_pointToOctets _ true P.2, ⟨P, addOrderOf_eq_prime o n, rfl⟩, rfl⟩
  · refine (octetsToElement_eq_some_iff (K := .prime T.n)).trans ?_
    exact ⟨fun e => (congrArg (Vector.cast h.2) e).trans rfl, fun e => by subst e; rfl⟩

/-- The check of the order can be left out. -/
theorem validation_of_order (one : T.h = 1) (Q) : validatePublicKey T Q = partiallyValidatePublicKey T Q := by
  have := Fact.mk v.prime
  rw [Bool.eq_iff_iff, validatePublicKey_eq, partiallyValidatePublicKey_eq, Sp800186.fullValidation_iff,
    Sp800186.partialValidation_iff]
  constructor
  · rintro ⟨⟨_ | A, hA⟩, o, rfl⟩
    · rw [val_eq_none.1 (rfl : (⟨none, hA⟩ : T.Point).1 = none)] at o; have := v.two_lt; simp at o; omega
    · exact ⟨A, hA, rfl⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨⟨_, hA⟩, addOrderOf_eq_prime (kill T one _) (mt val_eq_none.2 nofun), rfl⟩

end

theorem P256.Order_eq : P256.Order = Sp800186.P256.n ∧ Sp800186.P256.h = 1 := by decide +kernel
theorem secp256k1.Order_eq : secp256k1.Order = Sp800186.secp256k1.n ∧ Sp800186.secp256k1.h = 1 := by decide +kernel

instance : GF.OddPrime P256.suite.Order := inferInstanceAs (GF.OddPrime Sp800186.P256.n)
instance : GF.OddPrime secp256k1.suite.Order := inferInstanceAs (GF.OddPrime Sp800186.secp256k1.n)

theorem P256.lawful : P256.suite.Lawful fun A k => A = P256.suite.ScalarBaseMult k :=
  weierstrassGroup_lawful Sp800186.P256 rfl (by decide +kernel)
theorem secp256k1.lawful : secp256k1.suite.Lawful fun A k => A = secp256k1.suite.ScalarBaseMult k :=
  weierstrassGroup_lawful Sp800186.secp256k1 rfl (by decide +kernel)

end Standards.Rfc9591
