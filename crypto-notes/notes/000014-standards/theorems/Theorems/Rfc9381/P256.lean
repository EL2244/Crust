import Theorems.Rfc9381.ECVRF
import Theorems.Sec1.Conversions
import Theorems.Sp800186.Curves

/-! Section 5.5, the ciphersuites on P-256. -/
namespace Standards.Rfc9381
open Rfc8017 Sp800186 Sec1

private theorem mlen_P256 : mlen (.prime P256.p) = 32 := by decide +kernel

private theorem neg_ne {P : Point (.prime P256.p)} (h : P256.OnCurve P) (e : Curve.neg P = P) : P = none := by
  have two : 2 • (⟨P, h⟩ : P256.Point) = 0 := by
    rw [two_nsmul, add_eq_zero_iff_eq_neg, Subtype.ext_iff, Curve.Point.val_neg, e]
  have := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero two) (addOrderOf_dvd_natCard _)
  rw [P256.valid.card, show Nat.gcd 2 _ = 1 by decide +kernel, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at this
  exact Curve.Point.val_eq_none.2 this

noncomputable def P256_SHA256.model : P256_SHA256.Model P256.Point where
  val := Subtype.val
  base := P256.base
  injective := Subtype.val_injective
  val_zero := rfl
  val_sub := Curve.Point.val_sub
  val_nsmul := Curve.Point.val_nsmul
  val_base := rfl
  prime := P256.prime_n
  order := P256.addOrderOf_base
  card := P256.valid.card
  coprime := by decide +kernel
  int_to_string := I2OSP_eq_some
  fits h := by simp [P256_SHA256, I2OSP, h]
  on_curve e := ⟨⟨_, octetsToPoint_onCurve _ e⟩, rfl⟩
  string_to_point P := octetsToPoint_pointToOctets _ _ P.2
  canonical {s P} (l : _ = 33) e := by
    obtain ⟨h, rfl | rfl | ⟨x, y, rfl, n, -⟩⟩ := (octetsToPoint_eq_some_iff _).1 e
    · rfl
    · have := l.symm.trans (length_pointToOctets false P)
      rw [mlen_P256] at this; split_ifs at this with h <;> simp_all
    · cases neg_ne h n

noncomputable def ECVRF_P256_SHA256_SSWU.model : ECVRF_P256_SHA256_SSWU.Model P256.Point :=
  P256_SHA256.model.withSuite [0x02] P256_SHA256.sizes

/-- The validation refuses the point at infinity only. -/
theorem P256_validate_key (Y) (h : P256.OnCurve Y) : ECVRF_validate_key P256_SHA256 Y ↔ Y ≠ none := by
  refine (P256_SHA256.model.validate_key_iff ⟨Y, h⟩).trans ?_
  rw [show P256_SHA256.cofactor = 1 from rfl, one_nsmul, Ne, ← Curve.Point.val_eq_none]

theorem P256_sizes : let S := P256_SHA256
    S.fLen = mlen (.prime P256.p) ∧ S.qLen = 32 ∧ S.cofactor = P256.h ∧ S.ptLen = S.fLen + 1 ∧ S.Hash.L = 32 ∧
      ∀ P : Point (.prime P256.p), (S.point_to_string P).length = if P = none then 1 else S.ptLen :=
  ⟨mlen_P256.symm, by decide +kernel, rfl, rfl, rfl,
    fun P => (length_pointToOctets true P).trans (by rw [mlen_P256]; rfl)⟩

theorem P256_keys (SK) : ECVRF_P256_SHA256_TAI.Y SK = (generateKeyPair P256 SK).Q := rfl

private theorem isSome_swap {p} [NeZero p] (E : Curve (.prime p)) {s : Bytes} (h : s.length = mlen (.prime p)) :
    (octetsToPoint E (0x03 :: s)).isSome = (octetsToPoint E (0x02 :: s)).isSome := by
  simp [octetsToPoint, recoverY, Option.isSome_bind, rightmost, first, h]

/-- Of the `2^256` hash values, `(q - 1) / 2` are points. -/
theorem P256_half :
    2 * Nat.card {s : Vector Byte 32 // (P256_SHA256.interpret_hash_value_as_a_point s).isSome} + 1 = P256.n ∧
    2 ^ 256 - 2 ^ 224 < P256.n ∧ P256.n < 2 ^ 256 := by
  refine ⟨?_, by decide +kernel⟩
  unfold P256_SHA256.interpret_hash_value_as_a_point
  let M := P256_SHA256.model
  have swap (s : Vector Byte 32) : (P256_SHA256.string_to_point (0x03 :: s)).isSome =
      (P256_SHA256.string_to_point (0x02 :: s)).isSome :=
    isSome_swap _ (Vector.length_toList.trans mlen_P256.symm)
  let f : Option (Bool × {s : Vector Byte 32 // (P256_SHA256.string_to_point (0x02 :: s)).isSome}) → Bytes
    | none => [0x00]
    | some (b, s) => (if b then 0x03 else 0x02) :: s.1
  have inj : f.Injective := by
    rintro (_ | ⟨_ | _, s⟩) (_ | ⟨_ | _, t⟩) <;> simp [f, Vector.toList_inj, Subtype.ext_iff]
  have inj' : Function.Injective fun P => P256_SHA256.point_to_string (M.val P) := fun P Q e =>
    M.injective (Option.some.inj (by rw [← M.string_to_point, ← M.string_to_point Q]; exact congrArg _ e))
  have : Set.range f = Set.range fun P => P256_SHA256.point_to_string (M.val P) := by
    refine Set.ext fun _ => ⟨?_, ?_⟩
    · rintro ⟨_ | ⟨b, s, h⟩, rfl⟩
      · exact ⟨0, rfl⟩
      obtain ⟨P, e⟩ : ∃ P, P256_SHA256.string_to_point (f (some (b, ⟨s, h⟩))) = some P :=
        Option.isSome_iff_exists.1 (by cases b; exacts [h, swap s ▸ h])
      obtain ⟨P, rfl⟩ := M.on_curve e
      exact ⟨P, M.canonical (by simp [f]; rfl) e⟩
    · rintro ⟨⟨_ | ⟨x, y⟩, h⟩, rfl⟩
      · exact ⟨none, rfl⟩
      obtain ⟨s, t⟩ : ∃ s : Vector Byte 32, P256_SHA256.point_to_string (M.val ⟨_, h⟩) =
          (if compressedY (x, y) = 0 then 0x02 else 0x03) :: s :=
        ⟨(elementToOctets x).cast mlen_P256, by
          rw [Vector.toList_cast]; change pointToOctets true (some (x, y)) = _; simp only [pointToOctets, ↓reduceIte]⟩
      have e := Option.isSome_of_eq_some (M.string_to_point ⟨_, h⟩)
      simp only [t] at e ⊢
      split_ifs at e ⊢
      exacts [⟨some (false, ⟨s, e⟩), rfl⟩, ⟨some (true, ⟨s, swap s ▸ e⟩), rfl⟩]
  have e := congrArg (fun s : Set Bytes => Nat.card s) this
  simp only [Nat.card_range_of_injective, inj, inj', P256.valid.card] at e
  have := Nat.finite_of_card_ne_zero (e.trans_ne (by decide +kernel))
  have := @Finite.of_injective _ _ this _ (Option.some_injective _)
  rwa [Finite.card_option, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    show P256.h = 1 from rfl, one_mul] at e

end Standards.Rfc9381
