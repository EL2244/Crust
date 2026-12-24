import Theorems.Rfc8032.Ed25519

/-! RFC 8032, section 6: how what the code accepts relates to 5.1.7. -/
namespace Standards.Rfc8032.Illustration
open Rfc7748 Edwards Ed25519

theorem decode_extra : Ed25519.decode extra = none := by decide +kernel

variable {A : Vector Byte 32} {M : Bytes} {σ : Vector Byte 64} {hM : Short M}

private theorem onCurve {s P} (h : decode s = some P) : edwards25519.OnCurve P := by
  unfold decode at h
  split_ifs at h
  · obtain rfl := Option.some.inj h; simp [OnCurve]
  · exact (decode_eq_some.1 h).1

theorem verify_iff : verify A M σ hM ↔ ∃ (A' R' : edwards25519.Point) (S : GF L),
    decode A = some A'.1 ∧ decode (first 32 σ.toList) = some R'.1 ∧ first 32 (σ.toList.drop 32) = S.bytesLE 32 ∧
    Equation.plain.Holds 8 edwards25519.base R' A' S.val (challenge .Ed25519 (first 32 σ.toList) A M hM % L) := by
  have hS (S : GF L) : first 32 (σ.toList.drop 32) = S.bytesLE 32 ↔
      GF.ofNat? L (natOfBytesLE (first 32 (σ.toList.drop 32))) = some S := by
    rw [GF.ofNat?_eq_some]
    exact ⟨fun h => by rw [h, nat_bytesLE], fun h => natOfBytesLE_inj (by rw [h, nat_bytesLE])⟩
  have base (n : ℕ) : mul n B = (n • edwards25519.base).1 := mul_eq n edwards25519.base
  have hA := @onCurve A
  have hR := @onCurve (first 32 σ.toList)
  unfold verify
  extract_lets R k
  rw [show challenge .Ed25519 (first 32 σ.toList) A M hM % L = k by unfold challenge; rfl]
  simp only [hS]
  generalize k = k, decode (first 32 σ.toList) = R', decode A = A', GF.ofNat? L _ = S at *
  rcases R' with _ | R'
  · simp
  rcases S with _ | S
  · simp
  rcases A' with _ | A'
  · simp
  lift R' to edwards25519.Point using hR rfl
  lift A' to edwards25519.Point using hA rfl
  dsimp only
  rw [Id.run_pure]
  simp only [Option.some.injEq, ← Subtype.ext_iff, exists_and_left, exists_eq_left', decide_eq_true_eq, base, mul_eq,
    ← Point.val_add, Equation.Holds]

/-- Away from the string `extra`, what the code accepts meets the multiplied equation. -/
theorem multiplied_of_verify (hA : A ≠ extra) (hR : first 32 σ.toList ≠ extra) (h : verify A M σ hM) :
    Ed25519.verify .multiplied .Ed25519 A M σ hM := by
  obtain ⟨A', R', S, h1, h2, h3, h4⟩ := verify_iff.1 h
  rw [decode, if_no ‹_›, decode_eq_some] at h1 h2
  refine Ed25519.verify_iff.2 ⟨A', R', S, h1.2.symm, by rw [h2.2, ← h3]; exact (halves (n := 32) σ).symm, ?_⟩
  have : (8 * L) • A' = 0 := (order_edwards25519.2 ▸ card_nsmul_eq_zero' (x := A') :)
  rw [h2.2]
  exact (Equation.mod this).1 (Equation.multiplied_of_plain h4)

/-- For a key in the subgroup that `B` generates, the code checks the plain equation. -/
theorem verify_eq_plain {A' : edwards25519.Point} (hA : L • A' = 0) (hR : first 32 σ.toList ≠ extra) :
    verify (encode A'.1) M σ hM = Ed25519.verify .plain .Ed25519 (encode A'.1) M σ hM := by
  have ne : encode A'.1 ≠ extra := fun e => nomatch decode_extra.symm.trans (decode_eq_some.2 ⟨A'.2, e⟩)
  have red (R S k) : Equation.plain.Holds 8 edwards25519.base R A' S (k % L) ↔
      Equation.plain.Holds 8 edwards25519.base R A' S k := by simp only [Equation.Holds, ← nsmul_eq_mod_nsmul k hA]
  rw [Bool.eq_iff_iff, verify_iff (hM := hM), Ed25519.verify_iff]
  simp only [decode, if_no ne, if_no hR, decode_eq_some]
  constructor
  · rintro ⟨A'', R', S, ⟨-, h1⟩, ⟨-, h2⟩, h3, h4⟩
    obtain rfl := encode_inj h1
    exact ⟨_, R', S, rfl, by rw [h2, ← h3]; exact (halves (n := 32) σ).symm, by rw [h2]; exact (red ..).1 h4⟩
  · rintro ⟨A'', R', S, h1, rfl, h4⟩
    obtain rfl := encode_inj h1
    obtain ⟨h2, h3⟩ := first_append (encode R'.1) (S.bytesLE 32) (h := by simp) (h' := by simp)
    exact ⟨_, R', S, ⟨A'.2, rfl⟩, ⟨R'.2, h2.symm⟩, h3, by rw [h2]; exact (red ..).2 h4⟩

end Standards.Rfc8032.Illustration
