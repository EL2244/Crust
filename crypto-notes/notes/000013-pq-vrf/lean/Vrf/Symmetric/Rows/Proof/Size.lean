import Vrf.Symmetric.Rows.Statement.Size
/-! # Counting proofs -/
noncomputable section
namespace Vrf.Symmetric.Rows.Size
open Vole Classical

section
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} (O : Ops R Z V)
def parts : Proof O ≃ O.Sent × S.Fix × (S.E → Bits S.Mask) × O.T.Open × (Fin S.τ → S.Com) × R.M0 × (Fin S.ln → S.K) × R.Msg ×
    (Fin R.more → R.Msg) × (Fin S.dm → S.K) × S.Chal × Fin O.C.counters :=
  ⟨fun π => (π.1, π.2, π.3, π.4, π.5, π.6.1, π.6.2, π.6.3, π.6.4, π.6.5, π.6.6, π.6.7),
    fun ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩, fun _ => rfl, fun _ => rfl⟩
end
theorem count : Count := by
  intro G b c t d m R Z V O h
  have a : Nat.card {i // G.lead i} = G.τ := by rw [Nat.card_congr (Equiv.subtypeUnivEquiv h.lead)]; simp
  have a' : Nat.card {p : G.Pos // G.lead p.1} = b := by rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun p => h.lead _), h.bits]
  have : IsEmpty {p : G.Pos // ¬ G.lead p.1} := ⟨fun p => p.2 (h.lead _)⟩
  refine ⟨G.τ * (8 * t) + (dm d + 4) * 312 + 128 * b + 8 * c * G.τ + 8 * m + 128 * 4 + 128 * dm d + b + 32, ?_, fun y => ?_⟩
  · rw [Nat.card_congr (parts O)]
    simp only [Nat.card_prod, h.sent, h.opening, h.counters, h.first, h.second, Nat.card_fun, a, a', h.field, h.products, h.bits,
      Nat.card_zmod, Nat.card_sum, Nat.card_fin, Nat.card_of_isEmpty, one_pow, pow_zero, ← pow_mul, one_mul, mul_one, ← pow_add]
    congr 1; ring
  · rw [bytes, show (128 + 8 * t - 128) / 8 = t by omega, mul_add, mul_left_comm, mul_assoc, mul_comm c]; omega
theorem forms : Forms := ⟨fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, Nat.card_unique (α := Unit), rfl⟩⟩
theorem table : Table := by unfold Table Design.Takes; decide
end Vrf.Symmetric.Rows.Size
