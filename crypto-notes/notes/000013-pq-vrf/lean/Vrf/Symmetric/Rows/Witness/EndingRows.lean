import Vrf.Symmetric.Rows.Proof.EndingRows
import Vrf.Symmetric.Rows.Witness.Sets
/-! # The choices for an ending with one hash exist -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vole Fintype
/-- Salts and keys for coins of 256 bits, labels that cover the commitments, and 2^32 counters with a hash of 64 + b bits
whose top 64 bits are below 2^(b − 64)/d. The points in D hold transcripts. -/
@[reducible] def ruled (b d : ℕ) (D : Type) [Fintype D] [Nonempty D] : Sizes :=
  { Salt := Cipher.Dg, Sent := Unit, D, Key := Cipher.Dg, counters := 2 ^ 32, num := 2 ^ (b - 64) / d * 2 ^ b, den := 2 ^ (64 + b),
    covers := true, binds := true }
/-- For the AES-sum row at (9, 115, 17) there are a finite set of points that holds the transcripts, and a cut of the hash. -/
theorem ruled_met (In : Type) [Finite In] : ∀ Γ, Γ = Crt.even 9 115 → ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D),
    Nonempty (Fin (ruled 115 15 D).num ≃ Fin (2 ^ (115 - 64) / 15) × Γ.Chal) ∧ Nonempty
      (Script (S := Γ.lean (Fin 128) (Fin 1728) Empty (Bits (Fin (8 * 17))) (Size.dm 15) 4) (Aes.aesSumCircuit (In := In) Γ.K).rel Cipher.Dg ↪ D) := by
  intro Γ hΓ
  have v : Even Γ 9 115 := even (by decide) hΓ
  clear hΓ
  have s : (Γ.τ, 115, 17) ∈ Count.sets := by rw [v.τ]; decide +kernel
  have : Finite Γ.K := Finite.of_fintype _
  let R := Aes.aesSum In
  have := (sum_meets (In := In)).finite.1
  have fs : Finite R.St := Finite.of_injective (β := In × R.PK × R.Val × R.D × R.H) (fun s => (s.x, s.pk, s.y, s.d, s.h))
    fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h => by cases h; rfl
  let S := Γ.lean (Fin 128) (Fin 1728) Empty (Bits (Fin (8 * 17))) (Size.dm 15) 4
  have : Finite S.First := inferInstance
  have : Finite (R.St × Cipher.Dg × S.First × Unit) := inferInstance
  have : Finite ((Fin 4 → Γ.K) × (Fin 4 → Γ.K) × Unit) := inferInstance
  have : Finite ((Fin (Size.dm 15) → Γ.K) × Γ.K) := inferInstance
  have f : Finite (Script (S := S) (Aes.aesSumCircuit (In := In) Γ.K).rel Cipher.Dg) :=
    @Finite.instProd _ _ ‹_› (inferInstanceAs (Finite (Option ((Fin 4 → Γ.K) × (Fin 4 → Γ.K) × Unit) × (Fin 1 → Option Unit) ×
      Option ((Fin (Size.dm 15) → Γ.K) × Γ.K))))
  exact ⟨Option _, .ofFinite _, inferInstance, ⟨equivOfCardEq (by
    rw [card_prod, card_fin, card_fin, card_chal (sets_pos _ s) v.lead v.depth])⟩, ⟨.some⟩⟩
end Vrf.Symmetric.Rows
