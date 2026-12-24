import Vrf.Symmetric.Rows.Witness.Met
/-! # Wires that meet the circuits -/
noncomputable section
namespace Vrf.Symmetric.Rows.Rest
open Classical Common Vrf.Core Vole
open Sharp.Witness (In)
variable {G K : Type} {RG : G → Type} {ℓ d : ℕ} [Field K] [Algebra F2 K]
/-- Each key, with any hashes of a public key and of an input, has a valid statement. -/
def Stated (R : Row RG ℓ) : Prop := ∀ k d h, ∃ s : R.St, s.d = d ∧ s.h = h ∧ R.Valid s k
/-- The same, with wires that meet the circuit. -/
def Wired (R : Row RG ℓ) (C : Circuit K R.St ℓ) : Prop :=
  ∀ k d h, ∃ s : R.St, s.d = d ∧ s.h = h ∧ R.Valid s k ∧ C.Meets s (R.witness s k)
theorem wired_of {R : Row RG ℓ} {C : Circuit K R.St ℓ} (e : R.Exact C d) (v : Stated R) : Wired R C := fun k d h =>
  let ⟨s, a, b, v⟩ := v k d h; ⟨s, a, b, v, e.honest s k v⟩
/-- In the field of nine trees, wires meet the circuit of each of the three rows. -/
theorem wired : let K := (Crt.even 9 114).K
    Wired (Ascon128.short In).toRow (Ascon128.shortCircuit In K) ∧
    Wired (Aes.aesSum In).toRow (Aes.aesSumCircuit K) ∧ Wired (Aes.aesMode In).toRow (Aes.aesModeCircuit K) := by
  intro K
  have e := Aes.exacts K In
  have a := Top.asconExact In K
  refine ⟨wired_of a.1 fun k d h => ?_, wired_of e.1 fun k d h => ?_, wired_of e.2 fun k d h => ?_⟩
  · exact ⟨⟨(0, Ascon.F (Ascon128.key k) d), 0, Ascon.F (Ascon128.key k) h, d, h, ()⟩, rfl, rfl, by with_reducible rfl, by with_reducible rfl⟩
  · exact ⟨⟨(0, Aes.aes 128 k d, Aes.aes 128 k (d + Aes.one)), 0, (Aes.aesSum In).fn k h, d, h, ()⟩, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩
  · exact ⟨⟨(0, Aes.modeFn 4 k d.1, Aes.modeFn 4 k d.2), 0, Aes.modeFn 6 k h, d, h, ()⟩, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩
end Vrf.Symmetric.Rows.Rest
