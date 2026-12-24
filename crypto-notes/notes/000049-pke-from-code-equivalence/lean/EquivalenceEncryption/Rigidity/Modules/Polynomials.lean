import Mathlib

/-! # Facts about polynomials in one variable -/

noncomputable section
namespace EquivalenceEncryption.Rigidity
open Polynomial
variable {F : Type} [Field F] {π ρ f : F[X]}

/-- One step of Horner's rule. -/
theorem exists_horner {k : ℕ} (monic : f.Monic) (degree : f.natDegree = k + 1) :
    ∃ g c, g.Monic ∧ g.natDegree = k ∧ f = X * g + C c := by
  have lower : f.divX.natDegree = k := by rw [natDegree_divX_eq_natDegree_tsub_one, degree, Nat.add_sub_cancel]
  refine ⟨f.divX, f.coeff 0, ?_, lower, (X_mul_divX_add f).symm⟩
  rw [Monic, leadingCoeff, lower, coeff_divX, ← degree]
  exact monic

/-- These are the minimal polynomials of the possible eigenvalues. -/
structure MonicIrreducible (π : F[X]) : Prop where
  monic : π.Monic
  irreducible : Irreducible π

theorem monicIrreducible_linear (c : F) : MonicIrreducible (X - C c) := ⟨monic_X_sub_C c, irreducible_X_sub_C c⟩

namespace MonicIrreducible

theorem pow_ne_zero (h : MonicIrreducible π) (a : ℕ) : π ^ a ≠ 0 := _root_.pow_ne_zero a h.irreducible.ne_zero

theorem natDegree_pos (h : MonicIrreducible π) : 0 < π.natDegree := h.irreducible.natDegree_pos

theorem isCoprime (h : MonicIrreducible π) (h' : MonicIrreducible ρ) (ne : π ≠ ρ) : IsCoprime π ρ :=
  h.irreducible.coprime_iff_not_dvd.2 fun dvd =>
    ne (eq_of_monic_of_associated h.monic h'.monic (h.irreducible.associated_of_dvd h'.irreducible dvd))

theorem exists_eq_pow_mul (h : MonicIrreducible π) {e : ℕ} (fails : ¬π ^ e ∣ f) :
    ∃ a < e, ∃ u, f = π ^ a * u ∧ IsCoprime π u := by
  obtain ⟨a, u, hu, rfl⟩ := WfDvdMonoid.max_power_factor (a₀ := f) (fun zero => fails (zero ▸ dvd_zero _)) h.irreducible
  exact ⟨a, not_le.1 fun le => fails ((pow_dvd_pow π le).mul_right u), u, rfl, h.irreducible.coprime_iff_not_dvd.2 hu⟩

theorem pow_dvd_pow_mul (h : MonicIrreducible π) (a b : ℕ) : π ^ b ∣ π ^ a * f ↔ π ^ (b - a) ∣ f := by
  rcases le_total b a with le | le
  · simp [Nat.sub_eq_zero_of_le le, (pow_dvd_pow π le).mul_right]
  · rw [← mul_dvd_mul_iff_left (h.pow_ne_zero a) (c := f), ← pow_add, Nat.add_sub_cancel' le]

theorem pow_dvd_pow_iff (hρ : MonicIrreducible ρ) (hπ : MonicIrreducible π) {a e : ℕ} (pos : a ≠ 0) :
    ρ ^ a ∣ π ^ e ↔ ρ = π ∧ a ≤ e := by
  refine ⟨fun dvd => ?_, fun ⟨same, le⟩ => same ▸ pow_dvd_pow ρ le⟩
  obtain rfl : ρ = π := by_contra fun ne =>
    hρ.irreducible.coprime_iff_not_dvd.1 (hρ.isCoprime hπ ne).pow_right ((dvd_pow_self ρ pos).trans dvd)
  exact ⟨rfl, (_root_.pow_dvd_pow_iff hρ.irreducible.ne_zero hρ.irreducible.not_isUnit).1 dvd⟩

end MonicIrreducible
end EquivalenceEncryption.Rigidity
