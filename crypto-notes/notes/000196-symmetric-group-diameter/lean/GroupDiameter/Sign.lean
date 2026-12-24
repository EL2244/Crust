import GroupDiameter.Definitions
import Shared.Probability.Basic

/-! # Uniformity up to sign

A measure that is uniform up to sign, with error below 1, gives positive probability to all the even permutations or to
all the odd ones. -/

open Equiv

namespace GroupDiameter

variable {n : ℕ} {ε ε' : ℝ} {μ : Law (Perm (Fin n))} {g : Perm (Fin n)}

theorem sgn_mul (g g' : Perm (Fin n)) : sgn (g * g') = sgn g * sgn g' := by simp [sgn]

theorem sgn_inv (g : Perm (Fin n)) : sgn g⁻¹ = sgn g := by simp [sgn]

theorem sgn_of_even (h : g ∈ alternatingGroup (Fin n)) : sgn g = 1 := by simp [sgn, show Perm.sign g = 1 from h]

theorem sgn_of_odd (h : g ∉ alternatingGroup (Fin n)) : sgn g = -1 := by
  simp [sgn, (Int.units_eq_one_or (Perm.sign g)).resolve_left h]

theorem abs_sgn (g : Perm (Fin n)) : |sgn g| = 1 := abs_unit_intCast _

/-- With a large enough error, every measure is uniform up to sign. This takes care of bounded `n`. -/
theorem uniformUpToSign_factorial (μ : Law (Perm (Fin n))) : UniformUpToSign (n.factorial + 2) μ := fun g => by
  have bias : |μ.ex sgn * sgn g| ≤ 1 := by
    rw [abs_mul, abs_sgn, mul_one]
    exact μ.abs_ex_le_const fun g => (abs_sgn g).le
  have := mul_nonneg n.factorial.cast_nonneg (μ.mass_nonneg g)
  have := mul_le_of_le_one_right n.factorial.cast_nonneg (μ.mass_le_one g)
  rw [abs_le] at bias ⊢
  constructor <;> linarith [bias.1, bias.2]

namespace UniformUpToSign

theorem mono (h : UniformUpToSign ε μ) (le : ε ≤ ε') : UniformUpToSign ε' μ := fun g => (h g).trans le

/-- A permutation has positive probability unless its sign is against the bias. -/
theorem mem_support (h : UniformUpToSign ε μ) (hε : ε < 1) (favoured : 0 ≤ μ.ex sgn * sgn g) : g ∈ μ.support :=
  Law.mem_support.2 fun zero => by
    have := (abs_le.1 (h g)).1
    rw [zero] at this
    linarith

/-- So if `μ` lives on the group that `S` generates, every even permutation and every element of that group is within
one generator of the support of `μ`. -/
theorem near_support (h : UniformUpToSign ε μ) (hε : ε < 1) {S : Set (Perm (Fin n))}
    (inside : ∀ g ∈ μ.support, g ∈ Subgroup.closure S) (hg : g ∈ alternatingGroup (Fin n) ∨ g ∈ Subgroup.closure S) :
    ∃ s ∈ insert 1 S, s⁻¹ * g ∈ μ.support := by
  obtain favoured | against := le_or_gt 0 (μ.ex sgn * sgn g)
  · exact ⟨1, .inl rfl, by simpa using h.mem_support hε favoured⟩
  obtain ⟨s, hs, odd⟩ : ∃ s ∈ S, s ∉ alternatingGroup (Fin n) := by
    by_contra! even
    replace even : Subgroup.closure S ≤ alternatingGroup (Fin n) := (Subgroup.closure_le _).2 even
    rw [sgn_of_even (hg.elim id (even ·)), μ.ex_congr_support fun g hg => sgn_of_even (even (inside g hg))] at against
    norm_num at against
  exact ⟨s, .inr hs, h.mem_support hε (by rw [sgn_mul, sgn_inv, sgn_of_odd odd]; linarith)⟩

end UniformUpToSign

end GroupDiameter
