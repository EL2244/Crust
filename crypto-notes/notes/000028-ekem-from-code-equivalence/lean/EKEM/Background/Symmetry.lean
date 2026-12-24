import Shared.Probability.Distance
import Shared.Probability.Uniform

/-! # Distributions that a group does not change

There is only one such distribution on each orbit. This is how Witt's theorem shows that a code is uniform. -/

noncomputable section
namespace EKEM

variable {Γ α : Type} [Group Γ] [MulAction Γ α] {μ ν : Law α} {P : α → Prop}

variable (Γ) in
def Invariant (μ : Law α) : Prop := ∀ (g : Γ) (φ : α → ℝ), (μ.ex fun x => φ (g • x)) = μ.ex φ

theorem invariant_unif [Finite α] [Nonempty α] : Invariant Γ (unif α) := fun g =>
  ex_unif_comp (law_bijective (MulAction.bijective g))

namespace Invariant

theorem pr (h : Invariant Γ μ) (g : Γ) (E : α → Prop) : (μ.pr fun x => E (g • x)) = μ.pr E := by
  classical
  exact h g fun x => if E x then 1 else 0

/-- Conditioning on a moved event gives the moved distribution. -/
theorem ex_cond (h : Invariant Γ μ) (g : Γ) {Q : α → Prop} (moved : ∀ x, Q (g • x) ↔ P x) (φ : α → ℝ) :
    ((μ.cond P).ex fun x => φ (g • x)) = (μ.cond Q).ex φ := by
  conv_rhs => rw [← (Law.ext' (h g) : μ.map (g • ·) = μ), Law.cond_map, Law.ex_map]
  simp only [moved]

theorem cond (h : Invariant Γ μ) (same : ∀ (g : Γ) x, P (g • x) ↔ P x) : Invariant Γ (μ.cond P) :=
  fun g => h.ex_cond g (same g)

variable [Finite Γ]

theorem bind_orbit (h : Invariant Γ μ) : (μ.bind fun x => law fun g : Γ => g • x) = μ :=
  Law.ext' fun φ => (Law.ex_comm μ (unif Γ) fun x g => φ (g • x)).trans (by simp only [h _ φ, Law.ex_const])

/-- Two invariant distributions differ only where the first leaves the orbit of the second. -/
theorem close (hμ : Invariant Γ μ) (hν : Invariant Γ ν)
    (orbit : ∀ x ∈ μ.support, P x → ∀ y ∈ ν.support, ∃ g : Γ, g • x = y) : Close (μ.pr fun x => ¬ P x) μ ν := by
  have := Close.of_bad μ (f := fun x => law fun g : Γ => g • x) (g := fun _ => ν)
    (bad := fun x => ¬ (x ∈ μ.support ∧ P x)) fun x good => by
      obtain ⟨mem, good⟩ := not_not.1 good
      rw [← hν.bind_orbit]
      refine (ν.bind_const _).symm.trans (ν.bind_congr_support fun y hy => ?_)
      obtain ⟨g, rfl⟩ := orbit x mem good y hy
      simpa only [mul_smul] using (law_comp (law_mul_right g) (· • x)).symm
  rw [hμ.bind_orbit, Law.bind_const] at this
  exact this.mono (μ.pr_mono_support fun x mem bad good => bad ⟨mem, good⟩)

theorem eq (hμ : Invariant Γ μ) (hν : Invariant Γ ν) (orbit : ∀ x ∈ μ.support, ∀ y ∈ ν.support, ∃ g : Γ, g • x = y) :
    μ = ν :=
  close_zero_iff.1 ((hμ.close (P := fun _ => True) hν fun x mem _ => orbit x mem).mono (μ.pr_eq_zero (by simp)).le)

end Invariant
end EKEM
