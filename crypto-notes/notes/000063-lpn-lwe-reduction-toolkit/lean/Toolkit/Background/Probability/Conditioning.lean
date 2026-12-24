import Toolkit.Background.Probability.Uniform
/-! How to recognize the uniform distribution on a set. -/
namespace Toolkit
open Law
open scoped Classical
variable {α β C : Type} [Finite α] [Nonempty α] {E : α → Prop}

/-- A distribution that lives on `E` and gives all its points the same mass is uniform on `E`. -/
theorem eq_uniform_cond {μ : Law α} (inside : ∀ x ∈ μ.support, E x) (flat : ∀ x y, E x → E y → μ.mass x = μ.mass y) :
    μ = (unif α).cond E := by
  have := Fintype.ofFinite α
  rw [unif_cond E (μ.support_nonempty.mono fun x drawn => by simpa using inside x drawn)]
  refine ext_mass fun x => ?_
  rw [mass_unifOn]
  split_ifs with hx
  · refine eq_one_div_of_mul_eq_one_right ?_
    rw [← pr_eq_one_iff.2 inside, pr_eq_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun y hy => flat x y (by simpa using hx) (by simpa using hy)
  · exact mass_eq_zero fun drawn => hx (by simpa using inside x drawn)

/-- If symmetries of the coins carry any outcome in `E` to any other, the outcome is uniform on `E`. -/
theorem map_eq_uniform_cond {κ : Law C} {f : C → α} (inside : ∀ c ∈ κ.support, E (f c))
    (h : ∀ x y, E x → E y → ∃ φ : C → C, κ.map φ = κ ∧ ∀ c, f c = x → f (φ c) = y) :
    κ.map f = (unif α).cond E := by
  have le (x y) (hx : E x) (hy : E y) : (κ.map f).mass x ≤ (κ.map f).mass y := by
    obtain ⟨φ, symmetry, carries⟩ := h x y hx hy
    rw [mass_map, mass_map]
    conv_rhs => rw [← symmetry, pr_map]
    exact κ.pr_mono carries
  exact eq_uniform_cond (by simpa using inside) fun x y hx hy => le_antisymm (le x y hx hy) (le y x hy hx)

/-- A bijection that matches two sets matches the uniform distributions on them. -/
theorem map_uniform_cond [Finite β] [Nonempty β] {G : β → Prop} {φ : α → β} (hφ : Function.Bijective φ)
    (h : ∀ x, G (φ x) ↔ E x) : ((unif α).cond E).map φ = (unif β).cond G := by
  rw [← law_bijective hφ, law, cond_map]
  simp only [h]

/-- If the set is not empty, the possible outcomes are its points. -/
theorem mem_support_unif_cond (a : α) (ha : E a) {x : α} : x ∈ ((unif α).cond E).support ↔ E x := by
  simp [mem_support_cond (pr_unif_pos ⟨a, ha⟩)]

end Toolkit
