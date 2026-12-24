import Mathlib
import Shared.Probability.Bernoulli
import Shared.Probability.Distance

/-! # Experiments in `do` notation

The proof writes its experiments with `>>=`, `<$>` and `pure`, and shows that two of them agree by comparing expectations
(`ext_ex`). This file restates the rules of the shared library for that notation, and adds the usual changes of a uniform
variable. -/

noncomputable section
namespace DecodingToLWE
open Classical

export Law (pi iid ex_const ex_add ex_sub ex_neg ex_const_mul ex_mul_const ex_sum ex_comm abs_ex_le ex_eq_sum_mass
  pr_nonneg pr_le_one pr_not pr_or_le sum_mass ext_mass)

variable {α β γ : Type}

/-! ## Expectations and probabilities -/

theorem ex_pure (x : α) (f : α → ℝ) : (pure x : Law α).ex f = f x := Law.ex_pure x f

theorem ex_bind (μ : Law α) (g : α → Law β) (f : β → ℝ) : (μ >>= g).ex f = μ.ex fun x => (g x).ex f := μ.ex_bind g f

theorem ex_map (g : α → β) (μ : Law α) (f : β → ℝ) : (g <$> μ).ex f = μ.ex fun x => f (g x) := μ.ex_map g f

@[simp] theorem pr_lawPure (x : α) (E : α → Prop) : (Law.pure x).pr E = if E x then 1 else 0 := Law.pr_pure x E

theorem pr_pure (x : α) (E : α → Prop) : (pure x : Law α).pr E = if E x then 1 else 0 := Law.pr_pure x E

theorem pr_bind (μ : Law α) (g : α → Law β) (E : β → Prop) : (μ >>= g).pr E = μ.ex fun x => (g x).pr E := μ.pr_bind g E

theorem pr_map (g : α → β) (μ : Law α) (E : β → Prop) : (g <$> μ).pr E = μ.pr fun x => E (g x) := μ.pr_map g E

theorem pr_eq (μ : Law α) (x : α) : μ.pr (· = x) = μ.mass x := (μ.mass_def x).symm

theorem mass_bind (μ : Law α) (g : α → Law β) (y : β) : (μ >>= g).mass y = μ.ex fun x => (g x).mass y := μ.mass_bind g y

theorem bind_comm (μ : Law α) (ν : Law β) (g : α → β → Law γ) :
    (μ >>= fun x => ν >>= fun y => g x y) = ν >>= fun y => μ >>= fun x => g x y := μ.bind_comm ν g

theorem bind_const (μ : Law α) (ν : Law β) : (μ >>= fun _ => ν) = ν := μ.bind_const ν

section
variable {μ ν : Law α} {f g : α → ℝ} {E F : α → Prop}

theorem ext_ex (h : ∀ f, μ.ex f = ν.ex f) : μ = ν := Law.ext' h

theorem ex_congr (h : ∀ x, f x = g x) : μ.ex f = μ.ex g := μ.ex_congr h

theorem ex_mono (h : ∀ x, f x ≤ g x) : μ.ex f ≤ μ.ex g := μ.ex_mono h

theorem ex_nonneg (h : ∀ x, 0 ≤ f x) : 0 ≤ μ.ex f := μ.const_le_ex h

theorem ex_le {c : ℝ} (h : ∀ x, f x ≤ c) : μ.ex f ≤ c := μ.ex_le_const h

theorem pr_congr (h : ∀ x, E x ↔ F x) : μ.pr E = μ.pr F := μ.pr_congr h

theorem pr_mono (h : ∀ x, E x → F x) : μ.pr E ≤ μ.pr F := μ.pr_mono h

theorem mass_map (g : α → β) (y : β) : (g <$> μ).mass y = μ.pr fun x => g x = y := by rw [← pr_eq, pr_map]

/-! ## Properties that always hold -/

/-- `P` holds for every possible outcome of `μ`. -/
def Always (μ : Law α) (P : α → Prop) : Prop := ∀ x, μ.mass x ≠ 0 → P x

theorem always_iff {P : α → Prop} : Always μ P ↔ ∀ x ∈ μ.support, P x := by simp only [Always, Law.mem_support]

theorem always_true (μ : Law α) : Always μ fun _ => True := fun _ _ => trivial

theorem Always.pure {P : α → Prop} {x : α} (h : P x) : Always (Pure.pure x) P := always_iff.2 (by simpa)

theorem Always.bind {g : α → Law β} {P : α → Prop} {Q : β → Prop} (h : Always μ P) (hg : ∀ x, P x → Always (g x) Q) :
    Always (μ >>= g) Q := always_iff.2 fun y hy =>
  let ⟨x, hx, hy⟩ := Law.mem_support_bind.1 hy
  always_iff.1 (hg x (always_iff.1 h x hx)) y hy

theorem Always.map {g : α → β} {Q : β → Prop} (h : Always μ fun x => Q (g x)) : Always (g <$> μ) Q :=
  h.bind fun _ hx => Always.pure hx

theorem ex_congr_supp (h : ∀ x, μ.mass x ≠ 0 → f x = g x) : μ.ex f = μ.ex g := μ.ex_congr_support (always_iff.1 h)

theorem ex_mono_supp (h : ∀ x, μ.mass x ≠ 0 → f x ≤ g x) : μ.ex f ≤ μ.ex g := μ.ex_mono_support (always_iff.1 h)

theorem pr_eq_zero (h : ∀ x, μ.mass x ≠ 0 → ¬ E x) : μ.pr E = 0 := Law.pr_eq_zero_iff.2 (always_iff.1 h)

theorem exists_of_pr_ne (h : μ.pr E ≠ 0) : ∃ x, μ.mass x ≠ 0 ∧ E x :=
  by_contra fun none => h (pr_eq_zero fun x possible e => none ⟨x, possible, e⟩)

end

/-! ## Changing a uniform variable -/

section
variable [Finite α] [Nonempty α] [Finite β] [Nonempty β]

@[simp] theorem unif_mass (x : α) : (unif α).mass x = (Nat.card α : ℝ)⁻¹ := by rw [mass_unif', one_div]

theorem ex_unif_bijective {g : α → β} (hg : Function.Bijective g) (f : β → ℝ) :
    ((unif α).ex fun x => f (g x)) = (unif β).ex f := ex_unif_equiv (Equiv.ofBijective g hg) f

end

variable {G H : Type} [AddGroup G] [Finite G] [AddGroup H] [Finite H]

theorem ex_add_unif (a : G) (f : G → ℝ) : ((unif G).ex fun x => f (a + x)) = (unif G).ex f :=
  ex_unif_equiv (Equiv.addLeft a) f

theorem ex_unif_add (a : G) (f : G → ℝ) : ((unif G).ex fun x => f (x + a)) = (unif G).ex f :=
  ex_unif_equiv (Equiv.addRight a) f

/-- A surjective homomorphism maps the uniform law to the uniform law. -/
theorem ex_unif_onto (π : G → H) (hadd : ∀ x y, π (x + y) = π x + π y) (hs : Function.Surjective π) (F : H → ℝ) :
    ((unif G).ex fun x => F (π x)) = (unif H).ex F := ex_unif_comp (law_of_surjective (AddMonoidHom.mk' π hadd) hs) F

/-- A uniform `x` stays uniform if it is corrected so that `L x` becomes an independent uniform `y`. Think of `g` as a right
inverse of `L`. -/
theorem ex_unif_corrected (L : G → H) (g : H → G) (f : G → ℝ) :
    ((unif H).ex fun y => (unif G).ex fun x => f (x + g (y - L x))) = (unif G).ex f := by
  rw [ex_comm]
  simp only [sub_eq_add_neg, fun x => ex_unif_add (-L x) fun y => f (x + g y)]
  rw [ex_comm]
  simp only [ex_unif_add, ex_const]

end DecodingToLWE
