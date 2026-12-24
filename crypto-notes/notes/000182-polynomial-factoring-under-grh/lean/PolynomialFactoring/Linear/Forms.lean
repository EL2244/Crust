import PolynomialFactoring.Linear.Core
import PolynomialFactoring.Fourier.Phases

/-!
# Invariant bilinear forms (Section 14.2)

A form is defined on all of `V`, but only its values on the core matter. The kernel of an invariant form is an invariant
subgroup of the core. So either the form is zero, or its kernel consists of the definable vectors.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

variable {Ω V B C : Type} [Fintype Ω] [AddCommGroup V] [Coding Ω V] [Coding Ω B] [Coding Ω C] {ℓ : ℕ} [Fact ℓ.Prime]
  (M : Coloring Ω)

/-- The bilinear form `β` is invariant on the core. -/
def IsForm (b : B) (β : V →+ V →+ ZMod ℓ) : Prop :=
  ∃ f : V → V → ZMod ℓ, (M.Invariant b fun p : V × V => f p.1 p.2) ∧ ∀ x ∈ M.core V b, ∀ y ∈ M.core V b, β x y = f x y

/-- The form is zero on the core. -/
def Vanishes (b : B) (β : V →+ V →+ ZMod ℓ) : Prop := ∀ x ∈ M.core V b, ∀ y ∈ M.core V b, β x y = 0

/-- `y` lies in the right kernel of the form on the core. -/
def InKernel (b : B) (β : V →+ V →+ ZMod ℓ) (y : V) : Prop := y ∈ M.core V b ∧ ∀ x ∈ M.core V b, β x y = 0

/-- The values of a form on the core. -/
def onCore (b : B) (β : V →+ V →+ ZMod ℓ) (x y : V) : ZMod ℓ := if x ∈ M.core V b ∧ y ∈ M.core V b then β x y else 0

variable (ℓ V) in
/-- The invariant forms on the core, the paper's `𝓑`. -/
def forms [Fintype V] (b : B) : Finset (V → V → ZMod ℓ) := {f | ∃ β, M.IsForm b β ∧ M.onCore b β = f}

variable {M} {b : B} {c : C} {α β : V →+ V →+ ZMod ℓ} {y z : V}

theorem onCore_eq_iff : M.onCore b α = M.onCore b β ↔ ∀ x ∈ M.core V b, ∀ y ∈ M.core V b, α x y = β x y := by
  simp only [funext_iff, onCore]
  grind

theorem vanishes_sub_iff : M.Vanishes b (α - β) ↔ M.onCore b α = M.onCore b β := by
  simp only [onCore_eq_iff, Vanishes, AddMonoidHom.sub_apply, sub_eq_zero]

theorem mem_forms [Fintype V] {f : V → V → ZMod ℓ} : f ∈ M.forms V ℓ b ↔ ∃ β, M.IsForm b β ∧ M.onCore b β = f := by
  simp [forms]

theorem IsForm.mem_forms [Fintype V] (h : M.IsForm b β) : M.onCore b β ∈ M.forms V ℓ b :=
  Coloring.mem_forms.2 ⟨β, h, rfl⟩

theorem isForm_zero : M.IsForm b (0 : V →+ V →+ ZMod ℓ) := ⟨fun _ _ => 0, .const _ _ _ _, fun _ _ _ _ => rfl⟩

theorem InKernel.sub (h : M.InKernel b β y) (k : M.InKernel b β z) : M.InKernel b β (y - z) :=
  ⟨sub_mem h.1 k.1, fun x hx => by rw [map_sub, h.2 x hx, k.2 x hx, sub_self]⟩

variable [M.Hides V] [M.Short 220 B] [M.Short 220 C]

theorem IsForm.sub (hα : M.IsForm b α) (hβ : M.IsForm b β) : M.IsForm b (α - β) := by
  obtain ⟨f, hf, ef⟩ := hα
  obtain ⟨g, hg, eg⟩ := hβ
  exact ⟨fun x y => f x y - g x y, by invariant, fun x hx y hy => by simp [ef x hx y hy, eg x hx y hy]⟩

theorem IsForm.flip (h : M.IsForm b β) : M.IsForm b β.flip := by
  obtain ⟨f, hf, e⟩ := h
  exact ⟨fun x y => f y x, by invariant, fun x hx y hy => e y hy x hx⟩

theorem IsForm.mono (h : M.IsForm b β) (finer : M.Determines c b) : M.IsForm c β :=
  let ⟨f, hf, e⟩ := h
  ⟨f, hf.mono finer, fun x hx y hy => e x (finer.core_le hx) y (finer.core_le hy)⟩

/-! ## The kernel -/

theorem IsForm.invariant_kernel (h : M.IsForm b β) : M.Invariant b (M.InKernel b β) := by
  obtain ⟨f, hf, e⟩ := h
  exact Invariant.congr (f := fun y => y ∈ M.core V b ∧ ∀ x ∈ M.core V b, f x y = 0) (by invariant) fun y =>
    propext <| and_congr_right fun hy => forall₂_congr fun x hx => by rw [e x hx y hy]

variable [Fintype V]

/-- A definable vector lies in the kernel of every form, since it gives an invariant functional. -/
theorem IsForm.apply_eq_zero (h : M.IsForm b β) (hz : z ∈ M.core V b) (named : M.Determines b z) :
    ∀ x ∈ M.core V b, β x z = 0 := by
  obtain ⟨f, hf, e⟩ := h
  exact Invariant.eq_zero_on_core (f := fun x => f x z) (by invariant) (β.flip z)
    fun x hx => e x hx z hz

/-- The kernel of a nonzero form has no other vectors. -/
theorem IsForm.determines (h : M.IsForm b β) (nonzero : ¬ M.Vanishes b β) (kernel : M.InKernel b β z) :
    M.Determines b z :=
  determines_of_rk_eq_zero <| by_contra fun generic => nonzero fun x hx y hy =>
    (h.invariant_kernel.core_le (fun _ _ => .sub) kernel (by have := M.rk_le_one z b; omega) y hy).2 x hx

/-- A form with a dense kernel is zero. -/
theorem IsForm.vanishes (h : M.IsForm b β) (index : slack Ω ^ 2 * β.ker.index < Fintype.card V) : M.Vanishes b β := by
  obtain ⟨z, (kernel : β z = 0), hz, generic⟩ := M.exists_generic_inf_core b index
  by_contra nonzero
  have := (h.flip.determines (fun k => nonzero fun x hx y hy => k y hy x hx) ⟨hz, by simp [kernel]⟩).rk_eq_zero
  omega

/-- Fixing more does not make a form zero: if it vanishes on a smaller core, that core lies in its kernel. -/
theorem IsForm.vanishes_of_finer (h : M.IsForm b β) (finer : M.Determines c b) (zero : M.Vanishes c β) :
    M.Vanishes b β := by
  have kernel : ∀ z ∈ M.core V c, M.InKernel b β z := by
    refine (h.invariant_kernel.mono finer).core_le_of_differences (fun _ _ => .sub) fun y hy y' hy' same =>
      ⟨finer.core_le (sub_mem hy hy'), fun x hx => ?_⟩
    obtain ⟨f, hf, e⟩ := h
    obtain ⟨x', same⟩ := same.extend x
    have alike : M.Same (x, c) (x', c) := by rearrange same
    have moved : β x y = β x' y' := by
      rw [e x hx y (finer.core_le hy), e x' ((invariant_core b (finer.same alike)).mp hx) y' (finer.core_le hy')]
      exact hf.mono finer (a := (x, y)) (a' := (x', y')) (by rearrange same)
    have back : β x y' = β x' y' := sub_eq_zero.1 (by simpa using zero _ alike.sub_mem_core y' hy')
    rw [map_sub, moved, back, sub_self]
  obtain ⟨z, hz, generic⟩ := M.exists_generic_core V c
  by_contra nonzero
  have := (finer.trans (h.determines nonzero (kernel z hz))).rk_eq_zero
  omega

end PolynomialFactoring.Coloring
