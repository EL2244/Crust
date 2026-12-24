import TestableCodes.Construction.Torus
import TestableCodes.Construction.TwoSided

/-!
# Windows (Definition 4.2)

A window consists of everything reachable from an element `g` by two given kinds of step. Two directions on the same
side span a coset of a Heisenberg group, where the constraints of `ℬ` apply. A direction on the left and one on the
right span the squares of Figure 3.
-/

noncomputable section

namespace TestableCodes

/-- The `15` types of window. -/
inductive WindowType
  /-- The left cosets `g Hₖ`. -/
  | left (k : ZMod 3)
  /-- The right cosets `Hₖ g`. -/
  | right (k : ZMod 3)
  /-- The double cosets `Uᵢ g Uⱼ`. -/
  | square (i j : ZMod 3)
  deriving Fintype, Nonempty

theorem WindowType.card_eq : Fintype.card WindowType = 15 := rfl

variable {F : Type} [Field F] {r ν : ℕ} {δ : ℝ} {t : WindowType} {g a : G F ν}

/-- The elements of the window at `g`, indexed by `F³`. A double coset does not need the third coordinate. -/
def WindowType.point : WindowType → G F ν → (Fin 3 → F) → G F ν
  | left k, g, x => g * heis k x
  | right k, g, x => (heis k x)⁻¹ * g
  | square i j, g, x => u i (x 0) * g * u j (x 1)

/-- The **window** of type `t` at `g`. As `g` moves, the window slides with it. -/
def window (t : WindowType) (g : G F ν) : Set (G F ν) := .range (t.point g)

theorem mem_window_self (t : WindowType) (g : G F ν) : g ∈ window t g :=
  ⟨0, by cases t <;> simp [WindowType.point]⟩

theorem square_mem_window (i j : ZMod 3) (g : G F ν) (x y : F) : u i x * (g * u j y) ∈ window (.square i j) g :=
  ⟨![x, y, 0], mul_assoc ..⟩

theorem step_mul_mem_window (i j : ZMod 3) (g : G F ν) (x : F) : u i x * g ∈ window (.square i j) g := by
  simpa using square_mem_window i j g x 0

theorem mul_step_mem_window (i j : ZMod 3) (g : G F ν) (y : F) : g * u j y ∈ window (.square i j) g := by
  simpa using square_mem_window i j g 0 y

/-- The torus maps windows to windows. -/
theorem smul_mem_window (ha : a ∈ window t g) (τ : Torus F) : τ • a ∈ window t (τ • g) := by
  obtain ⟨x, rfl⟩ := ha
  cases t with
  | left k | right k =>
    obtain ⟨c, hc⟩ := smul_heis (ν := ν) τ k
    exact ⟨c * x, by simp only [WindowType.point, smul_mul', smul_inv', hc]⟩
  | square i j => simpa only [WindowType.point, smul_mul', smul_u, mul_assoc] using square_mem_window i j (τ • g) _ _

variable [Fintype F] [Alphabet F] (Λ : LocalCodes F r δ) {f : G F ν → F}

/-- A word of `ℬ` that is nonzero somewhere in `Uᵢ g Uⱼ` has few zeros on one line of steps on the right, and then on
the lines of steps on the left through its nonzero points. -/
theorem LocalCodes.few_zeros_on_square (hf : f ∈ Λ.twoSided ν) {i j : ZMod 3} {x₀ y₀ : F}
    (nonzero : f (u i x₀ * g * u j y₀) ≠ 0) :
    ((unif (Fin 3 → F)).pr fun x => f (u i (x 0) * g * u j (x 1)) = 0) ≤ 2 * δ := by
  obtain ⟨k, hi, hj⟩ := exists_ne_ne i j
  obtain ⟨left, right⟩ := Λ.mem_twoSided.1 hf k
  have first : ((unif (Fin 3 → F)).pr fun x => f (u i x₀ * g * u j (x 1)) = 0) ≤ δ := by
    rw [pr_unif_comp (law_apply (K := fun _ : Fin 3 => F) 1) fun y => f (u i x₀ * g * u j y) = 0]
    exact Λ.few_zeros_on_line left hj nonzero
  have across {b : G F ν} (hb : f (u i x₀ * b) ≠ 0) : ((unif F).pr fun x => f (u i x * b) = 0) ≤ δ := by
    have mirror (x : F) : u i x * b = (b⁻¹ * u i x)⁻¹ := by rw [mul_inv_rev, inv_inv, ← u_neg, CharTwo.neg_eq]
    simp only [mirror] at hb ⊢
    exact Λ.few_zeros_on_line (Λ.mem_right.1 right) hi hb
  have second : ((unif (Fin 3 → F)).pr fun x =>
      f (u i x₀ * g * u j (x 1)) ≠ 0 ∧ f (u i (x 0) * g * u j (x 1)) = 0) ≤ δ := by
    -- Fix `x 1`, and let `x 0` vary.
    refine (isPart_update (K := fun _ : Fin 3 => F) 0).pr_le fun x => ?_
    by_cases hx : f (u i x₀ * (g * u j (x 1))) = 0
    · simpa [mul_assoc, hx] using Λ.δ_pos.le
    · simpa [mul_assoc, hx] using across hx
  rw [two_mul]
  refine le_trans ?_ (add_le_add first second)
  exact Law.pr_le_add _ fun x zero => (em _).imp_right (⟨·, zero⟩)

/-- A word of `ℬ` vanishes on all of a window, or on at most a fraction `2 δ` of it. -/
theorem LocalCodes.few_zeros_on_window (hf : f ∈ Λ.twoSided ν) (ha : a ∈ window t g) (nonzero : f a ≠ 0) :
    ((unif (Fin 3 → F)).pr fun x => f (t.point g x) = 0) ≤ 2 * δ := by
  obtain ⟨x₀, rfl⟩ := ha
  have constraints := Λ.mem_twoSided.1 hf
  have double : δ ≤ 2 * δ := by linarith [Λ.δ_pos]
  cases t with
  | left k => exact (Λ.few_zeros ((constraints k).1 g) nonzero).trans double
  | right k =>
    have local_word : (fun x => f ((heis k x)⁻¹ * g)) ∈ Λ.code k := by
      simpa only [mul_inv_rev, inv_inv] using Λ.mem_right.1 (constraints k).2 g⁻¹
    exact (Λ.few_zeros local_word nonzero).trans double
  | square i j => exact Λ.few_zeros_on_square hf nonzero

end TestableCodes
