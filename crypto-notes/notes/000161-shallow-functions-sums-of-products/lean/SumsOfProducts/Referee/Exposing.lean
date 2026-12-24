import SumsOfProducts.Referee.Bilinear

/-!
# Exposing maps (Definition 7.2)

The referee knows `y` and sees some bilinear forms in `x` and `y` under a mask `w`. The forms are exposing if this lets
the referee compute monomials in `x` and `y` up to an error of lower degree in `y`. The definitions speak of arbitrary
lists of functions `x`, `y` and `w`, so substitution (Lemma 7.1) is built in. Only the case `ρ = 0` of the paper is
needed.
-/

noncomputable section

namespace SumsOfProducts.Referee

open Set Submodule

variable {Ω I J O : Type}

/-- The referee's situation: the string `y`, the masked bits on view, and the bits that an error may depend on
freely. -/
structure Scene (Ω J : Type) where
  y : J → Ω → 𝔽₂
  masked : Set (Ω → 𝔽₂)
  hidden : Set (Ω → 𝔽₂)

namespace Scene

variable (s : Scene Ω J) {d d' : ℕ} {f g : Ω → 𝔽₂}

/-- The functions that the referee knows. -/
def visible : Space Ω := 𝒟 (range s.y ∪ s.masked)

/-- The functions of degree at most `d` in `y`. -/
def low (d : ℕ) : Space Ω := 𝒟 s.hidden * polys d (range s.y)

variable {s}

theorem polys_le_visible : polys d (range s.y) ≤ s.visible :=
  polys_le_determined.trans (determined_mono subset_union_left)

theorem polys_le_low : polys d (range s.y) ≤ s.low d := fun f hf => one_mul f ▸ mul_mem_mul one_mem_determined hf

theorem hidden_le_low : 𝒟 s.hidden ≤ s.low d := fun f hf => mul_one f ▸ mul_mem_mul hf one_mem_polys

theorem low_mono (h : d ≤ d') : s.low d ≤ s.low d' := mul_le_mul' le_rfl (polys_mono h le_rfl)

theorem low_mul_le : s.low d * s.low d' ≤ s.low (d + d') := by
  rw [low, low, low, mul_mul_mul_comm, polys_add]
  exact mul_le_mul' (mul_le_determined le_rfl le_rfl) le_rfl

theorem low_pow_le (n : ℕ) : s.low d ^ n ≤ s.low (n * d) := by
  induction n with
  | zero => exact (pow_zero _).trans_le (Submodule.one_le.2 (hidden_le_low one_mem_determined))
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mul_le_mul' ih le_rfl).trans low_mul_le

theorem mul_mem_low (hf : f ∈ s.low d) (hg : g ∈ s.low d') : f * g ∈ s.low (d + d') := low_mul_le (mul_mem_mul hf hg)

theorem prod_mem_low {ι : Type} {T : Finset ι} {f : ι → Ω → 𝔽₂} (h : ∀ i ∈ T, f i ∈ s.low d) :
    ∏ i ∈ T, f i ∈ s.low (T.card * d) :=
  low_pow_le _ (by simpa only [Finset.prod_const] using prod_mem_prod h)

/-- The referee can multiply by further bits of `y`, and the degree of the error grows by their number. -/
theorem sup_mul_polys_le : (s.visible ⊔ s.low d) * polys d' (range s.y) ≤ s.visible ⊔ s.low (d + d') := by
  rw [Submodule.sup_mul]
  exact sup_le_sup (mul_le_determined le_rfl polys_le_visible)
    ((mul_le_mul' le_rfl polys_le_low).trans low_mul_le)

end Scene

/-- A power of a space is spanned by products of its members. -/
theorem pow_le_of_prod_mem {U V : Space Ω} {n : ℕ} (h : ∀ α : Fin n → Ω → 𝔽₂, (∀ k, α k ∈ U) → ∏ k, α k ∈ V) :
    U ^ n ≤ V := by
  rw [pow_eq_span_pow_set, span_le]
  intro f hf
  obtain ⟨α, mem, rfl⟩ := mem_pow_iff_prod.1 hf
  exact h α mem

variable [Fintype I] [Fintype J]

/-- The referee sees `w + B (x, y)`. -/
def scene (B : O → I → J → 𝔽₂) (x : I → Ω → 𝔽₂) (y : J → Ω → 𝔽₂) (w : O → Ω → 𝔽₂) : Scene Ω J :=
  ⟨y, range (w + bilinear B x y), range x ∪ range w⟩

/-- Definition 7.2(a). The referee knows the product of a bit of `x` and `γ` bits of `y`, up to an error of lower
degree. -/
def Exposing (γ : ℕ) (B : O → I → J → 𝔽₂) : Prop :=
  ∀ (Ω : Type) (x : I → Ω → 𝔽₂) (y : J → Ω → 𝔽₂) (w : O → Ω → 𝔽₂) (i : I) (S : Finset J), S.card = γ →
    x i * ∏ j ∈ S, y j ∈ (scene B x y w).visible ⊔ (scene B x y w).low (γ - 1)

/-- What is left of the degree `d` when more than the fraction `1 / g` of it has been taken away. -/
def shrink (g d : ℕ) : ℕ := d - (d / g + 1)

/-- Definition 7.2(b). The referee knows a product with `g` times as many bits of `y` as of `x`, up to an error whose
degree is lower by the fraction `1 / g`. -/
def ExposingFraction (g : ℕ) (B : O → I → J → 𝔽₂) : Prop :=
  ∀ (Ω : Type) (x : I → Ω → 𝔽₂) (y : J → Ω → 𝔽₂) (w : O → Ω → 𝔽₂) (t d : ℕ), g * t ≤ d →
    polys t (range x) * polys d (range y) ≤ (scene B x y w).visible ⊔ (scene B x y w).low (shrink g d)

end SumsOfProducts.Referee
