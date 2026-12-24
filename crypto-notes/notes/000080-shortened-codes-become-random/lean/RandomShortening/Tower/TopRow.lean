import Shared.Probability.Entropy.Mixtures
import RandomShortening.Predictors

/-!
# Entropy given the top row

A row enters a tower at the top and is carried down by independent random maps. All that matters about a layer is the
joint distribution `π` of the row `y` at that layer and the row `p` at the top. Entropies are measured given `p`. This is
a stronger demand than measuring them given the row one layer up, and it is the one that can be passed up the tower.
-/

noncomputable section

namespace RandomShortening

variable {F V W X T Ω α γ : Type}

/-- `H(f y | p)`, where `(y, p)` has the distribution `π`. -/
def topEntropy (π : Law (V × T)) (f : V → α) : ℝ := π.condEntropy (fun w => f w.1) Prod.snd

section Entropy

variable (π : Law (V × T)) (f : V → α) (f' : V → γ)

theorem topEntropy_nonneg : 0 ≤ topEntropy π f := π.condEntropy_nonneg _ _

theorem topEntropy_le_entropy : topEntropy π f ≤ ((π.map Prod.fst).map f).entropy := π.condEntropy_le_entropy _ _

variable {f f'} in
theorem topEntropy_mono (h : ∀ x y, f' x = f' y → f x = f y) : topEntropy π f ≤ topEntropy π f' :=
  π.condEntropy_mono _ _ _ _ fun _ _ _ _ e => ⟨e, h _ _⟩

/-- The chain rule. -/
theorem topEntropy_pair : topEntropy π (fun y => (f y, f' y)) =
    topEntropy π f + π.condEntropy (fun w => f' w.1) fun w => (f w.1, w.2) := π.condEntropy_pair _ _ _

theorem topEntropy_le_add : topEntropy π f ≤ topEntropy π f' + (π.map Prod.fst).condEntropy f f' := by
  have more : topEntropy π f ≤ topEntropy π fun y => (f' y, f y) := topEntropy_mono π (by grind)
  rw [topEntropy_pair] at more
  rw [Law.condEntropy_map]
  linarith [π.condEntropy_given_pair_le_fst (fun w => f w.1) (fun w => f' w.1) Prod.snd]

/-- Entropy is concave. -/
theorem ex_topEntropy_le (Γ : Law Ω) (π : Ω → Law (V × T)) :
    Γ.ex (fun b => topEntropy (π b) f) ≤ topEntropy (Γ.bind π) f := Γ.ex_condEntropy_le_condEntropy_bind π _ _

/-- If `f y` is nearly determined by `f' y`, then a message says nearly as much about `f' y` as it does about `f y`. -/
theorem topEntropy_sub_ex_le (Γ : Law Ω) (π : Ω → Law (V × T)) :
    topEntropy (Γ.bind π) f - Γ.ex (fun b => topEntropy (π b) f) ≤
      topEntropy (Γ.bind π) f' - Γ.ex (fun b => topEntropy (π b) f') + ((Γ.bind π).map Prod.fst).condEntropy f f' := by
  have parts : Γ.ex (fun b => topEntropy (π b) f') ≤ Γ.ex fun b => topEntropy (π b) fun y => (f y, f' y) :=
    Γ.ex_mono fun b => topEntropy_mono _ (by grind)
  have whole := topEntropy_le_add (Γ.bind π) (fun y => (f y, f' y)) f'
  simp only [topEntropy_pair, Law.ex_add] at parts whole
  linarith [Γ.ex_condEntropy_le_condEntropy_bind π (fun w => f' w.1) fun w => (f w.1, w.2),
    ((Γ.bind π).map Prod.fst).condEntropy_mono (fun y => (f y, f' y)) f' f f']

/-- **Equation (9.1).** For functions of a row and of something independent of it, knowing the row is at least as good
as knowing the top row. -/
theorem ex_condEntropy_le_given_top (ρ : Law Ω) (f : Ω → V → α) (f' : Ω → V → γ) :
    (π.map Prod.fst).ex (fun v => ρ.condEntropy (f · v) (f' · v)) ≤
      (ρ.prod π).condEntropy (fun w => f w.1 w.2.1) fun w => (f' w.1 w.2.1, w.2.2) := by
  rw [← Law.prod_map_swap π ρ, Law.condEntropy_map]
  exact (π.condEntropy_prod_pair_fst ρ (fun w => f w.2 w.1.1) fun w => f' w.2 w.1.1).ge.trans
    (Law.condEntropy_mono _ _ _ _ _ (by simp only [Prod.swap]; grind))

end Entropy

/-! ## One layer down -/

variable [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X]

/-- Carry the row one layer down, by an independent random map. -/
def carry (μ : Law (V →ₗ[F] W)) (π : Law (V × T)) : Law (W × T) := μ.bind fun ψ => π.map fun w => (ψ w.1, w.2)

variable (μ : Law (V →ₗ[F] W)) (π : Law (V × T))

theorem carry_map_snd : (carry μ π).map Prod.snd = π.map Prod.snd := μ.bind_const (π.map Prod.snd)

theorem bind_carry_left (Γ : Law Ω) (μ : Ω → Law (V →ₗ[F] W)) :
    (Γ.bind fun b => carry (μ b) π) = carry (Γ.bind μ) π := rfl

theorem bind_carry_right (Γ : Law Ω) (π : Ω → Law (V × T)) :
    (Γ.bind fun b => carry μ (π b)) = carry μ (Γ.bind π) := Γ.bind_comm μ _

theorem topEntropy_carry_comp (A : W →ₗ[F] X) (f : X → α) :
    topEntropy (carry (μ.map (A ∘ₗ ·)) π) f = topEntropy (carry μ π) fun y => f (A y) := rfl

/-- Equation (9.1) for the value of a random map. -/
theorem ex_entropy_le_topEntropy (f : W → α) :
    (π.map Prod.fst).ex (fun v => (μ.map fun ψ => f (ψ v)).entropy) ≤ topEntropy (carry μ π) f := by
  have := ex_condEntropy_le_given_top π μ (fun ψ v => f (ψ v)) fun _ _ => ()
  simp only [Law.condEntropy_const] at this
  exact this.trans ((μ.prod π).condEntropy_given_pair_le_snd _ _ _)

/-- The entropy that is left in the row when it is known modulo `N`. -/
def entropyInside (π : Law (V × T)) (N : Submodule F V) : ℝ := π.condEntropy Prod.fst fun w => (N.mkQ w.1, w.2)

theorem entropyInside_eq (N : Submodule F V) : entropyInside π N = topEntropy π id - topEntropy π N.mkQ := by
  have : topEntropy π id = topEntropy π fun y => (N.mkQ y, id y) :=
    le_antisymm (topEntropy_mono π (by grind)) (topEntropy_mono π (by grind))
  rw [this, topEntropy_pair, add_sub_cancel_left]
  rfl

theorem ex_condEntropy_le_entropyInside (N : Submodule F W) :
    (π.map Prod.fst).ex (fun v => μ.condEntropy (· v) fun ψ => N.mkQ (ψ v)) ≤ entropyInside (carry μ π) N :=
  ex_condEntropy_le_given_top π μ (fun ψ v => ψ v) fun ψ v => N.mkQ (ψ v)

end RandomShortening
