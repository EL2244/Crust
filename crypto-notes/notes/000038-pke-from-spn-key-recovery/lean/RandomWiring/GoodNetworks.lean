import RandomWiring.Fault
import RandomWiring.Wiring

/-!
# Almost every network has two working gadgets

This joins Section 11, where a gadget gives a fault, and Section 12, where a random wiring has two gadgets whose side
wires can be steered.
-/

namespace RandomWiring
open Filter

variable {F : Type} [Words F] {a h : ℕ}

/-- The gadget of height `H` above the wires `U` gives faults for all formulas of depth up to `H / C`, at any level. -/
def Network.CarriesFaults (N : Network F a h) (C H : ℕ) (U : Bottom a h) : Prop :=
  ∀ r ℓ μ e, 1 ≤ μ → 1 ≤ e → μ ≤ 2 ^ e → C * e ≤ H → ℓ + H ≤ r → Nonempty (Faults N r ℓ H μ e U)

/-- Both windows have gadgets that give faults, and these gadgets have controls. -/
def Network.Good (N : Network F a h) (C : ℕ) (P : Windows) : Prop :=
  ∃ U₁ U₂, N.W.HasControls P U₁ U₂ ∧ N.CarriesFaults C P.H₁ U₁ ∧ N.CarriesFaults C P.H₂ U₂

/-- For an admissible pair, a uniform wiring gives a good network with probability `1 - o(1)`. -/
theorem most_networks_are_good {S : Equiv.Perm F} {M : Matrix (Fin a) (Fin a) F} (adm : Admissible S M) :
    ∃ C, 1 ≤ C ∧ ∀ δ > 0, ∀ᶠ h in atTop, ∀ P : Windows, P.Fit (diffusion a h) →
      ((unif (Wiring a h)).pr fun W => ¬Network.Good ⟨S, M, W⟩ C P) ≤ δ := by
  obtain ⟨route, C, faults⟩ := gadget_carries_faults adm
  have carries {h H : ℕ} {W : Wiring a h} (G : Gadget W route H) : Network.CarriesFaults ⟨S, M, W⟩ (C + 1) H G.bottom :=
    fun r ℓ μ e μ_pos e_pos μ_le tall fits =>
      faults h H W G r ℓ μ e μ_pos μ_le e_pos ((Nat.mul_le_mul_right e C.le_succ).trans tall) fits
  refine ⟨C + 1, C.succ_pos, fun δ δ_pos =>
    (most_wirings_are_good adm.three_le route δ_pos).mono fun h most P fit => ?_⟩
  exact (Law.pr_mono _ fun W bad ⟨G₁, G₂, controls⟩ => bad ⟨_, _, controls, carries G₁, carries G₂⟩).trans (most P fit)

end RandomWiring
