import PlainMinRank.Uniform.Circuits
import PlainMinRank.Uniform.Primitives
import PlainMinRank.Relations
import PlainMinRank.Statements.Primitives

/-!
# From the three primitives to uniform instances (Theorem 7.3)

* Pads and hinting circuits decompose a random tensor into few public tensors and narrow noise (`canDecompose_of_primitives`).
* A planted system cancels the public tensors, which leaves noisy relations (`hasRelations`).
* Designing and garbling in turn lowers the rank and makes the noise uniform (`twoSidedIsHard_of_relations`).
* The rows of the resulting families are an instance of support learning (`TwoSidedIsHard.allShapesAreHard`).
-/

namespace PlainMinRank
open Filter Complexity Cryptography Uniform

/-- **Proposition 18.3.** Uniform instances are hard under the standing assumptions: a decomposition and a planted system at
finitely many sizes between `t ^ (1 / B)` and `t`, and hinting circuits. -/
theorem allShapesAreHard_of_standing {μ γ e : ℝ} (c C : ℕ) (one : 1 < μ) (two : μ < 2) (hγ : 0 < γ) (he : 0 < e) :
    ∃ F B₀, 2 ≤ F ∧ 0 < B₀ ∧ ∀ u B, 0 < u → B = B₀ * u → ∀ (𝒞 : Circuits) (f : Filter Budget) [Lossy f],
      (∀ᶠ x in f, 1 / 2 ^ unit B x.t ≤ x.ε) →
      (∀ g, u ≤ g → g ≤ B → ∀ᶠ x in f, ∃ ρ lam c M z, (𝒞.tests x.S).CanDecompose x.ε ρ lam c M F (Nat.log 2 x.t / B * g) z) →
      (∀ g, 0 < g → g ≤ B → ∀ᶠ x in f, (𝒞.tests x.S).PlantedSystem x.ε μ γ (Nat.log 2 x.t / B * g)) →
      (∀ᶠ x in f, ∃ M ≤ unit B x.t, 𝒞.HasHintingCircuits c M (Nat.log 2 x.t) x.S x.ε) →
      ∀ᶠ x in f, 𝒞.AllShapesAreHard C e x.t x.S x.ε := by
  obtain ⟨R, L, hL, hR, cancel⟩ := hasRelations one two hγ
  -- The overhead will be `q ^ (D u)`, about `t ^ (1 / (E + 1))`. Its cube is within the margin `t ^ e`, and its `Z`-th power
  -- is above the sizes `t ^ C`.
  obtain ⟨E, hE⟩ := exists_nat_ge (3 / e)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = (E + 2) * C + 2 := ⟨_, rfl⟩
  obtain ⟨D, hD, design_and_garble⟩ := twoSidedIsHard_of_relations R c Z (by omega)
  refine ⟨8 * Z * D + R + 2, (E + 1) * D, by omega, Nat.mul_pos E.succ_pos (by omega),
    fun u B hu eq 𝒞 f _ small decompose planted hints => ?_⟩
  have hΔ : D ≤ D * u := Nat.le_mul_of_pos_right _ hu
  have hB : D * u ≤ B := by rw [eq, mul_assoc]; exact Nat.le_mul_of_pos_left _ E.succ_pos
  have := 𝒞.isRegime (by omega) small
  have relations (g) (low : u ≤ g) (high : R * g ≤ D * u) : HasRelations (𝒞.regime B f) (2 * (Z * (D * u))) (R * g) g := by
    have le : g ≤ L * g ∧ L * g ≤ R * g := ⟨Nat.le_mul_of_pos_left _ hL, Nat.mul_le_mul_right _ hR⟩
    have bits {t N} (h : unit B t = 2 ^ N) : Nat.log 2 t / B = N := Nat.pow_right_injective le_rfl h
    refine cancel _ _ g (8 * Z * D + R + 2) (by omega) (by linarith [Nat.mul_le_mul_left (8 * Z * D) low])
      (Circuits.eventually_regime.2 ((decompose g low (by omega)).mono fun x h N hN => bits hN ▸ h))
      (Circuits.eventually_regime.2 ((planted (L * g) (by omega) (by omega)).mono fun x h N hN => ?_))
    rwa [mul_left_comm, ← bits hN]
  have twoSided : TwoSidedIsHard (𝒞.regime B f) (Z * (D * u)) (D * u) :=
    design_and_garble u hu _ relations fun k low high => hasHints_of_circuits hints low (high.trans hB)
  refine twoSided.allShapesAreHard (by omega) he (by omega) ?sizes ?margin
  case sizes =>
    rw [eq, hZ]
    linarith [Nat.le_mul_of_pos_right C (show 0 < D * u by omega)]
  case margin =>
    rw [eq]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right (show 3 ≤ (E + 1) * e by linarith only [(div_le_iff₀ he).1 hE, he])
      (show (0 : ℝ) ≤ D * u by positivity)]

/-- Theorem 7.3, ignoring polynomial losses. -/
theorem allShapesAreHard_of_primitives (κ : Constants) (C : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ B, 0 < B ∧ ∀ (𝒞 : Circuits) (f : Filter Budget) [Lossy f],
      (∀ᶠ x in f, 1 / 2 ^ unit B x.t ≤ x.ε ∧ 𝒞.HasPrimitives κ B (Nat.log 2 x.t) x.S x.ε) →
      ∀ᶠ x in f, 𝒞.AllShapesAreHard C e x.t x.S x.ε := by
  obtain ⟨-, -, -, one, two, hγ⟩ := κ.valid
  obtain ⟨F, B₀, hF, hB₀, standing⟩ := allShapesAreHard_of_standing κ.c C one two hγ he
  obtain ⟨u, pos, decompose⟩ := canDecompose_of_primitives κ hF
  refine ⟨B₀ * u, Nat.mul_pos hB₀ pos, fun 𝒞 f _ h => ?_⟩
  obtain ⟨small, primitives⟩ := eventually_and.1 h
  exact standing u _ pos rfl 𝒞 f small (fun _ => decompose primitives) (fun _ => plantedSystem_of_primitives primitives)
    (primitives.mono fun _ h => h.hints)

/-- **Theorem 7.3.** -/
theorem designed_to_uniform : DesignedToUniform := by
  intro 𝒞 κ C e he
  obtain ⟨B, hB, reduction⟩ := allShapesAreHard_of_primitives κ C he
  obtain ⟨C₀, loss⟩ := exists_polynomial_loss (P := 𝒞.AllShapesAreHard C e)
    (H := fun t S ε => 1 / 2 ^ unit B t ≤ ε ∧ 𝒞.HasPrimitives κ B (Nat.log 2 t) S ε)
    (fun _ _ _ _ _ h hS hε => ⟨h.1.trans hε, h.2.mono hS hε⟩) (reduction 𝒞)
  exact ⟨B, C₀, hB, loss.mono fun t h S ε hS small primitives =>
    h S ε hS (lt_of_lt_of_le (by positivity) small) ⟨small, primitives⟩⟩

end PlainMinRank
