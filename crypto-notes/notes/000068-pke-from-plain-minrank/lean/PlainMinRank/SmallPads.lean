import PlainMinRank.Uniform
import PlainMinRank.SingleMatrices.Equivalence

/-!
# The size of the pads in Theorem 7.3

The paper keeps track of the largest pad that its proof uses, and `Uniform` does not. The bound is recovered here from Part IV:
small common-support pads give pads on single matrices, and those give common-support pads of every polynomial size.
-/

namespace PlainMinRank
open Filter Cryptography

/-- The three primitives, with pads of at most `2 ^ (L N)` rows. -/
structure Circuits.HasSmallPrimitives (𝒞 : Circuits) (κ : Constants) (L B N S : ℕ) (ε : ℝ) : Prop where
  pads : 𝒞.HasCommonSupportPads κ.ρ κ.lam N (N / B) (L * N) S ε
  planted : ∀ l, N / B ≤ l → l ≤ N → 𝒞.HasPlantedSystem κ.μ κ.γ l S ε
  hints : ∃ M ≤ 2 ^ (N / B), 𝒞.HasHintingCircuits κ.c M N S ε

theorem Circuits.HasSmallPrimitives.mono {𝒞 : Circuits} {κ : Constants} {L B N S S' : ℕ} {ε ε' : ℝ}
    (h : 𝒞.HasSmallPrimitives κ L B N S ε) (hS : S' ≤ S) (hε : ε ≤ ε') : 𝒞.HasSmallPrimitives κ L B N S' ε' where
  pads l d g even h₁ h₂ h₃ h₄ h₅ := (h.pads l d g even h₁ h₂ h₃ h₄ h₅).mono hS hε
  planted l low high := (h.planted l low high).imp fun _ h => ⟨Circuits.Indist.mono h.1 hS hε, h.2⟩
  hints := h.hints.imp fun _ h => ⟨h.1, h.2.mono hS hε⟩

/-- Small pads give large ones, with other constants. -/
theorem hasPrimitives_of_small (κ : Constants) {L : ℕ} (hL : 0 < L) :
    ∃ κ', ∀ B, 0 < B → ∃ B', B ≤ B' ∧ ∀ (𝒞 : Circuits) (f : Filter Budget) [Lossy f],
      (∀ᶠ x in f, 𝒞.HasSmallPrimitives κ L B' (Nat.log 2 x.t) x.S x.ε) →
      ∀ᶠ x in f, 𝒞.HasPrimitives κ' B (Nat.log 2 x.t) x.S x.ε := by
  obtain ⟨hρ, hlam, hc, -⟩ := κ.valid
  have hξ : 2 ≤ 48 * κ.ρ * κ.lam := by linarith [Nat.mul_le_mul hρ hlam]
  refine ⟨κ.ofMatrixPads hξ, fun B hB => ?_⟩
  obtain ⟨B₁, eq₁⟩ : ∃ B₁, B₁ = B * (4 * (48 * κ.c * (48 * κ.ρ * κ.lam) ^ 2)) := ⟨_, rfl⟩
  obtain ⟨B₂, eq₂⟩ : ∃ B₂, B₂ = B₁ * (2 ^ 38 * κ.c ^ 4 * (48 * κ.ρ * κ.lam) ^ 8) := ⟨_, rfl⟩
  have le₁ : B ≤ B₁ := eq₁ ▸ Nat.le_mul_of_pos_right _ (by positivity)
  have le₂ : B₁ ≤ B₂ := eq₂ ▸ Nat.le_mul_of_pos_right _ (by positivity)
  refine ⟨B₂, le₁.trans le₂, fun 𝒞 f _ small => ?_⟩
  have hints {B} (pos : 0 < B) (le : B ≤ B₂) :
      ∀ᶠ x in f, ∃ M ≤ 2 ^ (Nat.log 2 x.t / B), 𝒞.HasHintingCircuits κ.c M (Nat.log 2 x.t) x.S x.ε :=
    small.mono fun _ h => h.hints.imp fun _ h => ⟨h.1.trans (Nat.pow_le_pow_right two_pos (Nat.div_le_div_left le pos)), h.2⟩
  have single := hasMatrixPads_of_commonSupport hρ hlam (by omega) (hB.trans_le le₁) eq₂ (small.mono fun _ h => h.pads) hL
  have large := hasCommonSupportPads_of_matrixPads hξ hc hB eq₁ (single.and (hints (hB.trans_le le₁) le₂))
  filter_upwards [large, small, hints hB (le₁.trans le₂)] with x pads small hints
  exact ⟨pads, fun l low => small.planted l ((Nat.div_le_div_left (le₁.trans le₂) hB).trans low), hints⟩

/-- **Theorem 7.3,** with pads of at most `t ^ (15C)` rows. -/
theorem small_pads_suffice : SmallPadsSuffice := by
  intro 𝒞 κ C e hC he
  obtain ⟨κ', enlarge⟩ := hasPrimitives_of_small κ (L := 15 * C) (by omega)
  obtain ⟨B, hB, reduction⟩ := allShapesAreHard_of_primitives κ' (3 * C) he
  obtain ⟨B', le, enlarge⟩ := enlarge B hB
  obtain ⟨C₀, loss⟩ := exists_polynomial_loss (P := 𝒞.AllShapesAreHard (3 * C) e)
    (H := fun t S ε => 1 / 2 ^ unit B' t ≤ ε ∧ 𝒞.HasSmallPrimitives κ (15 * C) B' (Nat.log 2 t) S ε)
    (fun _ _ _ _ _ h hS hε => ⟨h.1.trans hε, h.2.mono hS hε⟩) fun f _ h => by
      obtain ⟨small, primitives⟩ := eventually_and.1 h
      refine reduction 𝒞 f ((small.mono fun x h => le_trans ?_ h).and (enlarge 𝒞 f primitives))
      exact one_div_pow_le_one_div_pow_of_le one_le_two (Nat.pow_le_pow_right two_pos (Nat.div_le_div_left le hB))
  exact ⟨B', C₀, hB.trans_le le, loss.mono fun t h S ε hS small pads planted hints =>
    h S ε hS (lt_of_lt_of_le (by positivity) small) ⟨small, pads, planted, hints⟩⟩

end PlainMinRank
