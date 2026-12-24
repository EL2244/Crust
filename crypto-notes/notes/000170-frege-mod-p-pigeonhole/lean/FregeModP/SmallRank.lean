import FregeModP.Statements
import FregeModP.SmallRank.Lines
/-!
# Small refutations imply small rank (Section 7)

Razborov and Smolensky approximate each gate by a polynomial of low degree, and count the inputs on which some
approximation is wrong. An unsatisfiable formula has no solutions on which to count, so an error is measured by the
rank of multiplication by it.

* `SmallRank/Ranks`: disjoint events cannot all have large rank, and ranks obey the union bound.
* `SmallRank/OneGate`: so a gate has an approximation whose errors have small rank.
* `SmallRank/Approximation`: a refutation of size S has at most 2 S² error functions.
* `SmallRank/Errors` and `SmallRank/Lines`: it expresses 1 through these and the equations, in low degree.

So multiplication by 1, the natural map Q_k → Q_(k+D), has small rank as well.
-/
noncomputable section
namespace FregeModP
open ProofSystems Finset Approximation Classical
variable {p : ℕ} {Ω V : Type} {E : Equations p Ω} [E.Filtered] {F : System p} {Φ : CNF V}

/-- **A short proof is an identity of low degree (2.1).** If `𝓔` has the error functions of a refutation, then 1 is a
combination of them and the equations, of degree O(Δ). Here `j` bounds the degree of the approximate formulas. -/
theorem identity_of_refutation {α : Approximation V Ω} {𝓔 : Errors E} {c d j : ℕ} {lines : List (Formula p V)}
    (refutation : F.Refutation Φ d lines) (follows : ∀ C ∈ Φ, α.Follows E c C) (hc : c ≤ 𝓔.Δ) (hj : j ≤ 𝓔.Δ)
    (formulas : ∀ A : Formula p V, A.depth ≤ d → bit p (α.hat A) ∈ E.B j)
    (gate : ∀ Γ, (∀ g ∈ Γ, bit p g ∈ E.B j) →
      bit p (α.Z Γ) ∈ E.B 𝓔.Δ ∧ 1 - bit p (α.Z Γ) ∈ E.multiples 𝓔.Δ (bit p '' Γ))
    (errors : ∀ Γ ∈ α.gates lines, ∀ g ∈ Γ, bit p g * bit p (α.Z Γ) ∈ 𝓔.functions) :
    1 ∈ 𝓔.J (6 * F.ruleSize + 2) := by
  have isNor (Γ) (hΓ : Γ = ∅ ∨ Γ ∈ α.gates lines) : 𝓔.IsNor (α.Z Γ) Γ := by
    rcases hΓ with rfl | hΓ
    · exact ⟨(gate ∅ (by simp)).1, (gate ∅ (by simp)).2, by simp⟩
    · have := gate Γ (gate_inputs refutation.depth_le formulas hΓ).2
      exact ⟨this.1, this.2, fun g hg => Errors.error_mem (errors Γ hΓ g hg)⟩
  refine one_mem follows hc refutation (fun A hA C hC s => ?_) _ fun l hl => isNor _ (suffix_mem_gates hl)
  rcases α.operands_cases s C with single | ⟨rfl, approximated⟩
  · have degree := formulas C ((Formula.le_of_mem_subformulas hC).2.trans (refutation.depth_le A hA))
    simpa [single, inputs, has_not] using Errors.isNor_singleton (E.mono_B (has_mem degree s) hj)
  · exact approximated ▸ isNor _ (.inr (subformula_mem_gates hA hC))

/-- **Theorem 7.2**, with the constant C = 6 R + 6. -/
theorem small_rank : SmallRank := by
  intro p prime F
  have : Fact p.Prime := ⟨prime⟩
  refine ⟨6 * F.ruleSize + 6, by omega, ?_⟩
  rintro Ω _ E _ V Φ c - ⟨X, hX, follows⟩ d lines refutation k t ht D hD M hM
  set τ := (p - 1) * t
  set Δ := c * τ ^ (d + 1)
  have hτ : p - 1 ≤ τ := Nat.le_mul_of_pos_right _ ht
  have le_Δ {i} (h : i ≤ d + 1) : c * τ ^ i ≤ Δ :=
    Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by have := prime.two_le; omega) h)
  replace hD : 4 * Δ + (6 * F.ruleSize + 2) * Δ ≤ D := le_trans (le_of_eq (by ring)) hD
  -- Approximate every gate so that its errors have small rank,
  obtain ⟨Z, hZ⟩ := all_gates E (c := c) (d := d) k ht
  let α : Approximation V Ω := ⟨X, Z⟩
  have formulas (A : Formula p V) : A.depth ≤ d → bit p (α.hat A) ∈ E.B (c * τ ^ d) :=
    hat_mem hτ hX fun i hi Γ hΓ => (hZ i hi.le Γ hΓ).1
  -- and collapse the refutation into one identity.
  let errors := (α.gates lines).sigma fun Γ => Γ
  let error (e : Σ _ : Finset (Ω → Bool), Ω → Bool) := bit p e.2 * bit p (Z e.1)
  have identity := identity_of_refutation (α := α) (𝓔 := ⟨error '' errors, Δ⟩) refutation follows
    (by simpa using le_Δ (Nat.zero_le _)) (le_Δ d.le_succ) formulas
    (fun Γ hΓ => ⟨(hZ d le_rfl Γ hΓ).1, (hZ d le_rfl Γ hΓ).2.1⟩) fun Γ hΓ g hg => ⟨⟨Γ, g⟩, mem_sigma.2 ⟨hΓ, hg⟩, rfl⟩
  -- By the identity, errors account for every survivor.
  have union : E.rank k (k + D) ≤ ∑ e ∈ errors, E.mulRank (error e) k (k + 4 * Δ) :=
    E.union_bound errors error fun f hf annihilated => E.mono_I
      (Errors.test_of_annihilated identity hf (Nat.le_add_right ..) (Set.forall_mem_image.2 annihilated))
      (by dsimp only; omega)
  calc p ^ t * E.rank k (k + D)
      ≤ ∑ Γ ∈ α.gates lines, p ^ t * ∑ g ∈ Γ, E.mulRank (bit p g * bit p (Z Γ)) k (k + 4 * Δ) := by
        grw [union, sum_sigma, mul_sum]
    _ ≤ ∑ _Γ ∈ α.gates lines, proofSize lines * M := sum_le_sum fun Γ hΓ => by
        obtain ⟨few, degree⟩ := gate_inputs refutation.depth_le formulas hΓ
        exact (hZ d le_rfl Γ degree).2.2.trans (Nat.mul_le_mul few (hM (k + 2 * Δ) (mem_Icc.2 (by omega))))
    _ ≤ 2 * proofSize lines * (proofSize lines * M) := by grw [sum_const, smul_eq_mul, card_gates]
    _ = 2 * proofSize lines ^ 2 * M := by ring

end FregeModP
