import RowLevels.FixedWordTest
import LayoutProtocol.LastStageExtraction
/-! The tail HL up to the points of the last level. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldedRowStep.FoldedRowProofs
open PolyMultLevels
variable {B F Rd : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F] [AddCommGroup Rd]
  [Module F Rd] {ν μ : ℕ} {Dom : Finset B} {σ : Split B B (Fin ν → Bool) μ} (θ : Basis (Fin 3) B F)
  (τ : F →ₗ[B] B) (Xs : Fin 4 → B[X]) (V : Dom → F) {p : (Fin ν → Bool) → Rd} {o : End F Rd ν} {n t N As : ℕ}
  {Rn : Type} [AddCommGroup Rn] [Module F Rn]

theorem tailL (x : Next σ p Rn o n) {Q : Type} [Fintype Q] (pts : Q → Fin t → Dom) {εq : ℝ≥0}
    (cov : ∀ S : Finset Dom, #S < As → Pr (fun q => ∀ s, pts q s ∈ S) ≤ εq) (hτ : τ ≠ 0)
    {J Θ : Type} [Fintype J] [Fintype Θ] {μ₁ k₀ ℓ w A₁ r δ d : ℕ} (y : ClaimLayer.Layout B B J μ₁ k₀) (hμ : 1 ≤ μ₁)
    (idx : Fin w × J ≃ (Fin n → Bool))
    (hN : ∀ T : (Fin n → Bool) → B[X], (∀ b, (T b).degree < k₀) → (∑ b, x.cell b (T b)).degree < N)
    (hδ : δ = 3 * μ₁) (hd : d = μ₁ * k₀ - 1 + δ) (hA : d + r < A₁) {ε : ℝ} (hε : 0 < ε) [Nonempty Θ]
    (Z : Θ ↪ ClaimLayer.Theta B F) (Dom₁ : Finset B) (U : B → Fin w → B) :
    ClaimLayer.Off (ClaimLayer.epsLong (Fintype.card B) #Dom₁ d A₁ r ε (((d + δ + 2 * r + w : ℕ) / Fintype.card F : ℝ) ^ ℓ))
    fun s : Fin ℓ → F × F => ∀ v : Fin ℓ → F, ∃ T : Fin w → B[X],
    (x.test θ τ Xs V pts (εq + (t + 7 : ℕ) / Fintype.card F)).RBR fun e =>
    ∀ (h : F[X]) (Φ : Θ → B[X] →+ F) (R' : Θ → Fin w → B[X]), h.degree < k₀ → (∀ ζ i, (R' ζ i).natDegree ≤ δ) →
      (∀ ζ g f, Φ ζ (y.lift g * f) = aeval (Z ζ).1 g * Φ ζ f) →
      (∀ ζ i f, Φ ζ (R' ζ i * f) = ∑ j, eqw e.1 (idx (i, j)) * aeval (Z ζ).1 (y.cmp f j)) →
    ClaimLayer.Off (ClaimLayer.bb #Dom₁ d A₁ (r + 1) / (Fintype.card B : ℝ) ^ (r + 1) + ε +
      (k₀ + 2 * r + 2 * δ : ℕ) / Fintype.card Θ)
    fun c : Θ × (Fin ℓ → F) => ∀ z : B[X], z.degree < d → Φ c.1 z = h.eval (Z c.1).1 →
      e.2.1 (h, ∑ b, eqw e.1 b • x.rp b) = e.2.2 →
      A₁ ≤ #{a ∈ Dom₁ | ClaimLayer.AgrL τ s v c.2 (y.m (Z c.1).1) (R' c.1) z a (U a)} →
      o.Valid σ θ τ Xs V p N As (∑ b, x.cell b (y.pp T (idx.symm b).1 (idx.symm b).2)) ∧
      ∀ S ⊆ {a ∈ Dom₁ | ClaimLayer.AgrL τ s v c.2 (y.m (Z c.1).1) (R' c.1) z a (U a)}, #S = A₁ →
        let K := ClaimLayer.Ker (fun j => (s j).1) (fun (i : Fin w) j => (s j).2 ^ (i : ℕ)) v U d (y.m (Z c.1).1) S
        (∃ D ≠ 0, K D) ∧ ∀ D ≠ 0, K D → ∀ i,
          (ClaimLayer.frac U (y.m (Z c.1).1) S D).2 i / (ClaimLayer.frac U (y.m (Z c.1).1) S D).1 = T i := by
  have hc : finrank B F = 3 := by rw [finrank_eq_card_basis θ, Fintype.card_fin]
  refine (ClaimLayer.LayerProofs.last_layer_knowledge y hμ (by omega) hτ (by rw [hc, hδ]) hd hA hε
    (by exact_mod_cast Fintype.card_pos) Z le_rfl Dom₁ U).mono le_rfl fun s hs v => ?_
  obtain ⟨φs, h1⟩ := hs v
  set φ := φs.getD 0 with hφ
  let T : (Fin n → Bool) → B[X] := fun b => y.pp (fun i => φ.2 i / φ.1) (idx.symm b).1 (idx.symm b).2
  refine ⟨fun i => φ.2 i / φ.1, (stepFixedWord θ τ Xs V x pts cov T (hN T fun b => y.pr_deg _)).mono
    fun e he h Φ R' a1 a2 a3 a4 => (h1 (fun i j => eqw e.1 (idx (i, j))) h Φ R' a1 a2 a3 a4).mono
      (by rw [finrank_self, one_mul, mul_add, ← add_assoc]) fun c hc z z1 z2 z3 z4 => ⟨(he ?_).1, fun S s1 s2 => ?_⟩⟩
  · obtain ⟨S, s1, s2⟩ := exists_subset_card_eq z4
    obtain ⟨φ', p1, p2, -⟩ := hc z z1 z2 S (s1.trans (filter_subset _ _)) s2 fun a ha => (mem_filter.1 (s1 ha)).2
    obtain rfl : φ = φ' := by rw [hφ, Option.mem_def.1 p1]; rfl
    rw [← z3, p2, ClaimLayer.comb, ← Fintype.sum_prod_type', ← idx.symm.sum_comp]
    simp only [T, C_mul', Prod.mk.eta, Equiv.apply_symm_apply]
  · obtain ⟨φ', p1, -, -, p3⟩ := hc z z1 z2 S (s1.trans (filter_subset _ _)) s2 fun a ha => (mem_filter.1 (s1 ha)).2
    obtain rfl : φ = φ' := by rw [hφ, Option.mem_def.1 p1]; rfl
    exact p3
end FoldedRowStep.FoldedRowProofs
