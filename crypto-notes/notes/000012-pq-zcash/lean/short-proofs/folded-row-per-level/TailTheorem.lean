import RealFields
/-! The tail HL as one theorem. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace JoinedRowChecks
open PolyMultLevels FoldTowerTests FoldedRowStep
variable {B F Rd Rn : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F] [AddCommGroup Rd] [Module F Rd]
  [AddCommGroup Rn] [Module F Rn]
lemma offm {α : Type} [Fintype α] {ε ε' : ℝ} {P Q : α → Prop} (h : ClaimLayer.Off ε P) (e : ε ≤ ε') (k : ∀ a, P a → Q a) :
    ClaimLayer.Off ε' Q := h.imp fun _ h => ⟨h.1.trans e, fun a ha => k a (h.2 a ha)⟩

/-- The tail HL as one theorem at two certified rows: the opening rounds, the oracle, the naming of the table, the test, sum rounds, h, (ζ, γ), g_2, points, ϱ, γ. -/
theorem HL {x : HRow} (hx : x.Holds) {l : LRow} (hl : l.Holds) (hμ : 1 ≤ l.μ) (hB : Fintype.card B = 2 ^ 64)
    (hF : Fintype.card F = 2 ^ 192) {ν n : ℕ} {Dom : Finset B} (σ : Split B B (Fin ν → Bool) x.μ)
    (θ : Basis (Fin 3) B F) (h1 : θ 0 = 1) (Z : Finset F) (hZ : #Z = 2 ^ 191)
    (hg : ∀ ζ ∈ Z, ζ ∉ Set.range (algebraMap B F)) (hD : #Dom = x.n)
    {Q Q₁ J Θ : Type} [Fintype Q] [Fintype Q₁] [Fintype J] [Fintype Θ] (pts : Q → Fin x.t → Dom) {εq : ℝ≥0}
    (cov : ∀ S : Finset Dom, #S < x.As → Pr (fun q => ∀ s, pts q s ∈ S) ≤ εq)
    (y : ClaimLayer.Layout B B J l.μ l.k₀) (idx : Fin l.w × J ≃ (Fin n → Bool)) (Z₁ : Θ ↪ ClaimLayer.Theta B F)
    (hΘ : Fintype.card Θ = 2 ^ 192 - 2 ^ 128) (Dom₁ : Finset B) (hD₁ : #Dom₁ = l.n) (pts₁ : Q₁ → Fin l.t → B)
    (hp : ∀ q i, pts₁ q i ∈ Dom₁) {ε₇ : ℝ} (h0 : 0 ≤ ε₇)
    (cov₁ : ∀ S : Finset B, #S < l.As → ClaimLayer.Pr (fun q => ∀ i, pts₁ q i ∈ S) ≤ ε₇)
    (V : Dom → F) (ω : (Fin ν → Bool) → Dual F (F[X] × Rd)) (p : (Fin ν → Bool) → Rd) (c : F) :
    ∃ f : (Fin 5 → F) → (Fin 3 → Fin 5 → F) → Table B (Fin 3 × (Fin ν → Bool)) x.H,
    (stepH x.H Z ω c (1 / 2 ^ 168) (1 / 2 ^ 132)).RBR fun o => ∀ (a : Next σ p Rn o n) (U : B → Fin l.w → B),
      (∀ T : (Fin n → Bool) → B[X], (∀ b, (T b).degree < l.k₀) → (∑ b, a.cell b (T b)).degree < x.N) →
    ClaimLayer.Off (1 / 2 ^ 132) fun s : Fin l.ℓ → F × F => ∀ v : Fin l.ℓ → F,
    (a.test θ (θ.coord 0) (fun l => X ^ (l : ℕ)) V pts (εq + (x.t + 7 : ℕ) / Fintype.card F)).RBR fun e =>
    ∀ (h : F[X]) (Φ : Θ → B[X] →+ F) (R' : Θ → Fin l.w → B[X]), h.degree < l.k₀ → (∀ ζ i, (R' ζ i).natDegree ≤ 3 * l.μ) →
      (∀ ζ g f, Φ ζ (y.lift g * f) = aeval (Z₁ ζ).1 g * Φ ζ f) →
      (∀ ζ i f, Φ ζ (R' ζ i * f) = ∑ j, eqw e.1 (idx (i, j)) * aeval (Z₁ ζ).1 (y.cmp f j)) →
    ClaimLayer.Off (1 / 2 ^ 132) fun d : Θ × (Fin l.ℓ → F) => ∀ z : B[X], z.degree < (l.μ * l.k₀ - 1 + 3 * l.μ : ℕ) →
    ClaimLayer.Off ε₇ fun q => ∀ ϱ : Fin l.t → B × B, ClaimLayer.Off (l.t / Fintype.card F) fun γ : F =>
      Φ d.1 z = h.eval (Z₁ d.1).1 → (∀ i j, algebraMap B F (pts₁ q i) ≠ (s j).1) →
      (e.2.1 (h, ∑ b, eqw e.1 b • a.rp b) - e.2.2) + ∑ i : Fin l.t, γ ^ (i + 1 : ℕ) * (algebraMap B F
        (z.eval (pts₁ q i) - ∑ a, (R' d.1 a).eval (pts₁ q i) * U (pts₁ q i) a) + (ϱ i).1 • θ 1 + (ϱ i).2 • θ 2 -
        (y.m (Z₁ d.1).1).eval (pts₁ q i) • ∑ j, d.2 j * ((∑ a, U (pts₁ q i) a • (s j).2 ^ (a : ℕ) - v j) /
          (algebraMap B F (pts₁ q i) - (s j).1))) = 0 →
      ∑ u, ω u (PolyMultLevels.fold θ fun a => (f o.χ o.π (a, u) : B[X]), p u) = c ∧
        x.As ≤ #{y : Dom | ev (σ.word θ (f o.χ o.π)) y = V y} + x.j := by
  obtain ⟨f, hf⟩ := (H_row hx hB hF).2 σ θ Z hZ hg hD V ω p c
  obtain ⟨l1, l2, l3, -⟩ := hl
  have : Nonempty Θ := Fintype.card_pos_iff.1 (by rw [hΘ]; norm_num)
  refine ⟨f, hf.mono fun o ho a U hN => offm (tailL θ (θ.coord 0) (fun l => X ^ (l : ℕ)) V a pts cov
    (fun e => by simpa using LinearMap.congr_fun e (θ 0)) y hμ idx hN rfl rfl l1 (ε := 1 / (3 * 2 ^ 132)) (by positivity)
    Z₁ Dom₁ U) (by rw [hB, hF, hD₁]; simp only [Nat.cast_pow, Nat.cast_ofNat]; exact l2) fun s hs v => ?_⟩
  obtain ⟨T, hG⟩ := hs v
  refine hG.mono fun e he h Φ R' a1 a2 a3 a4 => offm (he h Φ R' a1 a2 a3 a4) (by
    rw [hB, hΘ, hD₁, Nat.cast_sub (by norm_num)]; simp only [Nat.cast_pow, Nat.cast_ofNat]; exact l3) fun d hd z hz =>
    offm (merged_claim_sound θ h1 Dom₁ pts₁ hp h0 cov₁ s v d.2 (y.m (Z₁ d.1).1) z (R' d.1) U
      (e.2.1 (h, ∑ b, eqw e.1 b • a.rp b) - e.2.2)) le_rfl fun q hq ϱ => offm (hq ϱ) le_rfl fun γ hγ b1 b2 b3 => ?_
  have v1 := (hd z hz b1 (sub_eq_zero.1 (hγ b2 b3).1) (hγ b2 b3).2).1
  refine ⟨(ho _ v1).1, v1.1.2.2.trans ?_⟩
  rw [← card_filter_add_card_filter_not (fun y => ev (σ.word θ (f o.χ o.π)) y = V y)]
  exact add_le_add (card_le_card (monotone_filter_left _ (subset_univ _))) (ho _ v1).2

#print axioms HL
end JoinedRowChecks
