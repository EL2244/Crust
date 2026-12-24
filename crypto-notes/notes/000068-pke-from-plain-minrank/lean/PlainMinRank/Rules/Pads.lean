import PlainMinRank.Rules.Pseudorandom

/-!
# Pads (Definition 6.3)

A pad is a noisy codeword that looks uniform given its public elements. So it can be substituted for a uniform element
anywhere, and unlike a uniform element it is a linear function of a short secret, up to noise.
-/

noncomputable section
namespace PlainMinRank
open Complexity

variable {Ω A ι V W V₁ V₂ : Type} [AddCommGroup A] [Fintype ι] [AddCommGroup V] [AddCommGroup W] [AddCommGroup V₁]
  [AddCommGroup V₂]

/-- The noise of inner dimension `w` for the bilinear map `b`: sums of `w` products. -/
def products (b : V₁ →+ V₂ →+ V) (w : ℕ) : Set V := {E | ∃ (α : Fin w → V₁) (β : Fin w → V₂), E = ∑ i, b (α i) (β i)}

theorem sum_mem_products (b : V₁ →+ V₂ →+ V) (α : ι → V₁) (β : ι → V₂) {w : ℕ} (h : Fintype.card ι ≤ w) :
    ∑ i, b (α i) (β i) ∈ products b w := by
  let e : Fin w ≃ ι ⊕ Fin (w - Fintype.card ι) := Fintype.equivOfCardEq (by simp; omega)
  refine ⟨fun i => Sum.elim α 0 (e i), fun i => Sum.elim β 0 (e i), ?_⟩
  rw [Equiv.sum_comp e fun i => b (Sum.elim α 0 i) (Sum.elim β 0 i)]
  simp [Fintype.sum_sum_type]

theorem products_mono (b : V₁ →+ V₂ →+ V) {w w' : ℕ} (h : w ≤ w') : products b w ⊆ products b w' := by
  rintro _ ⟨α, β, rfl⟩
  exact sum_mem_products b α β (by simpa using h)

/-- The law of the sum of two independent samples. -/
def plus (μ ν : Law V) : Law V := μ.bind fun x => ν.map fun y => x + y

/-- The law of the sum of `n` independent samples. -/
def sumOf (n : ℕ) (ν : Law V) : Law V := (ν.iid (Fin n)).map fun x => ∑ i, x i

variable [Module F2 V] [Module F2 W]

/-- A list can be extended by zeros to any greater length. -/
theorem exists_extension (V : Type) [AddCommGroup V] [Module F2 V] {K : ℕ} (h : Fintype.card ι ≤ K) :
    ∃ f : (ι → V) → Fin K → V, Affine f ∧ ∀ A, code (f A) = code A := by
  let e : Fin K ≃ ι ⊕ Fin (K - Fintype.card ι) := Fintype.equivOfCardEq (by simp; omega)
  refine ⟨fun A k => Sum.elim A 0 (e k), by affine, fun A => le_antisymm (code_le fun k => ?_) (code_le fun i => ?_)⟩
  · dsimp only
    rcases e k with i | _
    exacts [self_mem_code A i, zero_mem _]
  · simpa using self_mem_code (fun k => Sum.elim A 0 (e k)) (e.symm (.inl i))

variable [Finite V] [Finite W]

namespace Tests

/-- There is a pad distribution with `K` public elements and noise in the given set. -/
def Pad (𝒟 : Tests) (ε : ℝ) (K : ℕ) (noise : Set V) : Prop :=
  ∃ (Ω : Type) (μ : Law Ω) (A : Ω → Fin K → V) (s : Ω → Fin K → F2) (E : Ω → V),
    (∀ ω, E ω ∈ noise) ∧ 𝒟.Pseudorandom ε μ A fun ω => codeword (A ω) (s ω) + E ω

/-- With public elements from `ρ`, a uniform secret and noise from `ν`, all independent, the noisy codeword is pseudorandom. -/
def Hides (𝒟 : Tests) (ε : ℝ) (ρ : Law (ι → V)) (ν : Law V) : Prop :=
  𝒟.Pseudorandom ε (ρ.prod ((unif (ι → F2)).prod ν)) (fun x => x.1) fun x => codeword x.1 x.2.1 + x.2.2

/-- There is a product pad distribution: its public elements, secret and noise are independent. -/
def ProductPad (𝒟 : Tests) (ε : ℝ) (K : ℕ) (noise : Set V) : Prop :=
  ∃ (ρ : Law (Fin K → V)) (ν : Law V), (∀ E ∈ ν.support, E ∈ noise) ∧ 𝒟.Hides ε ρ ν

/-- There is a noisy relation of length `K`: a pad whose public elements look uniform too. -/
def NoisyRelation (𝒟 : Tests) (ε : ℝ) (K : ℕ) (noise : Set V) : Prop :=
  ∃ P : Law ((Fin K → V) × V), 𝒟.Near ε P (unif _) ∧ ∀ Z ∈ P.support, ∃ E ∈ noise, Z.2 + E ∈ code Z.1

namespace Pad
variable {𝒟 : Tests} {ε ε' δ : ℝ} {K K' : ℕ} {noise noise' : Set V} {μ : Law Ω} {σ : Ω → A} {Y : Ω → V}

/-- How pads are made. The secret and the noise need only exist. -/
theorem of (h : 𝒟.Pseudorandom ε μ σ Y) (P : Ω → ι → V) (card : Fintype.card ι ≤ K)
    (eq : ∀ ω ∈ μ.support, ∃ E ∈ noise, Y ω + E ∈ code (P ω)) (hP : AffineIn σ P := by affine) : 𝒟.Pad ε K noise := by
  classical
  obtain ⟨f, hf, same⟩ := exists_extension V card
  have (ω : Ω) : ∃ E ∈ noise, ∃ s, ω ∈ μ.support → codeword (f (P ω)) s + E = Y ω := by
    by_cases hω : ω ∈ μ.support
    · obtain ⟨E, hE, m⟩ := eq ω hω
      obtain ⟨s, hs⟩ := (same (P ω)).ge m
      exact ⟨E, hE, s, fun _ => by rw [hs, add_add_cancel_right]⟩
    · obtain ⟨ω', hω'⟩ := μ.support_nonempty
      exact (eq ω' hω').imp fun E hE => ⟨hE.1, 0, fun m => (hω m).elim⟩
  choose E hE s hs using this
  exact ⟨Ω, μ, fun ω => f (P ω), s, E, hE, (h.given (hP.map hf)).congr (fun _ _ => rfl) hs⟩

theorem mono (h : 𝒟.Pad ε K noise) (hε : ε ≤ ε') (hK : K ≤ K') (sub : noise ⊆ noise') : 𝒟.Pad ε' K' noise' := by
  obtain ⟨Ω, μ, P, s, E, hE, h⟩ := h
  exact of (h.mono hε) P (by simpa using hK) fun ω _ => ⟨E ω, sub (hE ω), s ω, (add_add_cancel_right _ _).symm⟩

theorem nonneg (h : 𝒟.Pad ε K noise) : 0 ≤ ε := by
  obtain ⟨_, _, _, _, _, -, h⟩ := h
  exact h.nonneg

/-- Deleting or rearranging entries, or any other surjective linear map. -/
theorem image {noise' : Set W} (h : 𝒟.Pad ε K noise) (π : V →+ W) (onto : Function.Surjective π)
    (maps : ∀ E ∈ noise, π E ∈ noise') : 𝒟.Pad ε K noise' := by
  obtain ⟨Ω, μ, P, s, E, hE, h⟩ := h
  exact of (h.image π onto) (fun ω k => π (P ω k)) (by simp) fun ω _ =>
    ⟨π (E ω), maps _ (hE ω), s ω, by rw [map_add, add_add_cancel_right, map_codeword]⟩

/-- The rule (Entries-as-secret): a uniform element is a pad, if a fixed code and the noise cover the whole space. -/
theorem of_covers (P : ι → V) (card : Fintype.card ι ≤ K) (covers : ∀ x, ∃ E ∈ noise, x + E ∈ code P) : 𝒟.Pad 0 K noise :=
  of (Y := fun x : V => x) (pseudorandom_unit_iff.2 (.of_eq (μ := unif V) le_rfl rfl)) (fun _ => P) card fun x _ => covers x

/-- **Substituting a pad.** If a public linear function `Λ` of a uniform element looks uniform after noise is added, then a pad
for that element gives a pad with the same secret. -/
theorem substitute {noise' : Set W} (pad : 𝒟.Pad ε' K noise') (Λ : Ω → W →+ V) (E : Ω → V)
    (h : 𝒟.Pseudorandom ε (μ.prod (unif W)) (fun p => σ p.1) fun p => Λ p.1 p.2 + E p.1)
    (maps : ∀ ω ∈ μ.support, ∀ E' ∈ noise', Λ ω E' + E ω ∈ noise) (hΛ : ∀ T, AffineIn σ fun ω => Λ ω T) :
    𝒟.Pad (ε' + ε) K noise := by
  obtain ⟨Ω', μ', P, s, E', hE', h'⟩ := pad
  refine of (h.subst (fun ω T => Λ ω T + E ω) (fun ω ω' k => Λ ω (P ω' k)) h') (fun p k => Λ p.1 (P p.2 k)) (by simp)
    fun p hp => ⟨_, maps p.1 (Law.mem_support_prod.1 hp).1 _ (hE' p.2), s p.2, ?_⟩
  rw [map_add, map_codeword]
  cancel_pairs

end Pad

section
variable {𝒟 : Tests} {ε ε' : ℝ} {ρ ρ' : Law (ι → V)} {ν : Law V}

theorem Hides.reindex {ι' : Type} [Fintype ι'] (h : 𝒟.Hides ε ρ ν) (e : ι' ≃ ι) :
    𝒟.Hides ε (ρ.map fun P k => P (e k)) ν := by
  refine (Pseudorandom.given (σ' := fun x k => x.1 (e k)) h).of_eq ?_
  rw [← law_bijective (e.symm.arrowCongr (.refl F2)).bijective]
  same_law P s E
  exact congrArg (fun y => (fun k => P (e k), y + E)) (Equiv.sum_comp e fun k => s k • P k)

/-- The public elements of a product pad can be replaced by indistinguishable ones, since nothing else depends on them. -/
theorem Hides.of_near (h : 𝒟.Hides ε' ρ' ν) (near : 𝒟.Near ε ρ ρ') : 𝒟.Hides (2 * ε + ε') ρ ν :=
  Pseudorandom.of_near h (near.process' ((unif (ι → F2)).prod ν) fun P x => (P, codeword P x.1 + x.2))

end

end Tests
end PlainMinRank
