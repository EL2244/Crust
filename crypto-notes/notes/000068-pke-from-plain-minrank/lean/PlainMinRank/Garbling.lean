import PlainMinRank.Garbling.Reduction

/-!
# Garbling (Section 3, Lemma 8.5 and Corollary 8.6)

Many designed samples become the parts of one new instance, with a hinting circuit as the blueprint. Each wire gets a public
element, and the values of the wires are the secret.

* The terms of a gate add up to fresh noise, which shows no sign of the designed factors (`Samples.gate_sum`). So the instance is a
  noisy codeword if the hidden bit is 0, and is masked by a uniform element if it is 1 (`Samples.weighted_sum`).
* Randomness spreads from the inputs through the gates, until all public elements look uniform even to someone who knows the noise
  (`Samples.coefficients_pseudorandom`).
* The instance is made without the key (`near_reduction`), so telling the two cases apart would reveal the hidden bit.
-/

noncomputable section
namespace PlainMinRank
open Complexity Cryptography

variable {Ω₀ A K K' V V₁ V₂ : Type} [AddCommGroup A] [Fintype K] [Fintype K'] [AddCommGroup V] [Module F2 V] [Finite V]
  [AddCommGroup V₁] [AddCommGroup V₂] [Module F2 V₁] [Module F2 V₂] [Finite V₁] [Finite V₂] {𝒟 : Tests} {ε : ℝ} {M g k G : ℕ}

/-- **Lemma 8.5.** The new public elements are those of the common part, one uniform element for each wire, and those of the
gates. The secret is uniform, and the noise depends only on the common part. -/
theorem garbling {μ₀ : Law Ω₀} {σ : Ω₀ → A} {P : Ω₀ → K → V} {noise : Ω₀ → Law V} {B : V₁ →+ V₂ →+ V} {ρ : Law (K' → V)}
    (hint : 𝒟.Hint ε M g k) (gates : g + 2 * M * k ≤ G) (hP : AffineIn σ P) (input : 𝒟.HasInput ε μ₀ σ P k noise)
    (gate : 𝒟.HasGate ε μ₀ σ P B ρ) :
    𝒟.Pseudorandom ((2 * (M + G) + 1 : ℕ) * ε)
      (μ₀.bind fun x => (unif (Fin M ⊕ Fin G → V)).bind fun O => (ρ.iid (Fin G)).bind fun Ξ =>
        (garbledNoise M G (noise x) B).bind fun E => law fun s =>
          ((σ x, O, Ξ), codeword (Sum.elim (P x) (Sum.elim O (Function.uncurry Ξ))) s + E))
      (fun x => x.1) fun x => x.2 := by
  obtain ⟨Q, hidden⟩ := Garbling.exists_wirings hint gates
  obtain ⟨Ωi, μi, Z, Z₀, E, ψ, input_affine, input_eq, noise_eq, input⟩ := input
  obtain ⟨Ωg, μg, Ξ, Y, α, β, gate_affine, gate_eq, rfl, gate⟩ := gate
  obtain rfl := funext noise_eq
  let D : Garbling.Samples Ω₀ Ωi Ωg K' V V₁ V₂ k := ⟨B, Z, Z₀, E, ψ, Ξ, Y, α, β⟩
  -- Whatever the hidden bit, the garbled circuit looks like the ideal instance for that bit.
  have real_ideal (τ : F2) := Tests.Near.bind (Q τ) fun C _ => Garbling.near_ideal D μ₀ μi μg σ P C hP input_eq gate_eq
    (D.coefficients_pseudorandom C input_affine gate_affine input gate)
  have chain := ((real_ideal 0).symm.trans (Garbling.near_reduction D μ₀ μi μg σ P hidden)).trans (real_ideal 1)
  simp only [Law.bind_const, Garbling.ideal, zero_smul, add_zero, one_smul] at chain
  refine (chain.congr rfl ?_).mono (le_of_eq (by simp; ring))
  simp only [Law.bind_comm (unif V), Law.bind_bind]
  refine Law.bind_congr _ fun x => Law.bind_congr _ fun O => Law.bind_congr _ fun Ξ => Law.bind_congr _ fun E => ?_
  rw [law_bind]
  refine (Law.bind_comm _ _ _).trans (Law.bind_congr _ fun s => ?_)
  simp only [← add_assoc]
  exact law_comp (law_add_left (codeword _ s + E)) fun U => ((σ x, O, Ξ), U)

/-- The same, when the common part is just its list and the noise is independent of it. -/
theorem garbling_hides {μ₀ : Law (K → V)} {ν : Law V} {B : V₁ →+ V₂ →+ V} {ρ : Law (K' → V)} (hint : 𝒟.Hint ε M g k)
    (gates : g + 2 * M * k ≤ G) (input : 𝒟.HasInput ε μ₀ (fun P => P) (fun P => P) k fun _ => ν)
    (gate : 𝒟.HasGate ε μ₀ (fun P => P) (fun P => P) B ρ) :
    𝒟.Hides ((2 * (M + G) + 1 : ℕ) * ε) ((μ₀.prod ((unif (Fin M ⊕ Fin G → V)).prod (ρ.iid (Fin G)))).map fun x =>
      Sum.elim x.1 (Sum.elim x.2.1 (Function.uncurry x.2.2))) (garbledNoise M G ν B) := by
  refine ((garbling hint gates (.refl _) input gate).given
    (σ' := fun x => Sum.elim x.1.1 (Sum.elim x.1.2.1 (Function.uncurry x.1.2.2)))).of_eq ?_
  same_law

/-- **Corollary 8.6.** Garbling makes the public elements, the secret and the noise of a pad independent. It takes a short pad
for the inputs, and one with less noise for the gates. -/
theorem Tests.Hint.productPad {b : V₁ →+ V₂ →+ V} {k' w w' : ℕ} (hint : 𝒟.Hint ε M g k) (gates : g + 2 * M * k ≤ G)
    (input : 𝒟.Pad ε k (products b w)) (gate : 𝒟.Pad ε k' (products b w')) :
    𝒟.ProductPad ((2 * (M + G) + 1 : ℕ) * ε) (M + G + G * k') (products b (M * w + G * w')) := by
  obtain ⟨Ωi, μi, Z, ψ, E, small, input⟩ := input
  obtain ⟨Ωg, μg, Ξ, s, E', factors, gate⟩ := gate
  choose α β eq using factors
  let B : (Fin w' → V₁) →+ (Fin w' → V₂) →+ V := .mk' (fun α => .mk' (fun β => ∑ i, b (α i) (β i))
    (by simp [Finset.sum_add_distrib])) fun _ _ => by ext; simp [Finset.sum_add_distrib]
  have h := garbling_hides (μ₀ := .pure (0 : Empty → V)) (B := B) hint gates
    ⟨Ωi, μi, fun _ => Z, fun _ ω => codeword (Z ω) (ψ ω) + E ω, fun _ => E, ψ, fun _ => .const _,
      fun _ ω => ⟨0, by simp only [codeword_zero]; cancel_pairs⟩, fun _ => rfl, input.given (σ' := fun ω => ((0 : Empty → V), Z ω))⟩
    ⟨Ωg, μg, Ξ, fun _ ω => codeword (Ξ ω) (s ω) + E' ω, fun _ => α, fun _ => β, fun _ => .const _,
      fun _ ω => ⟨s ω, 0, by simp only [codeword_zero, show B (α ω) (β ω) = E' ω from (eq ω).symm]; cancel_pairs⟩, rfl,
      gate.given (σ' := fun ω => ((0 : Empty → V), Ξ ω))⟩
  refine ⟨_, _, fun x hx => ?_, h.reindex (Fintype.equivOfCardEq (by simp))⟩
  simp only [garbledNoise, plus, sumOf, Law.mem_support_bind, Law.mem_support_map, Law.mem_support_pi, mem_support_law] at hx
  obtain ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩ := hx
  choose α₁ β₁ h₁ using fun i => show y i ∈ products b w from (hy i).elim fun ω h => h.2 ▸ small ω
  choose f h₂ using hz
  convert sum_mem_products (w := M * w + G * w') b (Sum.elim (Function.uncurry α₁) fun c : Fin G × Fin w' => (f c.1).1 c.2)
    (Sum.elim (Function.uncurry β₁) fun c => (f c.1).2 c.2) (by simp) using 1
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, h₁, ← h₂, B]

/-- An input distribution whose common part is a list of uniform public elements, indexed by `K`. -/
abbrev Tests.HasUniformInput (𝒟 : Tests) (ε : ℝ) (K : Type) [Fintype K] (k : ℕ) (ν : Law V) : Prop :=
  𝒟.HasInput ε (unif (K → V)) (fun P => P) (fun P => P) k fun _ => ν

/-- **Garbling with uniform public elements** (Lemma 11.5). If the gates are noisy relations, nothing is left of the design
but the law of the inputs' noise. -/
theorem Tests.Hint.hides {B : V₁ →+ V₂ →+ V} {ν : Law V} {k' : ℕ} (hint : 𝒟.Hint ε M g k) (gates : g + 2 * M * k ≤ G)
    (input : 𝒟.HasUniformInput ε K k ν) (gate : 𝒟.NoisyRelation ε k' {E | ∃ α β, E = B α β}) :
    𝒟.Hides ((6 * (M + G) + 2 : ℕ) * ε) (unif (Fin (Fintype.card K + (M + G + G * k')) → V)) (garbledNoise M G ν B) := by
  obtain ⟨R, near, relation⟩ := gate
  have hε := near.nonneg
  have pad : 𝒟.Pseudorandom (2 * ε) R Prod.fst Prod.snd :=
    (Tests.Pseudorandom.snd (Y := Prod.fst) (Z := Prod.snd) (Tests.pseudorandom_unit_iff.2 near)).given
  have (Z : (Fin k' → V) × V) : ∃ α β s, Z ∈ R.support → codeword Z.1 s + B α β = Z.2 := by
    by_cases h : Z ∈ R.support
    · obtain ⟨_, ⟨α, β, rfl⟩, s, hs⟩ := relation Z h
      exact ⟨α, β, s, fun _ => by rw [hs, add_add_cancel_right]⟩
    · simp [h]
  choose α β s eq using this
  obtain ⟨Q, hides, hidden⟩ := hint
  obtain ⟨Ω, μ, Z, Z₀, E, ψ, h₁, h₂, h₃, input⟩ := input
  have h := garbling_hides (ε := 2 * ε) (B := B) ⟨Q, hides, hidden.mono (by linarith)⟩ gates
    ⟨Ω, μ, Z, Z₀, E, ψ, h₁, h₂, h₃, input.mono (by linarith)⟩
    ⟨_, R, Prod.fst, fun _ Z => codeword Z.1 (s Z) + B (α Z) (β Z), fun _ => α, fun _ => β, fun _ => .const _,
      fun _ Z => ⟨s Z, 0, by simp only [codeword_zero]; cancel_pairs⟩, rfl,
      .fix_left fun P _ => (pad.given (σ' := fun Z => (P, Z.1))).congr (fun _ _ => rfl) eq⟩
  -- The lists of the gates are now independent of the solution, so they can be replaced by uniform lists.
  let e : Fin (Fintype.card K + (M + G + G * k')) ≃ K ⊕ (Fin M ⊕ Fin G) ⊕ Fin G × Fin k' := Fintype.equivOfCardEq (by simp)
  let join (x : (K → V) × (Fin M ⊕ Fin G → V) × (Fin G → Fin k' → V)) (j) : V :=
    Sum.elim x.1 (Sum.elim x.2.1 (Function.uncurry x.2.2)) (e j)
  have uniform : law join = unif _ := law_of_surjective (.mk' join fun _ _ => funext fun j => by
      simp only [join, Pi.add_apply]; rcases e j with _ | _ | _ <;> rfl) fun P =>
    ⟨(fun j => P (e.symm (.inl j)), fun j => P (e.symm (.inr (.inl j))), fun v j => P (e.symm (.inr (.inr (v, j))))),
      funext fun j => by obtain ⟨_ | _ | _, rfl⟩ := e.symm.surjective j <;> simp [join, Function.uncurry]⟩
  have lists := (Tests.Near.pi fun _ : Fin G => near.map Prod.fst).process ((unif (K → V)).prod (unif (Fin M ⊕ Fin G → V)))
    (fun x Ξ => join (x.1, x.2, Ξ)) (by simp only [join]; affine)
  refine ((h.reindex e).of_near (lists.symm.congr ?_ rfl)).mono
    (by push_cast [Fintype.card_fin]; linarith [mul_nonneg M.cast_nonneg hε])
  rw [← uniform, unif_map, law_fst (fun x => x), law_id, ← unif_pi, law, ← unif_prod_unif, ← unif_prod_unif]
  rfl

end PlainMinRank
