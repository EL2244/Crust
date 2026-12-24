import MinRankToLPN.Garbling.Inputs.Construction

/-!
# The inactive pads hide the wires of low degree (Steps 2 and 3 of Section 12.4)

Fix the secret input `x`, and all samples but those whose literals are all false. This fixes the values of the cross terms at `x`. The
rest of each cross term is a combination of inactive conjunctions, so it is encrypted by the samples that are still random. These can
therefore be replaced by uniform tables, and then they add a uniform polynomial that vanishes at `x`.
-/

noncomputable section
namespace MinRankToLPN.Pads
open Complexity Cryptography PlainMinRank

variable {K B S V : Type} [Field K] [Algebra F2 K] [Fintype B] [Fintype S] [AddCommGroup V] [Module F2 V]
  {g r m k M D pads H size : ℕ}
  (L : Layout (Term g M × Fin r) B S g D pads H) (π : (Fin pads × Term g M) × Fin k ↪ Fin size) (x : Str M)

/-- Takes the inactive entries from `ξ`, and the others from `ξ₀`. -/
def ifInactive {X : Type} (ξ ξ₀ : Fin pads × Term g M → X) (p : Fin pads × Term g M) : X := if Inactive x p.2 then ξ p else ξ₀ p

/-- The inactive samples can be drawn last. -/
theorem draw_inactive_last {X Y : Type} (μ : Law X) (f : (Fin pads × Term g M → X) → Y) :
    (μ.iid _).map f = (μ.iid _).bind fun ξ₀ => (μ.iid _).map fun ξ => f (ifInactive x ξ ξ₀) := by
  have resample : ((μ.iid _).bind fun ξ₀ => (μ.iid _).map fun ξ => ifInactive x ξ ξ₀) = μ.iid (Fin pads × Term g M) :=
    Law.pi_resample (fun _ => μ) fun p : Fin pads × Term g M => Inactive x p.2
  generalize μ.iid (Fin pads × Term g M) = samples at resample ⊢
  exact (congrArg (·.map f) resample).symm

/-- Adds tables along the inactive conjunctions only. -/
def alongInactive : (Fin pads × Term g M → Cell g B S → V) →+ Str M → Fin D → V :=
  (along L).comp <| .mk' (ifInactive x · 0) fun Z Z' => funext fun p => by by_cases h : Inactive x p.2 <;> simp [ifInactive, h]

theorem alongInactive_apply (Z : Fin pads × Term g M → Cell g B S → V) : alongInactive L x Z = along L (ifInactive x Z 0) := rfl

/-- **Step 3.** Such tables can add any polynomial that vanishes at `x`. -/
theorem exists_alongInactive {p : Str M → Fin D → V} (degree : DegLE p (g + 1)) (zero : p x = 0) :
    ∃ Z, alongInactive L x Z = p := by
  obtain ⟨c, expansion⟩ := exists_expansion x p degree
  choose Z spreads using fun t => L.covers (c t)
  refine ⟨fun p => Z p.2 p.1, funext fun z => ?_⟩
  rw [expansion z, zero, zero_add, alongInactive_apply, along_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : Inactive x t
  · simp only [ifInactive, ite_eq_left h, ← Finset.smul_sum, spreads]
  · simp [ifInactive, h]

/-- The cross terms are a fixed value plus tables along the inactive conjunctions, each a function of earlier samples. -/
theorem exists_crossTables (ρ : Str g) (ξ₀ : Fin pads × Term g M → Sample K B S g r m k) :
    ∃ X : (Fin pads × Term g M → Sample K B S g r m k) → Fin pads × Term g M → Cell g B S → Fin m → K,
      (∀ p ξ ξ', (∀ p' : Fin pads × Term g M, p'.1 < p.1 → ξ p' = ξ' p') → X ξ p = X ξ' p) ∧
      ∀ ξ, crossTerms L ρ (ifInactive x ξ ξ₀) = (fun _ => crossTerms L ρ ξ₀ x) + alongInactive L x (X ξ) := by
  choose! coefficient expansion using exists_expansion (V := Cell g B S → Fin m → K) (g := g) x
  refine ⟨fun ξ p => coefficient (fun z => L.cross (constants ρ) (factorsAt (ifInactive x ξ ξ₀) z) p.1) p.2,
    fun p ξ ξ' same => congrArg (coefficient · p.2) (funext fun z => L.cross_congr _ fun u j lt => funext fun i => ?_),
    fun ξ => funext fun z => ?_⟩
  · unfold factorsAt ifInactive
    rw [same (j, i.1) lt]
  have fixed : factorsAt (ifInactive x ξ ξ₀) x = factorsAt ξ₀ x := by
    funext u j p a ℓ
    by_cases h : Inactive x p.1
    · simp only [factorsAt, literal_eq_zero (h u), zero_smul]
    · simp only [factorsAt, ifInactive, ite_eq_right h]
  rw [Pi.add_apply, alongInactive_apply, along_eq_spread, crossTerms, crossTerms, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_add, ← fixed]
  exact congrArg _ (expansion _ (degLE_cross L ρ (ifInactive x ξ ξ₀) j) z)

variable [Finite K] {𝒟 : Tests} {ε : ℝ} {μ : Law (Sample K B S g r m k)}

/-- **Step 2.** The inactive samples hide any tables `Z₀` that are added to them. -/
theorem inactive_samples_hide (pad : 𝒟.Pseudorandom ε μ Sample.vectors Sample.word) (ρ : Str g)
    (ξ₀ : Fin pads × Term g M → Sample K B S g r m k) : ∃ ν, ∀ Z₀, 𝒟.Near (Fintype.card (Fin pads × Term g M) * ε)
      (((μ.iid _).map fun ξ => inputPads L π ρ (ifInactive x ξ ξ₀)).map fun P => (P.vectors, P.opened x + alongInactive L x Z₀)) ν := by
  obtain ⟨X, earlier, cross⟩ := exists_crossTables L x ρ ξ₀
  let known := (fun _ => crossTerms L ρ ξ₀ x) + along L (ifInactive x 0 fun p => (ξ₀ p).opened x p.2)
  let view (a : (Fin pads × Term g M → Fin k → Cell g B S → Fin m → K) × (Fin pads × Term g M → Cell g B S → Fin m → K)) :=
    (publicVectors L π (ifInactive x a.1 fun p => (ξ₀ p).vectors), known + alongInactive L x a.2)
  have linear : Affine view := by
    unfold view ifInactive
    affine
  refine ⟨(((μ.iid _).map fun ξ p => (ξ p).vectors).prod (unif _)).map view, fun Z₀ => ?_⟩
  have encrypted := encrypt_earlier pad Prod.fst (fun ξ => X ξ + Z₀) fun p ξ ξ' same => congrArg (· + Z₀ p) (earlier p ξ ξ' same)
  refine (encrypted.near.map view linear).congr (Law.map_congr (μ.iid _) fun ξ => Prod.ext ?_ ?_) rfl
  · exact congrArg (publicVectors L π) (funext fun p => (apply_ite Sample.vectors _ _ _).symm)
  simp only [view, known, opened_inputPads, cross, alongInactive_apply, add_assoc, ← map_add]
  refine congrArg (fun Y => _ + along L Y) (funext fun p => ?_)
  by_cases h : Inactive x p.2
  · simp only [Pi.add_apply, Pi.zero_apply, ifInactive, ite_eq_left h, Sample.opened, ite_eq_right (h 0)]
    abel
  · simp only [Pi.add_apply, Pi.zero_apply, ifInactive, ite_eq_right h, add_zero, zero_add]

/-- The opened polynomial hides every polynomial of degree `g + 1` that vanishes at `x`. -/
theorem opened_hides (pad : 𝒟.Pseudorandom ε μ Sample.vectors Sample.word) (ρ : Str g) {p : Str M → Word K D m}
    (degree : DegLE p (g + 1)) (zero : p x = 0) :
    𝒟.Near (2 * (Fintype.card (Fin pads × Term g M) * ε)) (((μ.iid _).map (inputPads L π ρ)).map fun P => (P.vectors, P.opened x + p))
      (((μ.iid _).map (inputPads L π ρ)).map fun P => (P.vectors, P.opened x)) := by
  obtain ⟨Z, rfl⟩ := exists_alongInactive L x degree zero
  rw [draw_inactive_last x μ (inputPads L π ρ), Law.bind_map, Law.bind_map, two_mul]
  refine Tests.Near.bind (μ.iid (Fin pads × Term g M)) fun ξ₀ _ => ?_
  obtain ⟨ν, hidden⟩ := inactive_samples_hide L π x pad ρ ξ₀
  exact (hidden Z).trans ((hidden 0).symm.congr rfl (Law.map_congr _ fun P => by rw [map_zero, add_zero]))

end MinRankToLPN.Pads
