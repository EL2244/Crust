import Shared.Cryptography.Noise.Basic

/-!
# Changes that make noisy equations no easier

Dropping equations, adding noise, making the secret uniform and adding unknowns, for search and for decision, over any
finite ring.
-/

noncomputable section
namespace Cryptography
open Complexity Matrix Function Noise
open Fintype (card)

variable {R ι ι' κ κ' : Type} [Ring R] [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] {S T a : ℕ} {ε : ℝ}

/-- A reduction between search problems that turns the instance into another by `f ξ`, and the solution back by `g ξ`, where
`ξ` is random advice. -/
theorem Noise.unpredictable_of_advice {Ξ X X' Y Y' : Type} [Bits X] [Bits X'] [Bits Y] [Bits Y'] {μ : Law (X × Y)} {t u : ℕ}
    (h : Unpredictable μ T ε) (ρ : Law Ξ) (f : Ξ → X → X') (w : Ξ → Y → Y') (g : Ξ → Y' → Y) (hf : ∀ ξ, HasCirc (f ξ) t)
    (hg : ∀ ξ, HasCirc (g ξ) u) (back : ∀ ξ y, g ξ (w ξ y) = y) (size : S + t + u ≤ T) :
    Unpredictable (ρ.bind fun ξ => μ.map fun p => (f ξ p.1, w ξ p.2)) S ε :=
  fun D hD => ρ.ex_le_const fun ξ => le_trans (μ.pr_mono fun p (e : D (f ξ p.1) = w ξ p.2) => by rw [e, back])
    (h (fun x => g ξ (D (f ξ x))) (((hg ξ).comp (hD.comp (hf ξ))).mono (by omega)))

namespace NoisyEquations
variable {P : NoisyEquations R ι κ}

/-- The equations `f i` alone. -/
def restrict (P : NoisyEquations R ι κ) (f : ι' → ι) : NoisyEquations R ι' κ :=
  ⟨P.matrix.map (·.submatrix f id), P.secret, P.error.map (· ∘ f)⟩

/-- The same equations with a further, independent error drawn from `ν`. -/
def addError (P : NoisyEquations R ι κ) (ν : Law (ι → R)) : NoisyEquations R ι κ :=
  { P with error := ν.bind fun d => P.error.map (· + d) }

variable [Bits R]

/-! ## Fewer equations -/

theorem SearchHard.restrict (h : P.SearchHard S ε) (f : ι' → ι) : (P.restrict f).SearchHard S ε :=
  fun D hD => h (fun p => D (p.1.submatrix f id, fun i => p.2 (f i))) (hD.comp_proj (by fun_prop))

theorem DecisionHard.restrict [Finite R] (h : P.DecisionHard S ε) {f : ι' → ι} (hf : Injective f) :
    (P.restrict f).DecisionHard S ε := by
  rw [DecisionHard, ← law_subvector hf]
  exact Indist.map_proj h (f := fun p => (p.1.submatrix f id, fun i => p.2 (f i))) (by fun_prop)

/-! ## More noise -/

theorem hasCirc_addError (ring : RingCirc R a) (d : ι → R) :
    HasCirc (fun p : Matrix ι κ R × (ι → R) => (p.1, p.2 + d)) (a * card ι) :=
  ((IsProj.id.fst.hasCirc (s := 0)).prodMk
    (ring.addVec (IsProj.id.snd.hasCirc (s := 0)) ((IsProj.const d).hasCirc (s := 0)))).mono (by omega)

theorem SearchHard.addError (h : P.SearchHard T ε) (ring : RingCirc R a) (ν : Law (ι → R)) (size : S + a * card ι ≤ T) :
    (P.addError ν).SearchHard S ε := by
  have key := unpredictable_of_advice h ν _ (fun _ s => s) (fun _ s => s) (hasCirc_addError ring)
    (fun _ => IsProj.id.hasCirc (s := 0)) (fun _ _ => rfl) size
  rw [SearchHard, NoisyEquations.addError, planted_mix]
  simpa only [planted, Law.bind_map, Law.map_map, add_assoc] using key

variable [Finite R]

theorem DecisionHard.addError (h : P.DecisionHard T ε) (ring : RingCirc R a) (ν : Law (ι → R))
    (size : S + a * card ι ≤ T) : (P.addError ν).DecisionHard S ε := by
  have key := Indist.bind ν fun d => Indist.map h (hasCirc_addError ring d) size
  rw [DecisionHard, sample, NoisyEquations.addError, planted_mix]
  simpa only [sample, planted, Law.prod, Law.bind_map, Law.map_map, add_assoc, unif_map, law_map, Law.bind_const,
    fun (A : Matrix ι κ R) (d : ι → R) => law_comp (law_add_right d) (Prod.mk A)] using key

/-! ## A uniform secret is the hardest -/

omit [Finite R] in
theorem hasCirc_shiftSecret (ring : RingCirc R a) (t : κ → R) :
    HasCirc (fun p : Matrix ι κ R × (ι → R) => (p.1, p.1 *ᵥ t + p.2)) (a * card ι * (2 * card κ + 1)) :=
  ((IsProj.id.fst.hasCirc (s := 0)).prodMk (ring.addVec (ring.mulVec (IsProj.id.fst.hasCirc (s := 0))
    ((IsProj.const t).hasCirc (s := 0))) (IsProj.id.snd.hasCirc (s := 0)))).mono (le_of_eq (by ring))

omit [Fintype ι] [Bits R] in
theorem planted_uniformSecret (P : NoisyEquations R ι κ) : planted { P with secret := unif _ } =
    (unif (κ → R)).bind fun t => P.planted.map fun p => ((p.1.1, p.1.1 *ᵥ t + p.1.2), t + p.2) := Law.ext' fun φ => by
  simp only [Law.ex_bind, Law.ex_map, ex_planted, ← add_assoc, ← mulVec_add]
  rw [Law.ex_comm (unif _)]
  refine Law.ex_congr _ fun A => ?_
  rw [Law.ex_comm _ P.secret, Law.ex_congr P.secret fun s =>
    ex_unif_comp (law_add_right s) fun s => P.error.ex fun e => φ ((A, A *ᵥ s + e), s), Law.ex_const]

theorem SearchHard.uniformSecret (h : P.SearchHard T ε) (ring : RingCirc R a)
    (size : S + a * card ι * (2 * card κ + 1) + a * card κ ≤ T) : SearchHard { P with secret := unif _ } S ε := by
  rw [SearchHard, planted_uniformSecret]
  exact unpredictable_of_advice h _ _ (· + ·) (fun t s => s - t) (hasCirc_shiftSecret ring)
    (fun t => ring.subVec (IsProj.id.hasCirc (s := 0)) ((IsProj.const t).hasCirc (s := 0))) add_sub_cancel_left (by omega)

theorem DecisionHard.uniformSecret (h : P.DecisionHard T ε) (ring : RingCirc R a)
    (size : S + a * card ι * (2 * card κ + 1) ≤ T) : DecisionHard { P with secret := unif _ } S ε := by
  have key := Indist.bind (unif _) fun t => Indist.map h (hasCirc_shiftSecret ring t) size
  rw [DecisionHard, sample, planted_uniformSecret]
  simpa only [sample, Law.prod, Law.bind_map, Law.map_map, unif_map, law_map, Law.bind_const,
    fun (A : Matrix ι κ R) (d : ι → R) => law_comp (law_add_left d) (Prod.mk A)] using key

/-! ## More unknowns -/

/-- The matrix `B` with column `j` of `A` written over its column `f j`. -/
def overwrite (f : κ → κ') (A : Matrix ι κ R) (B : Matrix ι κ' R) : Matrix ι κ' R := of fun i => extend f (A i) (B i)

section
variable {f : κ → κ'} {σ : Law (κ → R)} {χ : Law (ι → R)}

omit [Fintype ι] [Bits R] [Finite R] in
theorem overwrite_mulVec (hf : Injective f) (A : Matrix ι κ R) (B : Matrix ι κ' R) (s : κ → R) :
    overwrite f A B *ᵥ extend f s 0 = A *ᵥ s := by
  classical
  refine funext fun i => ((Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨f, hf⟩)) fun j _ hj => ?_).symm.trans ?_)
  · rw [extend_apply' s _ j (by simpa using hj)]
    exact mul_zero _
  · simp [overwrite, hf.extend_apply, mulVec, dotProduct]

omit [Bits R] in
theorem unif_eq_overwrite (hf : Injective f) :
    unif (Matrix ι κ' R) = (unif (Matrix ι κ' R)).bind fun B => law fun A => overwrite f A B := by
  refine (law_additive (f := fun p : Matrix ι κ' R × Matrix ι κ R => overwrite f p.2 p.1) (fun p q => ?_)
    fun B => ⟨(B, B.submatrix id f), ?_⟩).symm.trans (law_prod _)
  all_goals
    ext i j
    by_cases h : ∃ k, f k = j
    · obtain ⟨k, rfl⟩ := h
      simp [overwrite, hf.extend_apply]
    · simp [overwrite, extend_apply' _ _ j h]

omit [Ring R] [Finite R] in
theorem isProj_overwrite (f : κ → κ') (B : Matrix ι κ' R) :
    IsProj fun p : Matrix ι κ R × (ι → R) => (overwrite f p.1 B, p.2) :=
  .prodMk (isProj_matrix fun i j => (IsProj.apply j).comp
    (IsProj.extend f (IsProj.pi (isProj_entry IsProj.id.fst i)) (IsProj.const (B i)))) IsProj.id.snd

/-- Unknowns that are zero may be added, with uniform coefficients. -/
theorem SearchHard.pad (h : SearchHard ⟨unif _, σ, χ⟩ S ε) (hf : Injective f) :
    SearchHard ⟨unif _, σ.map (extend f · 0), χ⟩ S ε := by
  have key := unpredictable_of_advice h (unif _) _ (fun _ s => extend f s 0) (fun _ s j => s (f j))
    (fun B => (isProj_overwrite f B).hasCirc (s := 0)) (fun _ => IsProj.hasCirc (s := 0) (by fun_prop))
    (fun _ s => funext (hf.extend_apply s 0)) (le_refl S)
  rw [SearchHard, unif_eq_overwrite hf]
  simpa only [planted, Law.bind_bind, law_bind, Law.map_bind, Law.bind_map, Law.map_map, overwrite_mulVec hf] using key

theorem DecisionHard.pad (h : DecisionHard ⟨unif _, σ, χ⟩ S ε) (hf : Injective f) :
    DecisionHard ⟨unif _, σ.map (extend f · 0), χ⟩ S ε := by
  have key := Indist.bind (unif _) fun B => Indist.map_proj h (isProj_overwrite f B)
  rw [DecisionHard, unif_eq_overwrite hf]
  simpa only [sample_eq, Law.prod, Law.bind_bind, law_bind, Law.map_bind, Law.bind_map, Law.map_map,
    overwrite_mulVec hf] using key

end

/-! ## Independent errors -/

variable {χ : Law R}

omit [Bits R] in
theorem restrict_iid {f : ι' → ι} (hf : Injective f) : (iidEquations ι κ χ).restrict f = iidEquations ι' κ χ :=
  congrArg₂ (mk · _ ·) (law_submatrix hf injective_id) (Law.pi_map_comp _ hf)

omit [Bits R] in
theorem addError_iid (ν : Law R) :
    (iidEquations ι κ χ).addError (ν.iid ι) = iidEquations ι κ (ν.bind fun d => χ.map (· + d)) := by
  simp only [addError, iidEquations, Law.iid, Law.pi_bind, Law.pi_map]
  rfl

theorem SearchHard.fewer (h : (iidEquations ι κ χ).SearchHard S ε) (le : card ι' ≤ card ι) :
    (iidEquations ι' κ χ).SearchHard S ε := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le le
  exact restrict_iid (κ := κ) (χ := χ) f.injective ▸ h.restrict f

theorem DecisionHard.fewer (h : (iidEquations ι κ χ).DecisionHard S ε) (le : card ι' ≤ card ι) :
    (iidEquations ι' κ χ).DecisionHard S ε := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le le
  exact restrict_iid (κ := κ) (χ := χ) f.injective ▸ h.restrict f.injective

theorem SearchHard.wider (h : (iidEquations ι κ χ).SearchHard T ε) (ring : RingCirc R a) (le : card κ ≤ card κ')
    (size : S + a * card ι * (2 * card κ' + 1) + a * card κ' ≤ T) : (iidEquations ι κ' χ).SearchHard S ε := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le le
  exact (SearchHard.pad h f.injective).uniformSecret ring size

theorem DecisionHard.wider (h : (iidEquations ι κ χ).DecisionHard T ε) (ring : RingCirc R a) (le : card κ ≤ card κ')
    (size : S + a * card ι * (2 * card κ' + 1) ≤ T) : (iidEquations ι κ' χ).DecisionHard S ε := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le le
  exact (DecisionHard.pad h f.injective).uniformSecret ring size

end NoisyEquations
end Cryptography
