import EKEM.FourCodes.Experiment
import EKEM.FourCodes.Rates.Scrambling

/-! # There are only three kinds of guess

Since every code is masked again before the test sees it, and the resampled code is uniform, the probability of
acceptance depends only on whether the guess is correct, opposite or wrong. -/

noncomputable section
namespace EKEM.Rates
open QuadraticSpace

variable (B : Square → ℝ) (ν β : Fin 2)

theorem guessFrame_apply (σ : Mask (n + 1)) (c : Word) (s : Fin 3 → F) : guessFrame ν σ (c, s) =
    ((σ.apply (Fin.cons (s 0) c.1), if ν = 0 then c.2.2 else c.2.1), if ν = 0 then c.2.1 else c.2.2,
      ![6 * s 0, s 1, 6 * s 1, s 2, 6 * s 2]) := rfl

theorem mem_combine {v : Fin 3 → F} {X : Triple} {c : Word × F} : c ∈ combine v X ↔ ∃ s, (c.1, s) ∈ X ∧ v ⬝ᵥ s = c.2 :=
  ⟨by rintro ⟨p, hp, rfl⟩; exact ⟨p.2, hp, rfl⟩, fun ⟨s, hs, eq⟩ => ⟨(c.1, s), hs, Prod.ext rfl eq⟩⟩

/-- A mask and an isometry of the added block. -/
def twist (g : Mask n) (a : Isometries Block) : Word × (Fin 3 → F) →ₗ[F] Word × (Fin 3 → F) :=
  (wordIsometry g (if ν = 0 then 1 else a) (if ν = 0 then a else 1)).linear.prodMap .id

theorem move_combine_twist {ν : Fin 2} {g g' : Mask n} {a a₁ a₂ : Isometries Block} {v : Fin 3 → F} {X : Triple}
    (same : g' = g ∧ a₁ = (if ν = 0 then 1 else a) ∧ a₂ = if ν = 0 then a else 1) :
    move g' a₁ a₂ (combine v (X.comap (twist ν g a))) = combine v X := by
  rw [twist, ← same.1, ← same.2.1, ← same.2.2]
  ext c
  simp only [mem_move_isometries, mem_combine, Submodule.mem_comap, LinearMap.prodMap_apply, Orthogonal.coe_linear,
    Orthogonal.apply_inv_self, LinearMap.id_apply]

/-- The two codes of an experiment can be twisted independently. -/
theorem scrambled_twist (g g' : Mask n) (a a' : Isometries Block) (X X' : Triple) :
    scrambled B (arrange ν β (X.comap (twist ν g a)) (X'.comap (twist ν g' a'))) = scrambled B (arrange ν β X X') := by
  rw [← scrambled_scramble B (fun i j => if fromFirst ν i j then g else g',
    fun i => if ν = 0 then 1 else if i then a else a', fun j => if ν = 0 then if j then a else a' else 1)]
  refine congrArg (scrambled B) (funext₂ fun i j => ?_)
  rw [scramble, arrange, arrange]
  by_cases side : fromFirst ν i j
  · rw [ite_eq_left side (α := Triple), ite_eq_left side (α := Triple)]
    refine move_combine_twist ⟨ite_eq_left side, ?_⟩
    by_cases h : ν = 0 <;> simp_all [fromFirst]
  · rw [ite_eq_right side (α := Triple), ite_eq_right side (α := Triple)]
    refine move_combine_twist ⟨ite_eq_right side, ?_⟩
    by_cases h : ν = 0 <;> simp_all [fromFirst]

/-- A mask that fixes position 0 is a mask of the other positions. -/
theorem exists_mask_tail {N : ℕ} {τ : Mask (N + 1)} (perm : τ.perm 0 = 0) (sign : τ.negates 0 = false) :
    ∃ g : Mask N, ∀ x v, τ.apply (Fin.cons x v) = Fin.cons x (g.apply v) := by
  have (i : Fin N) : ∃ j : Fin N, j.succ = τ.perm i.succ :=
    ⟨_, Fin.succ_pred _ fun h => i.succ_ne_zero (τ.perm.injective (h.trans perm.symm))⟩
  choose π hπ using this
  have inj : π.Injective := fun i j eq => Fin.succ_injective _ (τ.perm.injective (by rw [← hπ, ← hπ, eq]))
  let g : Mask N := ⟨.ofBijective π (Finite.injective_iff_bijective.1 inj), fun i => τ.negates i.succ⟩
  refine ⟨g, fun x v => Mask.apply_eq_iff.2 (Fin.cases (by simp [perm, sign]) fun i => ?_)⟩
  rw [← hπ, Fin.cons_succ, Fin.cons_succ]
  exact (g.apply_perm v i).symm

/-- Where a mask takes position 0, and with which sign. -/
def target (σ : Mask (n + 1)) : Fin (n + 1) × Bool := (σ.perm 0, σ.negates 0)

theorem exists_twist {σ τ : Mask (n + 1)} (same : target σ = target τ) :
    ∃ g, guessFrame ν σ = guessFrame ν τ ∘ₗ twist ν g 1 := by
  obtain ⟨perm, sign⟩ := Prod.mk.inj same
  obtain ⟨g, hg⟩ := exists_mask_tail (τ := τ⁻¹ * σ) (by simp [perm]) (by simp [perm, sign])
  exact ⟨g, LinearMap.ext fun ⟨c, s⟩ => by simp [guessFrame_apply, twist, ← hg, Mask.mul_apply]⟩

/-- The probability of acceptance when both codes are the same uniform code, and the guess identifies the targets of `σ`
and `σ'`. -/
def mean (σ σ' : Mask (n + 1)) : ℝ :=
  (randomSelfDual Short).ex fun Z => scrambled B (arrange ν β (Z.comap (guessFrame ν σ)) (Z.comap (guessFrame ν σ')))

theorem mean_congr {σ σ' τ τ' : Mask (n + 1)} (same : target σ = target τ) (same' : target σ' = target τ') :
    mean B ν β σ σ' = mean B ν β τ τ' := by
  obtain ⟨g, hg⟩ := exists_twist ν same
  obtain ⟨g', hg'⟩ := exists_twist ν same'
  simp only [mean, hg, hg', Submodule.comap_comp, scrambled_twist]

theorem comap_smul (μ σ : Mask (n + 1)) (a : Isometries Block) (Z : Submodule F Short) :
    ((μ.isometry.prod a).prod (1 : Isometries Kept) • Z).comap (guessFrame ν σ) =
      (Z.comap (guessFrame ν (μ⁻¹ * σ))).comap (twist ν 1 a⁻¹) := by
  have inverse (v) : μ.isometry⁻¹ v = μ⁻¹.apply v := μ.isometry.injective (by rw [Orthogonal.apply_inv_self]; simp)
  ext ⟨c, s⟩
  by_cases h : ν = 0 <;> simp [Orthogonal.mem_smul, guessFrame_apply, twist, h, inverse, Mask.mul_apply]

theorem mean_mul (μ σ σ' : Mask (n + 1)) : mean B ν β (μ⁻¹ * σ) (μ⁻¹ * σ') = mean B ν β σ σ' := by
  refine Eq.trans ?_ (invariant_randomSelfDual ((μ.isometry.prod (1 : Isometries Block)).prod (1 : Isometries Kept)) _)
  simp only [mean, comap_smul, scrambled_twist]

/-- The mask that keeps every position in its place, and negates position 0 if `ζ`. -/
def flip (ζ : Bool) : Mask (n + 1) := ⟨.refl _, Fin.cons ζ fun _ => false⟩

/-- A correct or an opposite guess. -/
theorem mean_of_eq {σ σ' : Mask (n + 1)} (same : σ'.perm 0 = σ.perm 0) :
    mean B ν β σ σ' = mean B ν β 1 (flip (σ'.negates 0 ^^ σ.negates 0)) := by
  rw [← mean_mul B ν β σ, inv_mul_cancel]
  exact mean_congr B ν β rfl (by simp [target, flip, same])

/-- A wrong guess. -/
theorem mean_of_ne {σ σ' : Mask (n + 1)} (ne : σ'.perm 0 ≠ σ.perm 0) (j : Fin n) :
    mean B ν β σ σ' = mean B ν β 1 (pointer j.succ false) := by
  have ne : 0 ≠ (σ⁻¹ * σ').perm 0 := fun h => ne (σ.perm.symm_apply_eq.1 h.symm)
  rw [← mean_mul B ν β σ, inv_mul_cancel]
  generalize σ⁻¹ * σ' = τ at ne
  rw [← mean_mul B ν β ⟨.swap (τ.perm 0) j.succ, Fin.cons false fun _ => τ.negates 0⟩]
  exact mean_congr B ν β (by simp [target, Equiv.swap_apply_of_ne_of_ne ne j.succ_ne_zero.symm])
    (by simp [target, pointer])

end EKEM.Rates
