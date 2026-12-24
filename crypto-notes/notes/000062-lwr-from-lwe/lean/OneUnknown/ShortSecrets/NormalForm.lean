import OneUnknown.Background.Elimination

/-!
# The normal form of LWE (Lemma 7.1)

Solve `n` of the samples for the secret, and substitute the result into the others. The errors of the `n` samples become
the new secret.
-/

noncomputable section
namespace OneUnknown
open Matrix
open Fintype (card)

/-- Give the answer drawn from `μ` if `ok` holds, and otherwise reject. -/
def rejectUnless (ok : Bool) (μ : Law Bool) : Law Bool := μ.map (ok && ·)

theorem mass_rejectUnless (ok : Bool) (μ : Law Bool) :
    (rejectUnless ok μ).mass true = if ok then μ.mass true else 0 := by
  cases ok <;> simp [rejectUnless, Law.mass_pure]

variable {n g q : ℕ} [NeZero q] {ι : Type} [Fintype ι]

/-- The samples `(C, C b₁ + b₂)` with `C = -A₂ B`, where `B` inverts the matrix of the samples with labels `b₁`. -/
def substitute (B : Matrix (Fin n) (Fin n) (ZMod q)) (b₁ : Fin n → ZMod q) (x : Samples ι (Fin n) q) :
    Samples ι (Fin n) q :=
  let C := -(x.1 * B)
  (C, C *ᵥ b₁ + x.2)

/-- Equation (7.2): the new samples have the secret `e₁`, and their matrix is uniform. -/
theorem substitute_samples {A : Matrix (Fin (g + n)) (Fin n) (ZMod q)} (ok : (eliminate A).succeeded)
    (χ : Law (ι → ZMod q)) (s : Fin n → ZMod q) (e₁ : Fin (g + n) → ZMod q) :
    (samples χ s).map (substitute (eliminate A).inverse ((A *ᵥ s + e₁) ∘ (eliminate A).rows)) =
      samples χ (e₁ ∘ (eliminate A).rows) := by
  refine Law.ext' fun F => ?_
  let C (A₂ : Matrix ι (Fin n) (ZMod q)) := -(A₂ * (eliminate A).inverse)
  have bijective : Function.Bijective C := Finite.injective_iff_bijective.1 <|
    Function.LeftInverse.injective (g := fun C : Matrix ι (Fin n) (ZMod q) => -C * A.submatrix (eliminate A).rows id)
        fun A₂ => by
      simp [C, Matrix.mul_assoc, eliminate_inverse_mul ok]
  have labels (A₂) : C A₂ *ᵥ ((A *ᵥ s) ∘ (eliminate A).rows) = -(A₂ *ᵥ s) := by
    rw [neg_mulVec, ← mulVec_mulVec, eliminate_solves ok]
  calc 𝔼 A₂ : _, 𝔼 e ← χ, F (C A₂, C A₂ *ᵥ ((A *ᵥ s) ∘ (eliminate A).rows + e₁ ∘ (eliminate A).rows) + (A₂ *ᵥ s + e))
    _ = 𝔼 A₂ : _, 𝔼 e ← χ, F (C A₂, C A₂ *ᵥ (e₁ ∘ (eliminate A).rows) + e) := by
      fix A₂ e
      rw [mulVec_add, labels]
      congr 2
      abel
    _ = _ := ex_unif_comp (law_bijective bijective) fun C => 𝔼 e ← χ, F (C, C *ᵥ (e₁ ∘ (eliminate A).rows) + e)

theorem ex_iid_comp {α κ κ' : Type} [Finite κ] [Finite κ'] (μ : Law α) {f : κ' → κ} (h : Function.Injective f)
    (F : (κ' → α) → ℝ) : 𝔼 e ← μ.iid κ, F (e ∘ f) = 𝔼 e ← μ.iid κ', F e :=
  congrArg (·.ex F) (Law.pi_map_comp (fun _ => μ) h)

/-- The reduction for decision. It rejects if elimination fails on the first block. -/
def normalize (D : Solver (Samples ι (Fin n) q) Bool) (x : Samples (Fin (g + n)) (Fin n) q × Samples ι (Fin n) q) :
    Law Bool :=
  let E := eliminateWith x.1.1 x.1.2
  rejectUnless E.1 (D (substitute E.2.2 E.2.1 x.2))

/-- Rejection does not depend on the labels, so it only multiplies the probability of accepting by that with which
elimination succeeds. -/
theorem accepts_normalize (D : Solver (Samples ι (Fin n) q) Bool) (ψ : Law (ZMod q))
    (χ : Law (ι → ZMod q)) (s : Fin n → ZMod q) :
    (twoBlocks (ψ.iid (Fin (g + n))) χ s).ex (accepts (normalize D)) =
      spanProbability q n g * ((ψ.iid (Fin n)).bind (samples χ)).ex (accepts D) := by
  rw [← pr_eliminate, Law.pr_eq, ← Law.ex_mul_const]
  refine Law.ex_congr (unif _) fun A => ?_
  show 𝔼 e₁ ← ψ.iid _, 𝔼 y ← (samples χ s).map (substitute (eliminate A).inverse ((A *ᵥ s + e₁) ∘ (eliminate A).rows)),
    (rejectUnless (eliminate A).succeeded (D y)).mass true = _
  simp only [mass_rejectUnless]
  split_ifs with ok
  · simp only [substitute_samples ok, one_mul]
    exact ex_iid_comp ψ (eliminate_rows_injective A) fun s' => (samples χ s').ex (accepts D)
  · simp

/-- **Lemma 7.1**, for decision and for any modulus. -/
theorem normal_form (ψ : Law (ZMod q)) (χ : Law (ι → ZMod q)) :
    Reduces (decision (unif (Fin n → ZMod q)) (twoBlocks (ψ.iid (Fin (g + n))) χ))
      (decision (ψ.iid (Fin n)) (samples χ))
      ⟨q, 10 * n * (g + n) * (n + 2) + card ι * (2 * n + 1) * (n + 2) + 2, 1, 1⟩
      fun ε => ε / spanProbability q n g := by
  refine .intro normalize (by program [eliminateWith_steps]; cost) fun D ε h => ?_
  have random := accepts_normalize (g := g) D (unif _) (unif _) 0
  simp only [← unif_fun, twoBlocks_unif, Law.ex_bind, samples_unif, Law.ex_const] at random
  rw [decision, versusUniform, distinguish_eq, Law.ex_bind] at h
  simp only [accepts_normalize, Law.ex_const] at h
  rwa [random, ← mul_sub, abs_mul, abs_of_pos spanProbability_pos, ← le_div_iff₀' spanProbability_pos] at h

/-- The reduction for search. The new secret `e₁` gives the old one, `B (b₁ - e₁)`. -/
def normalizeSearch (D : Solver (Samples ι (Fin n) q) (Fin n → ZMod q))
    (x : Samples (Fin (g + n)) (Fin n) q × Samples ι (Fin n) q) : Law (Fin n → ZMod q) :=
  let E := eliminateWith x.1.1 x.1.2
  (D (substitute E.2.2 E.2.1 x.2)).map fun e₁ => E.2.2 *ᵥ (E.2.1 - e₁)

/-- **Lemma 7.1**, for search. -/
theorem normal_form_search (ψ : Law (ZMod q)) (χ : Law (ι → ZMod q)) :
    Reduces (search (unif (Fin n → ZMod q)) (twoBlocks (ψ.iid (Fin (g + n))) χ)) (search (ψ.iid (Fin n)) (samples χ))
      ⟨q, 11 * n * (g + n) * (n + 2) + (card ι + 1) * (2 * n + 1) * (n + 2), 1, 1⟩
      fun ε => ε / spanProbability q n g := by
  refine .intro normalizeSearch (by program [eliminateWith_steps]; cost) fun D ε h => ?_
  rw [le_div_iff₀' spanProbability_pos, ← pr_eliminate, Law.pr_eq, ← Law.ex_mul_const]
  refine le_trans (Law.const_le_ex _ fun s => Law.ex_mono (unif _) fun A => ?_) h
  split_ifs with ok
  · rw [one_mul, search, ← ex_iid_comp ψ (eliminate_rows_injective A)]
    refine Law.ex_mono (ψ.iid _) fun e₁ => ?_
    rw [← substitute_samples ok χ s]
    exact mass_le_mass_map _
      (fun y => (eliminate A).inverse *ᵥ ((A *ᵥ s) ∘ (eliminate A).rows + e₁ ∘ (eliminate A).rows - y))
      (by rw [add_sub_cancel_right, eliminate_solves ok])
  · rw [zero_mul]
    exact Law.ex_nonneg (ψ.iid _) _ fun _ => Law.ex_nonneg (samples χ s) _ fun _ =>
      Law.mass_nonneg (normalizeSearch D _) _

end OneUnknown
