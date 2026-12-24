import Froberg.TwoConstructions.ModuleToMap.Rescaling
/-!
# The line degenerates to a chain of lines

Step 3 of Proposition 9.2. Let the matrices vary at very different scales of t, and reweight the powers of t so that
each block matches one scale. In the limit the blocks can be counted one at a time, and in each of them only one matrix
still depends on t. The paper separates all the blocks at once. Here they are split off one by one.
-/
namespace Froberg.Dual
open Module
universe u

variable {F : Type u} [Field F]
variable {M : Type u} [AddCommGroup M] [Module F M]

/-- The case of two blocks. The exponents `e₁` and `e₂` describe the same matrices in the coordinates t and st. For
general `s` there are no more solutions than on the two limits together. -/
theorem degenerate_to_two_lines [Infinite F] {Λ : Type} {g : ℕ} (T : Submodule F M) [FiniteDimensional F T]
    (Y : Λ → Fin (g + 1) → End F M) (S : Finset Λ) (d : Λ → ℕ) (o c₁ c₂ : ℕ) (ω : Λ → Fin (g + 1) → F)
    (e₁ e₂ : Λ → Fin (g + 1) → ℕ) (he : ∀ l, ∃ κ : ℕ, ∀ b, e₂ l b + b.1 = κ + e₁ l b) :
    ∃ s : F, s ≠ 0 ∧ solutionDim T Y o (c₁ + c₂) S d (fun l b => s ^ e₁ l b * ω l b) ≤
      solutionDim T Y o c₁ S d (fun l b => 0 ^ e₂ l b * ω l b) +
      solutionDim T Y (o + c₁) c₂ S d (fun l b => 0 ^ e₁ l b * ω l b) := by
  -- Write the equations in both coordinates, as in (10.4). Together they are a polynomial system in s.
  obtain ⟨f, left, right⟩ : ∃ f : F → {l // l ∈ S} ⊕ {l // l ∈ S} → End F (ℕ → M),
      (∀ s l φ, f s (.inl l) φ = (weighted (Y l.1) (fun b => s ^ e₁ l.1 b * ω l.1 b) ^ d l.1)
        (reweight (fun a => s ^ (o + c₁ - a)) φ)) ∧
      (∀ s l φ, f s (.inr l) φ = (weighted (Y l.1) (fun b => s ^ e₂ l.1 b * ω l.1 b) ^ d l.1)
        (reweight (fun a => s ^ (a - (o + c₁))) φ)) :=
    ⟨fun s => Sum.elim
      (fun l => weighted (Y l.1) (fun b => s ^ e₁ l.1 b * ω l.1 b) ^ d l.1 *
        reweight fun a => s ^ (o + c₁ - a))
      (fun l => weighted (Y l.1) (fun b => s ^ e₂ l.1 b * ω l.1 b) ^ d l.1 *
        reweight fun a => s ^ (a - (o + c₁))), fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have general := eventually_dim_jointKernel_le (supportedOn (Finset.Ico o (o + (c₁ + c₂))) T) f (by
    rintro (l | l) φ hφ
    · exact (isPolynomial_weighted_pow (Y l.1) (ω l.1) (e₁ l.1) (fun a => o + c₁ - a) (d l.1) hφ.2).congr
        fun s => (left s l φ).symm
    · exact (isPolynomial_weighted_pow (Y l.1) (ω l.1) (e₂ l.1) (fun a => a - (o + c₁)) (d l.1) hφ.2).congr
        fun s => (right s l φ).symm) 0
  obtain ⟨s, hs, hD⟩ := ((Filter.eventually_cofinite_ne (0 : F)).and general).exists
  refine ⟨s, hs, le_trans ?_ (hD.trans ?_)⟩
  -- For s ≠ 0, every solution of the original system gives a solution of this one.
  · have hinv : ∀ φ : ℕ → M,
        reweight (fun a => s ^ (o + c₁ - a)) (reweight (fun a => (s ^ (o + c₁ - a))⁻¹) φ) = φ :=
      fun φ => funext fun a => by
        rw [reweight_apply, reweight_apply, smul_smul,
          mul_inv_cancel₀ (pow_ne_zero _ hs), one_smul]
    rw [solutionDim_eq]
    refine dim_le_of_injective (reweight fun a => (s ^ (o + c₁ - a))⁻¹)
      (fun φ hφ => ?_) fun φ _ h0 => by rw [← hinv φ, h0, map_zero]
    obtain ⟨supported, solves⟩ := mem_moduloPowers.1 hφ
    refine mem_jointKernel.2 ⟨mem_supportedOn.2 ⟨fun a => T.smul_mem _ (supported.1 a), fun a ha => ?_⟩, ?_⟩
    · rw [reweight_apply, supported.2 a ha, smul_zero]
    rintro (l | l)
    · rw [left, hinv]
      exact solves l.1 l.2
    · have e : reweight (fun a => s ^ (a - (o + c₁))) (reweight (fun a => (s ^ (o + c₁ - a))⁻¹) φ) =
          reweight (fun a => s ^ a * (s ^ (o + c₁))⁻¹) φ := funext fun a => by
        rw [reweight_apply, reweight_apply, reweight_apply, smul_smul]
        refine congrArg (· • φ a) ?_
        rw [← div_eq_mul_inv, ← div_eq_mul_inv,
          div_eq_div_iff (pow_ne_zero _ hs) (pow_ne_zero _ hs), ← pow_add, ← pow_add]
        exact congrArg (s ^ ·) (by omega)
      obtain ⟨κ, hz⟩ := he l.1
      rw [right, e]
      refine weighted_pow_reweight (Y l.1) _ (s ^ κ) (fun a b => ?_) _ φ (solves l.1 l.2)
      have h : s ^ e₂ l.1 b * s ^ b.1 = s ^ κ * s ^ e₁ l.1 b := by rw [← pow_add, ← pow_add, hz]
      generalize (s ^ (o + c₁))⁻¹ = q
      linear_combination (ω l.1 b * s ^ a * q) * h
  -- For s = 0, a solution restricts to one on the second block. If that vanishes, it is a solution on the first.
  · rw [solutionDim_eq, solutionDim_eq]
    refine dim_le_add _ _ _ (reweight fun a => (0 : F) ^ (o + c₁ - a)) (fun φ hφ h0 => ?_) fun φ hφ => ?_
    · obtain ⟨supported, solves⟩ := mem_jointKernel.1 hφ
      have hz : ∀ a, o + c₁ ≤ a → φ a = 0 := fun a ha => by
        have h := congrFun h0 a
        rwa [reweight_apply, Nat.sub_eq_zero_of_le ha, pow_zero, one_smul] at h
      have e : reweight (fun a => (0 : F) ^ (a - (o + c₁))) φ = φ := funext fun a => by
        rw [reweight_apply]
        rcases le_total (o + c₁) a with ha | ha
        · rw [hz a ha, smul_zero]
        · rw [Nat.sub_eq_zero_of_le ha, pow_zero, one_smul]
      refine mem_moduloPowers.2 ⟨mem_supportedOn.2 ⟨supported.1, fun a ha => ?_⟩, fun l hl => ?_⟩
      · by_cases h : o + c₁ ≤ a
        · exact hz a h
        · exact supported.2 a (by rw [Finset.mem_Ico] at ha ⊢; omega)
      · have h := solves (.inr ⟨l, hl⟩)
        rwa [right, e] at h
    · obtain ⟨supported, solves⟩ := mem_jointKernel.1 hφ
      refine mem_moduloPowers.2 ⟨mem_supportedOn.2 ⟨fun a => T.smul_mem _ (supported.1 a), fun a ha => ?_⟩,
        fun l hl => (left 0 ⟨l, hl⟩ φ).symm.trans (solves _)⟩
      rw [reweight_apply]
      by_cases h : o + c₁ ≤ a
      · rw [supported.2 a (by rw [Finset.mem_Ico] at ha ⊢; omega), smul_zero]
      · rw [zero_pow (by omega), zero_smul]

/-- Split off the block of Yᵢ, to the left of the blocks of the matrices with indices in `A`. The scale of t in Yₗ
is `t l`, and it is zero for the matrices that have no block yet. -/
theorem degenerate_one_more_line [Infinite F] {Λ : Type} [DecidableEq Λ] {g : ℕ} (T : Submodule F M)
    [FiniteDimensional F T] (Y : Λ → Fin (g + 1) → End F M) (S : Finset Λ) (d : Λ → ℕ) (o c₁ c₂ : ℕ) {A : Finset Λ}
    {i : Λ} (hi : i ∉ A) {t : Λ → F} (ht : ∀ l, t l = 0 ↔ l ∉ A) :
    ∃ t' : Λ → F, (∀ l, t' l = 0 ↔ l ∉ insert i A) ∧
      solutionDim T Y o (c₁ + c₂) S d (fun l b => t' l ^ b.1) ≤
        solutionDim T Y o c₁ S d (onlyVaries F g i fun l => decide (l ∈ A)) +
        solutionDim T Y (o + c₁) c₂ S d (fun l b => t l ^ b.1) := by
  obtain ⟨s, hs, hw⟩ := degenerate_to_two_lines T Y S d o c₁ c₂ (fun l b => if l = i then 1 else t l ^ b.1)
    (fun l b => if l ∈ A then 0 else b.1) (fun l b => if l ∈ A then g - b.1 else 0) (fun l => by
      by_cases hl : l ∈ A
      · exact ⟨g, fun b => by rw [ite_eq_left hl, ite_eq_left hl]; omega⟩
      · exact ⟨0, fun b => by rw [ite_eq_right hl, ite_eq_right hl]⟩)
  have hω : ∀ (s : F) (l : Λ) (b : ℕ), s ^ (if l ∈ A then 0 else b) *
      (if l = i then 1 else t l ^ b) = (if l = i then s else t l) ^ b := by
    intro s l b
    by_cases hl : l = i
    · rw [ite_eq_left hl, ite_eq_left hl, ite_eq_right (by rwa [hl]), mul_one]
    rw [ite_eq_right hl, ite_eq_right hl]
    by_cases hA : l ∈ A
    · rw [ite_eq_left hA, pow_zero, one_mul]
    · rw [ite_eq_right hA, (ht l).2 hA, ← mul_pow, mul_zero]
  have h0 : ∀ l, (if l = i then 0 else t l) = t l := fun l => by
    by_cases hl : l = i
    · rw [ite_eq_left hl, hl, (ht i).2 hi]
    · rw [ite_eq_right hl]
  simp only [hω, h0] at hw
  refine ⟨fun l => if l = i then s else t l, fun l => ?_,
    hw.trans (add_le_add (solutionDim_le_of_smul T Y o c₁ S d fun l => ?_) le_rfl)⟩
  · by_cases hl : l = i
    · simp only [hl, ite_true, hs, Finset.mem_insert_self, not_true_eq_false]
    · simp only [hl, ite_false, Finset.mem_insert, false_or, ht]
  unfold onlyVaries
  by_cases hl : l = i
  · exact ⟨1, fun b => by simp only [hl, ite_true, ite_eq_right hi, pow_zero, mul_one]⟩
  by_cases hA : l ∈ A
  · refine ⟨(t l ^ g)⁻¹, fun b => ?_⟩
    simp only [ite_eq_right hl, decide_eq_true_eq, ite_eq_left hA]
    by_cases hb : b = Fin.last g
    · rw [ite_eq_left hb, hb, Fin.val_last, Nat.sub_self, pow_zero, one_mul,
        inv_mul_cancel₀ (pow_ne_zero _ fun e => (ht l).1 e hA)]
    · have : b.1 ≠ g := fun e => hb (Fin.ext e)
      rw [ite_eq_right hb, zero_pow (by omega), zero_mul, mul_zero]
  · refine ⟨1, fun b => ?_⟩
    simp only [ite_eq_right hl, decide_eq_true_eq, ite_eq_right hA, pow_zero, one_mul]
    by_cases hb : b = 0
    · rw [ite_eq_left hb, hb, Fin.val_zero, pow_zero]
    · rw [ite_eq_right hb, (ht l).2 hA, zero_pow fun e => hb (Fin.ext e)]

/-- **Inequality (10.3).** After t is rescaled in each matrix, bounds `B i` for the single lines add up to a bound
for the whole system. -/
theorem degeneration [Infinite F] {Λ : Type} [DecidableEq Λ] {g : ℕ} (T : Submodule F M) [FiniteDimensional F T]
    (Y : Λ → Fin (g + 1) → End F M) (S : Finset Λ) (d c : Λ → ℕ) (B : Λ → ℝ) (o₀ : ℕ)
    (h : ∀ i ∈ S, ∀ (π : Λ → Bool) (o : ℕ), o₀ ≤ o → o ≤ o₀ + ∑ l ∈ S, c l →
      solutionDim T Y o (c i) S d (onlyVaries F g i π) ≤ B i) :
    ∃ t : Λ → F, solutionDim T Y o₀ (∑ l ∈ S, c l) S d (fun l b => t l ^ b.1) ≤ ∑ l ∈ S, B l := by
  have key : ∀ A : Finset Λ, A ⊆ S → ∀ o, o₀ ≤ o → o + ∑ l ∈ A, c l ≤ o₀ + ∑ l ∈ S, c l →
      ∃ t : Λ → F, (∀ l, t l = 0 ↔ l ∉ A) ∧
        solutionDim T Y o (∑ l ∈ A, c l) S d (fun l b => t l ^ b.1) ≤ ∑ l ∈ A, B l := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro _ o _ _
      refine ⟨fun _ => 0, fun l => ⟨fun _ => Finset.notMem_empty l, fun _ => rfl⟩, ?_⟩
      rw [Finset.sum_empty, Finset.sum_empty]
      refine (dim_mono (moduloPowers_le _ _ _ _)).trans ?_
      rw [dim_supportedOn, Nat.card_Ico, Nat.add_sub_cancel_left, Nat.cast_zero, zero_mul]
    | insert i A hi ih =>
      intro hA o ho hle
      rw [Finset.sum_insert hi] at hle
      obtain ⟨t, ht, hw⟩ := ih (fun l hl => hA (Finset.mem_insert_of_mem hl)) (o + c i)
        (by omega) (by omega)
      obtain ⟨t', ht', hw'⟩ := degenerate_one_more_line T Y S d o (c i) (∑ l ∈ A, c l) hi ht
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact ⟨t', ht', hw'.trans
        (add_le_add (h i (hA (Finset.mem_insert_self i A)) _ o ho (by omega)) hw)⟩
  obtain ⟨t, _, ht⟩ := key S (fun _ h => h) o₀ le_rfl le_rfl
  exact ⟨t, ht⟩

end Froberg.Dual
