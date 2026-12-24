import Shared.Quantum.Permutation.Soundness

/-! # Splitting a vector by a classical condition

Conditions are predicates, as they are for `proj` and `outcomeProb`. A component of a vector is a `Set.indicator`. -/

noncomputable section
namespace QuantumSponge
open Matrix Finset Shared.Quantum
export IdealOracle (exists_ne_zero_of_mulVec_ne_zero)
variable {ι κ ρ : Type} {E F : ι → Prop} {ψ χ : Ket ι} {i : ι}

/-- The component of `ψ` on the basis states in `E`. -/
def mask (E : ι → Prop) (ψ : Ket ι) : Ket ι := {i | E i}.indicator ψ

theorem mask_pos (h : E i) : mask E ψ i = ψ i := Set.indicator_of_mem h ψ

theorem mask_neg (h : ¬E i) : mask E ψ i = 0 := Set.indicator_of_notMem h ψ

theorem mask_ne_zero : mask E ψ i ≠ 0 ↔ E i ∧ ψ i ≠ 0 := Set.indicator_apply_ne_zero

theorem mask_congr (h : ∀ i, ψ i ≠ 0 → (E i ↔ F i)) : mask E ψ = mask F ψ := by
  rw [mask, mask, ← Set.indicator_inter_support {i | E i}, ← Set.indicator_inter_support {i | F i}]
  exact congrArg (Set.indicator · ψ) (Set.ext fun i => and_congr_left (h i))

theorem mask_eq_self (h : ∀ i, ψ i ≠ 0 → E i) : mask E ψ = ψ := Set.indicator_eq_self.2 h

theorem mask_eq_zero (h : ∀ i, ψ i ≠ 0 → ¬E i) : mask E ψ = 0 := Set.indicator_eq_zero'.2 (Set.disjoint_left.2 h)

theorem mask_mask (E F : ι → Prop) (ψ : Ket ι) : mask E (mask F ψ) = mask (fun i => E i ∧ F i) ψ := Set.indicator_indicator _ _ ψ

theorem mask_sub (E : ι → Prop) (ψ χ : Ket ι) : mask E (ψ - χ) = mask E ψ - mask E χ := Set.indicator_sub' _ ψ χ

theorem mask_add_not (E : ι → Prop) (ψ : Ket ι) : mask E ψ + mask (fun i => ¬E i) ψ = ψ := Set.indicator_self_add_compl _ ψ

/-- A vector that is pieced together from the vectors `χ r` according to a key. -/
theorem sum_mask (key : ι → ρ) {s : Finset ρ} (hs : ∀ i, key i ∈ s) (χ : ρ → Ket ι) :
    ∑ r ∈ s, mask (key · = r) (χ r) = fun i => χ (key i) i := by
  funext i
  rw [Finset.sum_apply, sum_eq_single_of_mem (key i) (hs i) fun r _ hr => mask_neg (E := (key · = r)) hr.symm]
  exact mask_pos (E := (key · = key i)) rfl

variable [Fintype ι]

theorem normSq_mask (E : ι → Prop) (ψ : Ket ι) : normSq (mask E ψ) = outcomeProb ψ E :=
  sum_congr rfl fun i _ => by by_cases h : E i <;> simp [mask, h]

theorem proj_eq_mask [DecidableEq ι] (E : ι → Prop) (ψ : Ket ι) : proj E *ᵥ ψ = mask E ψ := by
  classical exact funext fun i => proj_mulVec E ψ i

theorem normSq_mask_le (E : ι → Prop) (ψ : Ket ι) : normSq (mask E ψ) ≤ normSq ψ :=
  (normSq_mask E ψ).trans_le (outcomeProb_le_normSq ψ E)

theorem norm_mask_le (E : ι → Prop) (ψ : Ket ι) : ‖mask E ψ‖₂ ≤ ‖ψ‖₂ := norm₂_le_norm₂.2 (normSq_mask_le E ψ)

/-- Only the columns in the support of `ψ` matter. -/
theorem mulVec_congr {A B : Matrix κ ι ℂ} (h : ∀ i, ψ i ≠ 0 → ∀ k, A k i = B k i) : A *ᵥ ψ = B *ᵥ ψ := by
  refine funext fun k => sum_congr rfl fun i _ => ?_
  by_cases hi : ψ i = 0
  · simp [hi]
  · simp only [h i hi k]

/-- An operator that carries the condition `F` to the condition `E`. -/
theorem mask_mulVec {A : Matrix κ ι ℂ} {E : κ → Prop} (h : ∀ k i, A k i ≠ 0 → (E k ↔ F i)) (ψ : Ket ι) :
    mask E (A *ᵥ ψ) = A *ᵥ mask F ψ := by
  classical
  funext k
  have term (i) : A k i * mask F ψ i = if E k then A k i * ψ i else 0 := by
    by_cases hi : A k i = 0
    · simp [hi]
    · by_cases hF : F i <;> simp [mask, h k i hi, hF]
  show _ = ∑ i, A k i * mask F ψ i
  simp only [term]
  by_cases hk : E k <;> simp [mask, hk, mulVec, dotProduct]

theorem sum_classes (ψ : Ket ι) (key : ι → ρ) {s : Finset ρ} (hs : ∀ i, key i ∈ s) :
    ∑ r ∈ s, normSq (mask (key · = r) ψ) = normSq ψ := by
  unfold normSq
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem (key i) (hs i) fun r _ hr => by simp [mask, hr.symm]]
  simp [mask]

variable [Fintype κ]

theorem exists_classes (key : κ → ρ) (key' : ι → ρ) : ∃ s : Finset ρ, (∀ k, key k ∈ s) ∧ ∀ i, key' i ∈ s := by
  classical
  exact ⟨univ.image key ∪ univ.image key', fun _ => by simp, fun _ => by simp⟩

theorem norm_le_iff_normSq_le {φ : Ket κ} {ε : ℝ} (hε : 0 ≤ ε) : ‖φ‖₂ ≤ ε * ‖ψ‖₂ ↔ normSq φ ≤ ε ^ 2 * normSq ψ := by
  rw [← norm₂_sq, ← norm₂_sq, ← mul_pow, sq_le_sq₀ (norm₂_nonneg _) (mul_nonneg hε (norm₂_nonneg _))]

/-- A bound that holds class by class holds for the whole. -/
theorem norm_le_of_classes {φ : Ket κ} {ε : ℝ} (hε : 0 ≤ ε) (key : κ → ρ) (key' : ι → ρ)
    (h : ∀ r, ‖mask (key · = r) φ‖₂ ≤ ε * ‖mask (key' · = r) ψ‖₂) : ‖φ‖₂ ≤ ε * ‖ψ‖₂ := by
  obtain ⟨s, hs, hs'⟩ := exists_classes key key'
  rw [norm_le_iff_normSq_le hε, ← sum_classes φ key hs, ← sum_classes ψ key' hs', mul_sum]
  exact sum_le_sum fun r _ => (norm_le_iff_normSq_le hε).1 (h r)

/-! ## Pinching -/

open Classical in
/-- The part of `Γ` that carries each value of `key'` to the same value of `key`. -/
def pinch (key : κ → ρ) (key' : ι → ρ) (Γ : Matrix κ ι ℂ) : Matrix κ ι ℂ := of fun k i => if key k = key' i then Γ k i else 0

variable {key : κ → ρ} {key' : ι → ρ} {Γ Λ : Matrix κ ι ℂ} {ε : ℝ}

omit [Fintype ι] [Fintype κ] in
theorem pinch_ne_zero {k : κ} : pinch key key' Γ k i ≠ 0 ↔ key k = key' i ∧ Γ k i ≠ 0 := by
  by_cases h : key k = key' i <;> simp [pinch, h]

omit [Fintype ι] [Fintype κ] in
theorem pinch_sub : pinch key key' (Γ - Λ) = pinch key key' Γ - pinch key key' Λ := by
  ext k i; by_cases h : key k = key' i <;> simp [pinch, h]

omit [Fintype ι] [Fintype κ] in
theorem pinch_eq_self (h : ∀ k i, Λ k i ≠ 0 → key k = key' i) : pinch key key' Λ = Λ := by
  ext k i
  by_cases hk : Λ k i = 0
  · simp [pinch, hk]
  · simp [pinch, h k i hk]

omit [Fintype κ] in
theorem pinch_mulVec (k : κ) : (pinch key key' Γ *ᵥ ψ) k = (Γ *ᵥ mask (key' · = key k) ψ) k :=
  sum_congr rfl fun i _ => by
    by_cases h : key k = key' i
    · simp [pinch, mask, h]
    · simp [pinch, mask, h, Ne.symm h]

omit [Fintype κ] in
theorem mask_pinch (r : ρ) :
    mask (key · = r) (pinch key key' Γ *ᵥ ψ) = mask (key · = r) (Γ *ᵥ mask (key' · = r) ψ) :=
  Set.indicator_congr fun k (h : key k = r) => h ▸ pinch_mulVec k

omit [Fintype κ] in
theorem pinch_mulVec_of_key {r : ρ} (h : ∀ i, ψ i ≠ 0 → key' i = r) : pinch key key' Γ *ᵥ ψ = mask (key · = r) (Γ *ᵥ ψ) := by
  funext k
  by_cases hk : key k = r
  · rw [pinch_mulVec, hk, mask_eq_self h, mask_pos (E := (key · = r)) hk]
  · rw [pinch_mulVec, mask_eq_zero fun i hi e => hk (e.symm.trans (h i hi)), mulVec_zero, mask_neg (E := (key · = r)) hk]
    rfl

theorem norm_pinch_le (hε : 0 ≤ ε) (h : ∀ r, ‖Γ *ᵥ mask (key' · = r) ψ‖₂ ≤ ε * ‖mask (key' · = r) ψ‖₂) :
    ‖pinch key key' Γ *ᵥ ψ‖₂ ≤ ε * ‖ψ‖₂ :=
  norm_le_of_classes hε key key' fun r => by rw [mask_pinch]; exact (norm_mask_le _ _).trans (h r)

/-- An operator that is near one that respects the keys is near its own pinching. -/
theorem norm_sub_pinch_le (hε : 0 ≤ ε) (respects : ∀ k i, Λ k i ≠ 0 → key k = key' i) (whole : ‖(Γ - Λ) *ᵥ ψ‖₂ ≤ ε * ‖ψ‖₂)
    (parts : ∀ r, ‖(Γ - Λ) *ᵥ mask (key' · = r) ψ‖₂ ≤ ε * ‖mask (key' · = r) ψ‖₂) :
    ‖(Γ - pinch key key' Γ) *ᵥ ψ‖₂ ≤ 2 * ε * ‖ψ‖₂ := by
  have split : Γ - pinch key key' Γ = (Γ - Λ) - pinch key key' (Γ - Λ) := by
    rw [pinch_sub, pinch_eq_self respects, sub_sub_sub_cancel_right]
  rw [split, sub_mulVec (Γ - Λ)]
  linarith [norm₂_sub_le ((Γ - Λ) *ᵥ ψ) (pinch key key' (Γ - Λ) *ᵥ ψ), norm_pinch_le (key := key) hε parts]

end QuantumSponge
