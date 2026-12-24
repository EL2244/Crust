import Shared.Probability.Basic

/-!
# Partitions of a finite set, and averages over their blocks

A partition of `E` is given by its equivalence relation, `P : Setoid E`, so that `P ≤ Q` says that `P` refines `Q`.
(The paper writes `π` for a partition.)
-/

noncomputable section

namespace RealLDC

open Finset
open scoped BigOperators

/-- The probability over a uniformly random element, to go with Mathlib's `𝔼` for the mean. -/
scoped notation3 "ℙ "(...)", "r:(scoped f => Law.pr (unif _) f) => r

variable {E α β M : Type} {P Q : Setoid E} {σ τ : E}

/-- The function `f` is constant on each block of `P`, that is, `P ≤ Setoid.ker f`. The paper calls it measurable. -/
def ConstOnBlocks (P : Setoid E) (f : E → α) : Prop := ∀ ⦃σ τ⦄, P σ τ → f σ = f τ

theorem ConstOnBlocks.mono {f : E → α} (hf : ConstOnBlocks Q f) (h : P ≤ Q) : ConstOnBlocks P f :=
  fun _ _ e => hf (h e)

theorem ConstOnBlocks.comp {f : E → α} (hf : ConstOnBlocks P f) (g : α → β) : ConstOnBlocks P fun σ => g (f σ) :=
  fun _ _ e => congrArg g (hf e)

variable [Fintype E]

instance : Finite (Setoid E) := Finite.of_injective (fun P : Setoid E => ⇑P) fun _ _ => Setoid.eq_iff_rel_eq.2

/-! ## Blocks -/

open Classical in
/-- The block of `P` that contains `σ`. -/
def block (P : Setoid E) (σ : E) : Finset E := {τ | P τ σ}

@[simp] theorem mem_block : τ ∈ block P σ ↔ P τ σ := by simp [block]

theorem self_mem_block (P : Setoid E) (σ : E) : σ ∈ block P σ := mem_block.2 (P.refl' σ)

theorem block_nonempty (P : Setoid E) (σ : E) : (block P σ).Nonempty := ⟨σ, self_mem_block P σ⟩

theorem card_block_pos (P : Setoid E) (σ : E) : (0 : ℝ) < #(block P σ) :=
  Nat.cast_pos.2 (card_pos.2 (block_nonempty P σ))

theorem card_block_le (P : Setoid E) (σ : E) : (#(block P σ) : ℝ) ≤ Fintype.card E := Nat.cast_le.2 (card_le_univ _)

theorem constOnBlocks_block (P : Setoid E) : ConstOnBlocks P (block P) := fun σ τ h => by
  ext x
  simpa using ⟨fun e => P.trans' e h, fun e => P.trans' e (P.symm' h)⟩

theorem block_eq_of_mem (h : τ ∈ block P σ) : block P τ = block P σ := constOnBlocks_block P (mem_block.1 h)

theorem block_mono (h : P ≤ Q) (σ : E) : block P σ ⊆ block Q σ := fun _ e => mem_block.2 (h (mem_block.1 e))

theorem card_block_mono (h : P ≤ Q) (σ : E) : (#(block P σ) : ℝ) ≤ #(block Q σ) :=
  Nat.cast_le.2 (card_le_card (block_mono h σ))

/-- If a partition has few blocks, then few elements lie in small ones. -/
theorem pr_card_block_lt_le [Nonempty E] [Fintype α] (f : E → α) {c : ℝ} (hc : 0 ≤ c) :
    (ℙ σ : E, #(block (Setoid.ker f) σ) < c) ≤ Fintype.card α * c / Fintype.card E := by
  classical
  rw [pr_unif]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [card_eq_sum_card_fiberwise (f := f) (t := univ) fun _ _ => by simp, Nat.cast_sum, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun x _ => ?_
  rcases eq_empty_or_nonempty {σ ∈ ({σ | #(block (Setoid.ker f) σ) < c} : Finset E) | f σ = x} with h | ⟨σ, h⟩
  · simpa [h] using hc
  · simp only [mem_filter, mem_univ, true_and] at h
    refine le_trans (Nat.cast_le.2 (card_le_card fun τ hτ => ?_)) h.1.le
    exact mem_block.2 ((mem_filter.1 hτ).2.trans h.2.symm)

/-! ## Averages -/

variable [AddCommGroup M] [Module ℚ≥0 M]

theorem ex_unif_eq_expect [Nonempty E] (f : E → ℝ) : (unif E).ex f = 𝔼 σ, f σ := by
  rw [ex_unif, Fintype.expect_eq_sum_div_card]

/-- The conditional expectation given `P`, which replaces a function by its mean on each block. -/
def avg (P : Setoid E) (f : E → M) (σ : E) : M := 𝔼 τ ∈ block P σ, f τ

theorem avg_eq_smul_sum [Module ℝ M] (P : Setoid E) (f : E → M) (σ : E) :
    avg P f σ = (#(block P σ) : ℝ)⁻¹ • ∑ τ ∈ block P σ, f τ := by
  rw [avg, expect, ← NNRat.cast_smul_eq_nnqsmul ℝ, NNRat.cast_inv, NNRat.cast_natCast]

theorem constOnBlocks_avg (P : Setoid E) (f : E → M) : ConstOnBlocks P (avg P f) :=
  (constOnBlocks_block P).comp fun β => 𝔼 τ ∈ β, f τ

theorem avg_congr {f g : E → M} (h : ∀ τ, P τ σ → f τ = g τ) : avg P f σ = avg P g σ :=
  expect_congr rfl fun τ hτ => h τ (mem_block.1 hτ)

@[simp] theorem avg_const (P : Setoid E) (c : M) (σ : E) : avg P (fun _ => c) σ = c := expect_const (block_nonempty P σ) c

theorem ConstOnBlocks.avg_eq {f : E → M} (hf : ConstOnBlocks P f) : avg P f = f :=
  funext fun σ => (avg_congr fun _ h => hf h).trans (avg_const P (f σ) σ)

/-- A uniformly random element of the block of `σ`. -/
def blockLaw (P : Setoid E) (σ : E) : Law E := unifOn (block P σ) (block_nonempty P σ)

theorem blockLaw_congr (h : P σ τ) : blockLaw P σ = blockLaw P τ := by
  simp only [blockLaw, constOnBlocks_block P h]

@[simp] theorem mem_support_blockLaw : τ ∈ (blockLaw P σ).support ↔ P τ σ := by simp [blockLaw]

theorem avg_eq_ex (P : Setoid E) (f : E → ℝ) (σ : E) : avg P f σ = (blockLaw P σ).ex f := by
  rw [avg, blockLaw, ex_unifOn, expect_eq_sum_div_card]

theorem avg_nonneg {f : E → ℝ} (hf : ∀ σ, 0 ≤ f σ) (P : Setoid E) (σ : E) : 0 ≤ avg P f σ :=
  expect_nonneg fun τ _ => hf τ

/-- A factor that is constant on blocks can be taken out of an average. -/
theorem ConstOnBlocks.avg_mul {g : E → ℝ} (hg : ConstOnBlocks P g) (f : E → ℝ) :
    (avg P fun σ => g σ * f σ) = fun σ => g σ * avg P f σ :=
  funext fun σ => (avg_congr fun _ h => by rw [hg h]).trans (mul_expect _ f (g σ)).symm

/-- Averaging preserves the sum over a union of blocks. -/
theorem sum_avg {s : Finset E} (hs : ∀ σ ∈ s, block P σ ⊆ s) (f : E → ℝ) : ∑ σ ∈ s, avg P f σ = ∑ σ ∈ s, f σ := by
  classical
  have inside (σ) (hσ : σ ∈ s) (g : E → ℝ) : ∑ τ ∈ block P σ, g τ = ∑ τ ∈ s, if P τ σ then g τ else 0 := by
    rw [← sum_filter]
    exact sum_congr (by ext τ; simpa using fun h => hs σ hσ (mem_block.2 h)) fun _ _ => rfl
  calc ∑ σ ∈ s, avg P f σ
      = ∑ σ ∈ s, ∑ τ ∈ s, if P τ σ then (#(block P σ) : ℝ)⁻¹ • f τ else 0 :=
        sum_congr rfl fun σ hσ => by rw [avg_eq_smul_sum, smul_sum, inside σ hσ]
    _ = ∑ τ ∈ s, avg P (fun _ => f τ) τ := by
        rw [sum_comm]
        refine sum_congr rfl fun τ hτ => ?_
        rw [avg_eq_smul_sum, smul_sum, inside τ hτ]
        refine sum_congr rfl fun σ _ => ?_
        by_cases h : P τ σ
        · rw [ite_eq_left h, ite_eq_left (P.symm' h), constOnBlocks_block P h]
        · rw [ite_eq_right h, ite_eq_right (mt P.symm' h)]
    _ = ∑ τ ∈ s, f τ := sum_congr rfl fun τ _ => avg_const P (f τ) τ

theorem expect_avg (P : Setoid E) (f : E → ℝ) : 𝔼 σ, avg P f σ = 𝔼 σ, f σ := by
  rw [expect, expect, sum_avg fun _ _ => subset_univ _]

theorem ex_blockLaw_avg (h : P ≤ Q) (σ : E) (f : E → ℝ) : (blockLaw Q σ).ex (avg P f) = (blockLaw Q σ).ex f := by
  rw [blockLaw, ex_unifOn, ex_unifOn, sum_avg fun τ hτ => block_eq_of_mem hτ ▸ block_mono h τ]

/-- Within a block of a coarser partition, averaging is an orthogonal projection. -/
theorem ConstOnBlocks.ex_mul_avg {f : E → ℝ} (hf : ConstOnBlocks P f) (h : P ≤ Q) (σ : E) (g : E → ℝ) :
    ((blockLaw Q σ).ex fun τ => f τ * avg P g τ) = (blockLaw Q σ).ex fun τ => f τ * g τ := by
  rw [← hf.avg_mul, ex_blockLaw_avg h]

end RealLDC
