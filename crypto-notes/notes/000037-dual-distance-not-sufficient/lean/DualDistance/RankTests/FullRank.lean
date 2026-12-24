import DualDistance.RankTests.Form
import Shared.Complexity.Math.F2
import Shared.Probability.Basic
import Shared.Probability.Concentration.Jensen

/-!
# A uniform word has nearly the full rank

This is Lemma 3.2. Flipping a bit in the support of the kernel of `S_y` makes the kernel smaller. If that support covers
more than half of every block that it meets, a large kernel is more likely to shrink than to grow, so it is rare.

To make this exact, draw `y` with probability proportional to `exp(γ dim K(y))`, and let `Z` be the set of blocks on which
the kernel vanishes. The flips show that each block is in `Z` with probability at least `γ`. But if the bound failed, then
by induction on the number of blocks a large `Z` would be rare, and Jensen's inequality gives a contradiction.
-/

noncomputable section
namespace DualDistance
open Complexity Finset LinearCode Real
variable {E F W : Type} [Fintype E] [Field F] {B : LinearCode F E} {γ : ℝ}

/-! ## Flipping a bit in the support of the kernel -/

/-- Some member of the kernel of `S_y` is nonzero at `e`. -/
def InKernelSupport (B : LinearCode F E) (e : E) (y : E → F2) : Prop := ∃ β ∈ syndromeKernel B B y, β e ≠ 0

section Flip
variable [CharP F 2] [DecidableEq E] {y : E → F2} {e : E}

/-- A flip adds `βₑ β'ₑ` to the form. -/
theorem syndromeForm_flip (y : E → F2) (e : E) (β β' : E → F) :
    syndromeForm F (y + Pi.single e 1) β β' = syndromeForm F y β β' + β e * β' e := by
  rw [syndromeForm_apply, syndromeForm_apply, sum_filter, sum_filter,
    ← Fintype.sum_ite_eq' e fun e => β e * β' e, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  obtain rfl | hi := eq_or_ne i e
  · obtain h | h := F2.eq_zero_or_one (y i) <;> simp [h, CharTwo.add_self_eq_zero]
  · simp [hi]

/-- After such a flip, the kernel keeps just those members that vanish at `e`. -/
theorem InKernelSupport.kernel_flip (h : InKernelSupport B e y) :
    syndromeKernel B B (y + Pi.single e 1) = (syndromeKernel B B y).vanishingOn ({e} : Finset E) := by
  obtain ⟨β, hβ, nonzero⟩ := h
  ext β'
  have vanishes (hβ' : β' ∈ syndromeKernel B B (y + Pi.single e 1)) : β' e = 0 := by
    rw [mem_syndromeKernel] at hβ hβ'
    simpa [syndromeForm_flip, syndromeForm_comm y β', hβ.2 β' hβ'.1, nonzero] using hβ'.2 β hβ.1
  by_cases zero : β' e = 0
  · simp [mem_vanishingOn, mem_syndromeKernel, syndromeForm_flip, zero]
  · simpa [mem_vanishingOn, zero] using vanishes

theorem InKernelSupport.not_flip (h : InKernelSupport B e y) : ¬ InKernelSupport B e (y + Pi.single e 1) := by
  simp +contextual [InKernelSupport, h.kernel_flip, mem_vanishingOn]

theorem InKernelSupport.dim_le_flip (h : InKernelSupport B e y) :
    (syndromeKernel B B y).dim ≤ (syndromeKernel B B (y + Pi.single e 1)).dim + 1 := by
  rw [h.kernel_flip]
  exact dim_le_dim_vanishingOn_add _ {e}

end Flip

/-! ## Words weighted by the size of their kernel -/

/-- The mean of `exp(γ dim K(y))` over uniform words. -/
def kernelMoment (B : LinearCode F E) (γ : ℝ) : ℝ := (unif (E → F2)).ex fun y => exp (γ * (syndromeKernel B B y).dim)

theorem kernelMoment_pos : 0 < kernelMoment B γ := Law.ex_pos _ fun _ => exp_pos _

/-- The law that draws `y` with probability proportional to `exp(γ dim K(y))`. -/
def kernelBiased (B : LinearCode F E) (γ : ℝ) : Law (E → F2) :=
  (unif (E → F2)).tilt (fun y => exp (γ * (syndromeKernel B B y).dim) / kernelMoment B γ)
    (fun _ => (div_pos (exp_pos _) kernelMoment_pos).le) ((Law.ex_div_const ..).trans (div_self kernelMoment_pos.ne'))

theorem pr_kernelBiased (P : (E → F2) → Prop) [DecidablePred P] : (kernelBiased B γ).pr P =
    ((unif (E → F2)).ex fun y => if P y then exp (γ * (syndromeKernel B B y).dim) else 0) / kernelMoment B γ := by
  rw [Law.pr_eq, kernelBiased, Law.ex_tilt, ← Law.ex_div_const]
  exact Law.ex_congr _ fun y => by split_ifs <;> simp

/-- A bit is in the support of the kernel with probability not much above one half. -/
theorem pr_inKernelSupport_le [CharP F 2] (hγ : 0 < γ) (hγ' : γ ≤ 1 / 4) (e : E) :
    (kernelBiased B γ).pr (InKernelSupport B e) ≤ 1 / 2 + γ / 4 := by
  classical
  have flip : (kernelBiased B γ).pr (InKernelSupport B e) ≤
      exp γ * (kernelBiased B γ).pr (¬ InKernelSupport B e ·) := by
    rw [pr_kernelBiased, pr_kernelBiased, ← mul_div_assoc, ← Law.ex_const_mul]
    refine div_le_div_of_nonneg_right ?_ kernelMoment_pos.le
    refine le_trans (Law.ex_mono _ fun y => ?_) (ex_unif_equiv (Equiv.addRight (Pi.single e 1)) _).le
    by_cases h : InKernelSupport B e y
    · have dims := (Nat.cast_le (α := ℝ)).2 h.dim_le_flip
      rw [ite_eq_left h, show Equiv.addRight (Pi.single e 1) y = y + Pi.single e 1 from rfl, ite_eq_left h.not_flip, ← exp_add,
        exp_le_exp]
      push_cast at dims
      linarith [mul_le_mul_of_nonneg_left dims hγ.le]
    · rw [ite_eq_right h]
      split_ifs <;> positivity
  have pade : exp γ * (2 - γ) ≤ 2 + γ := (le_div_iff₀ (by linarith)).1 (exp_le_two_add_div_two_sub hγ.le (by linarith))
  rw [Law.pr_not] at flip
  have := mul_le_mul_of_nonneg_right flip (show 0 ≤ 2 - γ by linarith)
  have := mul_le_mul_of_nonneg_right pade (sub_nonneg.2 ((kernelBiased B γ).pr_le_one (InKernelSupport B e)))
  linarith

/-! ## The blocks on which the kernel vanishes -/

variable {block : E → W}

/-- All of the kernel of `S_y` vanishes on the block `b`. -/
def KernelVanishes (B : LinearCode F E) (block : E → W) (b : W) (y : E → F2) : Prop :=
  ∀ β ∈ syndromeKernel B B y, ∀ e, block e = b → β e = 0

open Classical in
/-- The paper's `Z`: the blocks among `s` on which the kernel vanishes. -/
def vanishingBlocks (B : LinearCode F E) (block : E → W) (s : Finset W) (y : E → F2) : Finset W :=
  {b ∈ s | KernelVanishes B block b y}

/-- A kernel that vanishes on some blocks lies in the kernel for the members of `B` that vanish there. -/
theorem pr_vanishingBlocks_eq_le (hγ : 0 ≤ γ) (s Z : Finset W) :
    (kernelBiased B γ).pr (vanishingBlocks B block s · = Z) ≤
      kernelMoment (B.vanishingOn {e | block e ∈ Z}) γ / kernelMoment B γ := by
  classical
  rw [pr_kernelBiased]
  refine div_le_div_of_nonneg_right (Law.ex_mono _ fun y => ?_) kernelMoment_pos.le
  split_ifs with h
  · subst h
    gcongr exp (γ * (?_ : ℕ))
    exact Submodule.finrank_mono fun β hβ =>
      ⟨⟨hβ.1, fun e he => (mem_filter.1 he).2 β hβ e rfl⟩, fun β' hβ' => hβ.2 β' hβ'.1⟩
  · positivity

variable [DecidableEq W] [DecidableEq F]

/-- On each block, each member of `B` is either zero, or nonzero in at least a fraction `1/2 + γ` of the coordinates. -/
def HeavyOnBlocks (B : LinearCode F E) (block : E → W) (γ : ℝ) : Prop :=
  ∀ β ∈ B, ∀ e, β e ≠ 0 → (1 / 2 + γ) * #{i | block i = block e} ≤ #{i | block i = block e ∧ β i ≠ 0}

variable [CharP F 2]

/-- The kernel vanishes on any one block with probability at least `γ`. -/
theorem HeavyOnBlocks.le_pr_kernelVanishes (heavy : HeavyOnBlocks B block γ) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 4) (b : W) :
    γ ≤ (kernelBiased B γ).pr (KernelVanishes B block b) := by
  classical
  set members : Finset E := {e | block e = b} with hmembers
  obtain empty | nonempty := members.eq_empty_or_nonempty
  · have always (y : E → F2) : KernelVanishes B block b y :=
      fun _ _ e he => absurd he (filter_eq_empty_iff.1 empty (mem_univ e))
    rw [Law.pr_eq_one _ always]
    linarith
  -- Count the bits of the block that are in the support of the kernel.
  have count : #members * ((1 / 2 + γ) * (kernelBiased B γ).pr (¬ KernelVanishes B block b ·)) ≤
      #members * (1 / 2 + γ / 4) := calc
    _ ≤ (kernelBiased B γ).ex fun y => #{e ∈ members | InKernelSupport B e y} := by
      rw [Law.pr_eq, ← Law.ex_const_mul, ← Law.ex_const_mul]
      refine Law.ex_mono _ fun y => ?_
      by_cases h : KernelVanishes B block b y
      · simp [h]
      rw [ite_eq_left h, mul_one, mul_comm]
      simp only [KernelVanishes, not_forall] at h
      obtain ⟨β, hβ, e, rfl, he⟩ := h
      refine (heavy β hβ.1 e he).trans (Nat.cast_le.2 (card_le_card fun i hi => ?_))
      simp only [hmembers, mem_filter, mem_univ, true_and] at hi ⊢
      exact ⟨hi.1, β, hβ, hi.2⟩
    _ ≤ _ := by
      rw [Law.ex_card_filter, ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun e _ => pr_inKernelSupport_le hγ hγ' e
  have := le_of_mul_le_mul_left count (Nat.cast_pos.2 nonempty.card_pos)
  rw [Law.pr_not] at this
  exact le_of_mul_le_mul_left (a := 1 / 2 + γ) (by linarith [mul_le_mul_of_nonneg_left hγ' hγ.le]) (by linarith)

/-- So `Z` contains at least a fraction `γ` of the blocks on average. -/
theorem HeavyOnBlocks.le_ex_card_vanishingBlocks (heavy : HeavyOnBlocks B block γ) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 4)
    (s : Finset W) : γ * #s ≤ (kernelBiased B γ).ex fun y => #(vanishingBlocks B block s y) := by
  classical
  simp only [vanishingBlocks]
  rw [Law.ex_card_filter, mul_comm, ← nsmul_eq_mul]
  exact card_nsmul_le_sum _ _ _ fun b _ => heavy.le_pr_kernelVanishes hγ hγ' b

/-! ## The induction on the number of blocks -/

/-- A random subset of `s` that takes each value `Z₀` with probability at most `(γ / 3) ^ |Z₀|` contains less than a
fraction `γ` of `s` on average. -/
theorem ex_card_lt_of_pr_eq_le {Ω : Type} (μ : Law Ω) {Z : Ω → Finset W} {s : Finset W} (hγ : 0 < γ) (hs : s.Nonempty)
    (subset : ∀ y, Z y ⊆ s) (rare : ∀ Z₀ ⊆ s, μ.pr (Z · = Z₀) ≤ (γ / 3) ^ #Z₀) :
    (μ.ex fun y => #(Z y)) < γ * #s := by
  have base : γ + 1 < (3 : ℝ) ^ γ := calc
    _ < exp 1 ^ γ := exp_one_rpow γ ▸ add_one_lt_exp hγ.ne'
    _ ≤ _ := by gcongr; exact exp_one_lt_three.le
  refine (rpow_lt_rpow_left_iff (x := 3) (by norm_num)).1 ?_
  calc _ ≤ μ.ex fun y => (3 : ℝ) ^ (#(Z y) : ℝ) := μ.jensen_const_rpow three_pos _
    _ = ∑ Z₀ ∈ s.powerset, 3 ^ #Z₀ * μ.pr (Z · = Z₀) := by
      simp only [Law.pr_eq, ← Law.ex_const_mul, ← Law.ex_sum]
      exact Law.ex_congr _ fun y => by simp [subset y]
    _ ≤ ∑ Z₀ ∈ s.powerset, 3 ^ #Z₀ * (γ / 3) ^ #Z₀ := by gcongr with Z₀ h; exact rare Z₀ (mem_powerset.1 h)
    _ = (γ + 1) ^ #s := by simp [← sum_pow_mul_eq_add_pow, ← mul_pow, mul_div_cancel₀]
    _ < _ := by rw [rpow_mul_natCast zero_le_three]; exact pow_lt_pow_left₀ base (by positivity) hs.card_ne_zero

/-- Lemma 3.2 for a space that lives on the blocks `s`. -/
theorem HeavyOnBlocks.kernelMoment_le_pow [Finite F] (heavy : HeavyOnBlocks B block γ) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 4)
    (s : Finset W) (lives : ∀ β ∈ B, ∀ e, block e ∉ s → β e = 0) : kernelMoment B γ ≤ (3 / γ) ^ #s := by
  induction s using Finset.strongInduction generalizing B with | H s ih => ?_
  obtain rfl | hs := s.eq_empty_or_nonempty
  · refine Law.ex_le_const _ fun y => ?_
    rw [(syndromeKernel B B y).eq_bot_iff.2 fun β hβ => funext fun e => lives β hβ.1 e (by simp), dim, finrank_bot]
    simp
  by_contra! fails
  refine (heavy.le_ex_card_vanishingBlocks hγ hγ' s).not_gt
    (ex_card_lt_of_pr_eq_le _ hγ hs (fun y => by simp [vanishingBlocks]) fun Z hZ => ?_)
  obtain rfl | nonempty := Z.eq_empty_or_nonempty
  · simpa using Law.pr_le_one _ _
  -- The members of `B` that vanish on `Z` live on fewer blocks.
  have smaller := ih (s \ Z) (sdiff_ssubset hZ nonempty) (B := B.vanishingOn {e | block e ∈ Z})
    (fun β hβ => heavy β hβ.1) fun β hβ e he => by
      by_cases h : block e ∈ Z
      exacts [hβ.2 e h, lives β hβ.1 e (by simpa [h] using he)]
  calc _ ≤ _ := pr_vanishingBlocks_eq_le hγ.le s Z
    _ ≤ (3 / γ) ^ #(s \ Z) / (3 / γ) ^ #s := by gcongr
    _ = _ := by
      rw [← card_sdiff_add_card_eq_card hZ, pow_add, div_mul_cancel_left₀ (by positivity), ← inv_pow, inv_div]

variable [Finite F] [Fintype W]

/-- **Lemma 3.2.** With `n` blocks, the mean of `exp(γ dim K(y))` is at most `(3 / γ) ^ n`. -/
theorem HeavyOnBlocks.kernelMoment_le (heavy : HeavyOnBlocks B block γ) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 4) :
    kernelMoment B γ ≤ (3 / γ) ^ Fintype.card W :=
  heavy.kernelMoment_le_pow hγ hγ' univ (by simp)

/-- Lemma 3.2 with Markov's inequality: the rank rarely falls short of the dimension of `B` by `t`. -/
theorem HeavyOnBlocks.pr_syndromeRank_le (heavy : HeavyOnBlocks B block γ) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 4) (t : ℝ) :
    ((unif (E → F2)).pr fun y => syndromeRank B B y ≤ B.dim - t) ≤ (3 / γ) ^ Fintype.card W / exp (γ * t) := calc
  _ ≤ (unif (E → F2)).pr fun y => exp (γ * t) ≤ exp (γ * (syndromeKernel B B y).dim) := Law.pr_mono _ fun y h => by
    rw [← syndromeRank_add_dim_kernel B B y, Nat.cast_add] at h
    gcongr
    linarith
  _ ≤ kernelMoment B γ / exp (γ * t) := Law.pr_ge_le _ (fun _ => (exp_pos _).le) (exp_pos _)
  _ ≤ _ := div_le_div_of_nonneg_right (heavy.kernelMoment_le hγ hγ') (exp_pos _).le

end DualDistance
