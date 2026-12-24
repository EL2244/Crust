import ConstantNoise.Definitions.Strings
import Shared.LinearAlgebra.Subspaces
import Shared.Probability.Basic
import Shared.Probability.Concentration.Chebyshev

/-!
# Wrong symbols in one block

A wrong symbol is named by its difference δ from the true one, and it is a *rival* if its codeword passes a test, such
as reaching a level. Under a uniform inner code, linearly independent differences have independent uniform codewords.
So rivals are few, by Cantelli's inequality or by counting independent tuples of them.
-/

noncomputable section
namespace ConstantNoise.Failure
open Finset Classical
variable {τ ι : Type} {U V : Submodule F2 (ι → F2)} {δ : ι → F2}

/-! ## Adding a vector to a subspace

In this file `G` is a condition on the codewords of all differences that depends only on those of a subspace `U`. -/

variable {G : ((ι → F2) → τ → F2) → Prop} {Test : (τ → F2) → Prop}

theorem dependsOn_and (h : DependsOn G U) (Test : (τ → F2) → Prop) (δ : ι → F2) :
    DependsOn (fun word => G word ∧ Test (word δ)) ↑(U ⊔ F2 ∙ δ) := fun _ _ same =>
  congrArg₂ (· ∧ Test ·) (h fun u hu => same u (Submodule.mem_sup_left hu))
    (same δ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self δ)))

variable [Fintype ι]

theorem card_sup_span_inf (hV : δ ∈ V) (hU : δ ∉ U) : Nat.card ↥((U ⊔ F2 ∙ δ) ⊓ V) = 2 * Nat.card ↥(U ⊓ V) := by
  rw [sup_comm, sup_inf_assoc_of_le _ ((V.span_singleton_le_iff_mem δ).2 hV), sup_comm, Module.natCard_eq_pow_finrank (K := F2),
    (U ⊓ V).finrank_sup_span_singleton (v := δ) (hU ·.1), pow_succ', ← Module.natCard_eq_pow_finrank, Nat.card_zmod]

theorem card_inf_le_one : Nat.card ↥(U ⊓ V) ≤ 1 ↔ Disjoint U V := by
  rw [Finite.card_le_one_iff_subsingleton, Submodule.subsingleton_iff_eq_bot, disjoint_iff]

/-! ## Rivals -/

/-- The codeword of `δ` under the inner code `ℓ`. -/
def encodeWith (ℓ : τ → ι → F2) (δ : ι → F2) : τ → F2 := Matrix.mulVec ℓ δ

theorem encodeWith_apply (ℓ : τ → ι → F2) (δ : ι → F2) (i : τ) : encodeWith ℓ δ i = ℓ i ⬝ᵥ δ := rfl

/-- The number of rivals in `V`. -/
def rivals (Test : (τ → F2) → Prop) (V : Submodule F2 (ι → F2)) (ℓ : τ → ι → F2) : ℕ :=
  #{δ | (δ ∈ V ∧ δ ≠ 0) ∧ Test (encodeWith ℓ δ)}

theorem rivals_mono {Test' : (τ → F2) → Prop} (h : ∀ y, Test y → Test' y) (V : Submodule F2 (ι → F2)) (ℓ : τ → ι → F2) :
    rivals Test V ℓ ≤ rivals Test' V ℓ :=
  card_le_card (monotone_filter_right _ fun _ _ => And.imp_right (h _))

variable [Finite τ]

/-- The codeword of a symbol outside `U` is uniform and independent of `G`. -/
theorem pr_and_of_notMem (h : DependsOn G U) (hδ : δ ∉ U) (Test : (τ → F2) → Prop) :
    ((unif _).pr fun ℓ => G (encodeWith ℓ) ∧ Test (encodeWith ℓ δ)) =
      ((unif _).pr fun ℓ => G (encodeWith ℓ)) * (unif _).pr Test := by
  obtain ⟨a, aU, aδ⟩ := Submodule.exists_mem_perp_dotProduct_eq_one hδ
  have shift (y : τ → F2) : ((unif _).pr fun ℓ => G (encodeWith ℓ) ∧ Test (encodeWith ℓ δ)) =
      (unif _).pr fun ℓ => G (encodeWith ℓ) ∧ Test (y + encodeWith ℓ δ) := by
    have shifted (ℓ : τ → ι → F2) (u) : encodeWith ((fun i => y i • a) + ℓ) u = (u ⬝ᵥ a) • y + encodeWith ℓ u := by
      funext i; simp [encodeWith_apply, dotProduct_comm a, mul_comm]
    refine (pr_unif_comp (law_add_left fun i => y i • a) _).symm.trans (Law.pr_congr _ fun ℓ => ?_)
    rw [shifted, aδ, one_smul, @h _ (encodeWith ℓ) fun u hu => by rw [shifted, Submodule.mem_perp.1 aU u hu, zero_smul, zero_add]]
  rw [← (unif (τ → F2)).ex_const (Law.pr _ _), Law.ex_congr _ shift, Law.pr_eq _ fun ℓ => G (encodeWith ℓ), ← Law.ex_mul_const]
  refine (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun ℓ => ?_)
  by_cases hG : G (encodeWith ℓ)
  · rw [ite_eq_left hG, one_mul, ← pr_unif_comp (law_add_right (encodeWith ℓ δ)) Test]
    exact Law.pr_congr _ fun y => and_iff_right hG
  · simp [hG]

theorem pr_encodeWith (hδ : δ ≠ 0) (Test : (τ → F2) → Prop) :
    ((unif _).pr fun ℓ => Test (encodeWith ℓ δ)) = (unif _).pr Test := by
  simpa using pr_and_of_notMem (G := fun _ => True) (U := ⊥) (fun _ _ _ => rfl) hδ Test

/-- The union bound over all wrong symbols. -/
theorem pr_exists_encodeWith (Test : (τ → F2) → Prop) :
    ((unif _).pr fun ℓ => ∃ δ : ι → F2, δ ≠ 0 ∧ Test (encodeWith ℓ δ)) ≤ 2 ^ Fintype.card ι * (unif _).pr Test := by
  refine (Law.pr_exists_le_card_mul_const _ (p := (unif _).pr Test) fun δ => ?_).trans_eq (by simp)
  by_cases zero : δ = 0
  · exact (Law.pr_eq_zero _ fun _ h => h.1 zero).trans_le (Law.pr_nonneg _ _)
  · exact (Law.pr_mono _ fun _ => And.right).trans_eq (pr_encodeWith zero Test)

/-- There are `t` or more rivals in `V` with probability at most `b`, even given an event that depends on a subspace with
`known` elements in `V`. -/
def FewRivals (Test : (τ → F2) → Prop) (V : Submodule F2 (ι → F2)) (t known : ℕ) (b : ℝ) : Prop :=
  ∀ (U : Submodule F2 (ι → F2)) (G : ((ι → F2) → τ → F2) → Prop), DependsOn G U → Nat.card ↥(U ⊓ V) ≤ known →
    ((unif _).pr fun ℓ => G (encodeWith ℓ) ∧ t ≤ rivals Test V ℓ) ≤ ((unif _).pr fun ℓ => G (encodeWith ℓ)) * b

variable {t known : ℕ} {b b' mean : ℝ}

theorem fewRivals_one : FewRivals Test V t known 1 := fun _ _ _ _ => (Law.pr_mono _ fun _ => And.left).trans (mul_one _).ge

theorem FewRivals.mono (h : FewRivals Test V t known b) (le : b ≤ b') : FewRivals Test V t known b' :=
  fun U G hG hU => (h U G hG hU).trans (mul_le_mul_of_nonneg_left le (Law.pr_nonneg _ _))

theorem FewRivals.pr_le (h : FewRivals Test V t 1 b) : ((unif _).pr fun ℓ => t ≤ rivals Test V ℓ) ≤ b := by
  simpa using h ⊥ (fun _ => True) (fun _ _ _ => rfl) (card_inf_le_one.2 disjoint_bot_left)

/-- One step in counting independent tuples. Among `t` rivals, at least t + 1 - known lie outside the known subspace. -/
theorem FewRivals.step (h : FewRivals Test V t (2 * known) b) (b0 : 0 ≤ b) (hmean : Nat.card V * (unif _).pr Test ≤ mean)
    (room : known ≤ t) : FewRivals Test V t known (mean * b / (t + 1 - known : ℕ)) := by
  intro U G hG hU
  let outside : Finset (ι → F2) := {δ | δ ∈ V ∧ δ ∉ U}
  have each (δ) (hδ : δ ∈ outside) :
      ((unif _).pr fun ℓ => (G (encodeWith ℓ) ∧ Test (encodeWith ℓ δ)) ∧ t ≤ rivals Test V ℓ) ≤
        ((unif _).pr fun ℓ => G (encodeWith ℓ)) * (unif _).pr Test * b := by
    obtain ⟨-, mem, fresh⟩ := mem_filter.1 hδ
    rw [← pr_and_of_notMem hG fresh]
    exact h _ _ (dependsOn_and hG Test δ) (by rw [card_sup_span_inf mem fresh]; omega)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hU hmean
  have count : (t + 1 - known : ℕ) * ((unif _).pr fun ℓ => G (encodeWith ℓ) ∧ t ≤ rivals Test V ℓ) ≤
      ∑ δ ∈ outside, (unif _).pr fun ℓ => (G (encodeWith ℓ) ∧ Test (encodeWith ℓ δ)) ∧ t ≤ rivals Test V ℓ := by
    rw [← Law.ex_card_filter, Law.pr_eq, ← Law.ex_const_mul]
    refine Law.ex_mono _ fun ℓ => ?_
    split_ifs with hℓ
    · have cover : rivals Test V ℓ ≤ #({δ ∈ outside | (G (encodeWith ℓ) ∧ Test (encodeWith ℓ δ)) ∧ t ≤ rivals Test V ℓ} ∪
          erase {δ | δ ∈ U ⊓ V} 0) :=
        card_le_card fun δ => by simp only [outside, mem_filter, mem_erase, mem_union, Submodule.mem_inf]; tauto
      have smaller := card_erase_add_one (s := {δ | δ ∈ U ⊓ V}) (mem_filter.2 ⟨mem_univ 0, Submodule.zero_mem _⟩)
      have := cover.trans (card_union_le _ _)
      rw [mul_one, Nat.cast_le]
      omega
    · simp
  have total := count.trans (sum_le_sum each)
  rw [sum_const, nsmul_eq_mul] at total
  have fewer : #outside * (unif _).pr Test ≤ mean := (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (card_le_card (monotone_filter_right _ fun _ _ => And.left))) (Law.pr_nonneg _ _)).trans hmean
  rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.2 (by omega))]
  linarith [mul_le_mul_of_nonneg_right fewer (mul_nonneg (Law.pr_nonneg (unif _) fun ℓ => G (encodeWith ℓ)) b0)]

/-- Two distinct nonzero differences are independent, so Cantelli's inequality applies. -/
theorem fewRivals_cantelli (hmean : Nat.card V * (unif _).pr Test ≤ mean) (above : mean < t) :
    FewRivals Test V t 1 (mean / (mean + (t - mean) ^ 2)) := by
  intro U G hG hU
  rw [← Law.pr_mul_pr_cond]
  rcases (Law.pr_nonneg (unif _) fun ℓ => G (encodeWith ℓ)).eq_or_lt with never | possible
  · simp [← never]
  refine mul_le_mul_of_nonneg_left ?_ possible.le
  let nonzero : Finset (ι → F2) := {δ | δ ∈ V ∧ δ ≠ 0}
  have count (ℓ) : rivals Test V ℓ = #{δ ∈ nonzero | Test (encodeWith ℓ δ)} := by rw [filter_filter, rivals]
  have outside (δ) (hδ : δ ∈ nonzero) : δ ∉ U := fun h =>
    (mem_filter.1 hδ).2.2 (Submodule.disjoint_def.1 (card_inf_le_one.1 hU) δ h (mem_filter.1 hδ).2.1)
  obtain ⟨ν, hν⟩ : ∃ ν, ν = (unif _).cond fun ℓ => G (encodeWith ℓ) := ⟨_, rfl⟩
  have single (δ) (hδ : δ ∈ nonzero) : (ν.pr fun ℓ => Test (encodeWith ℓ δ)) = (unif _).pr Test := by
    rw [hν, Law.pr_cond possible, pr_and_of_notMem hG (outside δ hδ), mul_div_cancel_left₀ _ possible.ne']
  have pair (δ) (hδ : δ ∈ nonzero) (δ') (hδ' : δ' ∈ nonzero) (ne : δ ≠ δ') :
      (ν.pr fun ℓ => Test (encodeWith ℓ δ) ∧ Test (encodeWith ℓ δ')) = (unif _).pr Test * (unif _).pr Test := by
    have fresh : δ' ∉ U ⊔ F2 ∙ δ := fun h => by
      have both := Submodule.mem_inf.2 ⟨h, (mem_filter.1 hδ').2.1⟩
      rw [sup_comm, sup_inf_assoc_of_le _ ((V.span_singleton_le_iff_mem δ).2 (mem_filter.1 hδ).2.1),
        (card_inf_le_one.1 hU).eq_bot, sup_bot_eq] at both
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 both
      rcases Complexity.F2.eq_zero_or_one c with rfl | rfl
      exacts [(mem_filter.1 hδ').2.2 (zero_smul _ _), ne (one_smul _ _).symm]
    rw [hν, Law.pr_cond possible]
    simp only [← and_assoc]
    rw [pr_and_of_notMem (dependsOn_and hG Test δ) fresh, pr_and_of_notMem hG (outside δ hδ), mul_assoc,
      mul_div_cancel_left₀ _ possible.ne']
  have average : (ν.ex fun ℓ => (rivals Test V ℓ : ℝ)) ≤ mean := by
    simp only [count]
    rw [Law.ex_card_filter, sum_congr rfl single, sum_const, nsmul_eq_mul]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hmean
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card (monotone_filter_right _ fun _ _ => And.left)))
      (Law.pr_nonneg _ _)).trans hmean
  have variance : (ν.variance fun ℓ => (rivals Test V ℓ : ℝ)) ≤ mean := by
    refine le_trans ?_ average
    simp only [count, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [ν.variance_sum_of_uncorrelated nonzero fun δ ℓ => if Test (encodeWith ℓ δ) then 1 else 0, Law.ex_sum]
    · exact sum_le_sum fun δ _ => by apply Law.variance_le_ex; intro ℓ; split_ifs <;> norm_num
    · intro δ hδ δ' hδ' ne
      rw [← Law.pr_eq, ← Law.pr_eq, single δ hδ, single δ' hδ', ← pair δ hδ δ' hδ' ne, Law.pr_eq]
      exact ν.ex_congr fun ℓ => by rw [ite_and]; split_ifs <;> norm_num
  have gap : 0 < t - mean := by linarith
  have cantelli := Law.cantelli (μ := ν) (X := fun ℓ => (rivals Test V ℓ : ℝ)) gap
  have nonneg := ν.variance_nonneg fun ℓ => (rivals Test V ℓ : ℝ)
  have mean0 := nonneg.trans variance
  rw [← hν]
  refine ((ν.pr_mono fun ℓ hℓ => ?_).trans cantelli).trans ?_
  · linarith [(Nat.cast_le (α := ℝ)).2 hℓ]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right variance (sq_nonneg (t - mean))]

/-- The paper's starred bound: there are many rivals, and also some wrong symbol passes a second test. -/
theorem FewRivals.pr_exists_and (h : FewRivals Test V t 1 b) (h' : FewRivals Test V t 2 b') (b0 : 0 ≤ b) (b0' : 0 ≤ b')
    (High : (τ → F2) → Prop) :
    ((unif _).pr fun ℓ => (∃ δ ≠ 0, High (encodeWith ℓ δ)) ∧ t ≤ rivals Test V ℓ) ≤
      (unif _).pr High * (2 ^ Fintype.card ι * b + Nat.card V * b') := by
  have p0 := Law.pr_nonneg (unif _) High
  have each (δ : ι → F2) : ((unif _).pr fun ℓ => δ ≠ 0 ∧ High (encodeWith ℓ δ) ∧ t ≤ rivals Test V ℓ) ≤
      (unif _).pr High * (b + if δ ∈ V then b' else 0) := by
    by_cases zero : δ = 0
    · rw [Law.pr_eq_zero _ fun _ h => h.1 zero]; split_ifs <;> positivity
    have line : DependsOn (fun word : (ι → F2) → τ → F2 => High (word δ)) ↑(F2 ∙ δ) := fun _ _ same =>
      congrArg High (same δ (Submodule.mem_span_singleton_self δ))
    refine (Law.pr_mono _ fun _ => And.right).trans ?_
    split_ifs with hV
    · have two := card_sup_span_inf (U := ⊥) hV zero
      rw [bot_sup_eq] at two
      refine (h' _ _ line (two.trans_le (Nat.mul_le_mul_left 2 (card_inf_le_one.2 disjoint_bot_left)))).trans ?_
      rw [pr_encodeWith zero]
      exact mul_le_mul_of_nonneg_left (by linarith) p0
    · exact (h _ _ line (card_inf_le_one.2 ((Submodule.disjoint_span_singleton' zero).2 hV).symm)).trans_eq
        (by rw [pr_encodeWith zero, add_zero])
  refine ((Law.pr_mono _ ?_).trans ((Law.pr_exists_le _ _).trans (sum_le_sum fun δ _ => each δ))).trans_eq ?_
  · exact fun ℓ ⟨⟨δ, ne, high⟩, many⟩ => ⟨δ, ne, high, many⟩
  · rw [← mul_sum, sum_add_distrib, ← sum_filter]; simp [Fintype.card_subtype]

end ConstantNoise.Failure
