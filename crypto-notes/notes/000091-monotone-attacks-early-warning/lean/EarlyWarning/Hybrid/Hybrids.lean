import EarlyWarning.Hybrid.Finders
import EarlyWarning.Search.Distinguishers
import Shared.Probability.Triangular

/-!
# The hybrids, and the distinguishers between them

The sender's vector `dⱼ` consists of `cⱼ` and the inner products `⟨wⱼ, bᵢ⟩`. It is the syndrome of her `j`-th error vector for the matrix
that has `Aᵀ` on top of the `bᵢ`. The hybrids replace first the `bᵢ` and then the `dⱼ` by uniform vectors.
-/

noncomputable section
namespace EarlyWarning.Hybrid
open Matrix

section Mixed
variable {β : Type} [Finite β] [Nonempty β] (μ : Law β)

/-- `J` independent vectors. The first `ℓ` are uniform, and the others have the distribution `μ`. -/
def mixed (ℓ : ℕ) : Law (Fin J → β) := Law.pi fun i : Fin J => if i.val < ℓ then unif β else μ

theorem mixed_zero : mixed μ 0 = μ.iid (Fin J) := by simp [mixed]

theorem mixed_all : mixed μ J = unif (Fin J → β) := by simp [mixed, unif_fun]

theorem ex_mixed (i : Fin J) (φ : (Fin J → β) → ℝ) :
    (μ.ex fun y => (mixed μ i).ex fun x => φ (Function.update x i y)) = (mixed μ i).ex φ := by
  rw [Law.ex_comm, mixed, Law.ex_pi_update _ i φ, ite_eq_right (lt_irrefl _)]

theorem ex_mixed_succ (i : Fin J) (φ : (Fin J → β) → ℝ) :
    ((unif β).ex fun y => (mixed μ i).ex fun x => φ (Function.update x i y)) = (mixed μ (i + 1)).ex φ := by
  have : mixed μ (i + 1) = (mixed μ i).bind fun x => (unif β).map (Function.update x i) := by
    rw [mixed, mixed, ← Law.pi_update]
    refine congrArg _ (funext fun j => ?_)
    rw [Function.update_apply]
    split_ifs <;> first | rfl | omega
  rw [this, Law.ex_comm]
  rfl

end Mixed

/-- The matrix that has `Aᵀ` on top of the rows `bᵢ`. -/
def stack : Square × Vectors ≃ Matrix TopRow (Fin k) 𝔽 where
  toFun x := fromRows x.1ᵀ (of x.2)
  invFun X := (X.toRows₁ᵀ, fun i => X (.inr i))
  left_inv _ := rfl
  right_inv _ := Matrix.ext fun | .inl _, _ | .inr _, _ => rfl

/-- `ct₀`, in terms of the vectors `dⱼ`. -/
def pad (P : Secret) : (Fin J → TopRow → 𝔽) ≃ Body where
  toFun d := (fun j l => d j (.inl l), fun i j => d j (.inr i) + encode P i j)
  invFun body j := Sum.elim (body.1 j) fun i => body.2 i j - encode P i j
  left_inv _ := funext₂ fun | _, .inl _ => rfl | _, .inr _ => add_sub_cancel_right _ _
  right_inv _ := Prod.ext rfl (funext₂ fun _ _ => sub_add_cancel _ _)

theorem pad_topSyndrome (A : Square) (b : Vectors) (P : Secret) (f : Fin J → ErrorVector) :
    (pad P fun j => topSyndrome (stack (A, b)) (f j)) = bodyOf A b P f :=
  Prod.ext rfl (funext₂ fun i j => congrArg (· + encode P i j) ((add_zero _).trans (dotProduct_comm (b i) (f j ∘ .inl))))

variable (B : Finder) (v : ℕ)

/-- The distribution of one `bᵢ` in the scheme. -/
def recipientVector (A : Square) : Law (Fin k → 𝔽) := (χ v).map fun e => A *ᵥ (e ∘ .inl) + e ∘ .inr

/-- The distribution of one `dⱼ` in the scheme. -/
def senderVector (X : Matrix TopRow (Fin k) 𝔽) : Law (TopRow → 𝔽) := (χ v).map (topSyndrome X)

/-- Choose `P`, and see whether it is listed. -/
def finish (x : Square × Vectors) (d : Fin J → TopRow → 𝔽) : Law Bool := (unif Secret).bind fun P => B (x.1, x.2, pad P d, P)

/-- The sender's part, where the first `ℓ` of her vectors are uniform. -/
def sender (ℓ : ℕ) (x : Square × Vectors) : Law Bool := (mixed (senderVector v (stack x)) ℓ).bind (finish B x)

/-- The probability that `P` is listed, when the first `ℓ` vectors `bᵢ` and the first `ℓ'` vectors `dⱼ` are uniform. -/
def hybrid (ℓ ℓ' : ℕ) : ℝ :=
  (unif Square).ex fun A => (mixed (recipientVector v A) ℓ).ex fun b => (sender B v ℓ' (A, b)).pr (· = true)

/-- The distinguisher that takes `A` and `bᵢ` from the first `k` rows of its input. -/
def onRecipient (i : Fin J) (x : TopRows) : Law Bool :=
  (mixed (recipientVector v x.1.toRows₁) i).bind fun b => sender B v 0 (x.1.toRows₁, Function.update b i fun l => x.2 (.inl l))

/-- The distinguisher that takes `A`, all the `bᵢ` and one `dⱼ` from its input. -/
def onSender (j : Fin J) (x : TopRows) : Law Bool :=
  (mixed (senderVector v x.1) j).bind fun d => finish B (stack.symm x.1) (Function.update d j x.2)

/-! ## The two ends -/

theorem hybrid_zero : hybrid B v 0 0 = B.finds v := by
  simp only [hybrid, sender, finish, mixed_zero, recipientVector, senderVector, Law.iid, Law.pi_map, Law.ex_map, Law.pr_bind,
    pad_topSyndrome]
  exact Law.ex_congr _ fun A => Law.ex_congr _ fun e => Law.ex_comm _ _ _

/-- In the last hybrid the algorithm's input is independent of `P`. -/
theorem hybrid_last {Q : ℝ} (few : B.ListsAtMost Q) : hybrid B v J J ≤ Q / M ^ K := by
  refine Law.ex_le_const _ fun A => Law.ex_le_const _ fun b => ?_
  simp only [sender, finish, mixed_all, Law.pr_bind]
  rw [Law.ex_comm, Law.ex_congr _ fun P => ex_unif_equiv (pad P) fun body => (B (A, b, body, P)).pr (· = true), Law.ex_comm]
  refine Law.ex_le_const _ fun body => ?_
  rw [ex_unif, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
  exact div_le_div_of_nonneg_right (few A b body) (by positivity)

/-! ## One step -/

theorem onRecipient_syndrome (i : Fin J) : (χ v).ex (acceptsSyndrome (onRecipient B v i)) = hybrid B v i 0 := by
  unfold acceptsSyndrome
  rw [Law.ex_comm, hybrid, ← ex_unif_comp (law_submatrix (m := TopRow) Sum.inl_injective Function.injective_id)]
  exact Law.ex_congr _ fun X =>
    ex_mixed (recipientVector v X.toRows₁) i fun b => (sender B v 0 (X.toRows₁, b)).pr (· = true)

theorem onRecipient_uniform (i : Fin J) : acceptsUniform (onRecipient B v i) = hybrid B v (i + 1) 0 := by
  rw [acceptsUniform, ex_unif_pair, hybrid, ← ex_unif_comp (law_submatrix (m := TopRow) Sum.inl_injective Function.injective_id)]
  refine Law.ex_congr _ fun X => ?_
  rw [← ex_mixed_succ, ← ex_unif_comp (law_restrict (ι := TopRow) Sum.inl_injective)]
  rfl

theorem hybrid_all (ℓ' : ℕ) : hybrid B v J ℓ' = (unif (Matrix TopRow (Fin k) 𝔽)).ex fun X =>
    (mixed (senderVector v X) ℓ').ex fun d => (finish B (stack.symm X) d).pr (· = true) := by
  rw [← ex_unif_equiv stack, ex_unif_pair]
  simp only [hybrid, mixed_all, sender, Law.pr_bind, Equiv.symm_apply_apply]

theorem onSender_syndrome (j : Fin J) : (χ v).ex (acceptsSyndrome (onSender B v j)) = hybrid B v J j := by
  unfold acceptsSyndrome
  rw [Law.ex_comm, hybrid_all]
  exact Law.ex_congr _ fun X => ex_mixed (senderVector v X) j fun d => (finish B (stack.symm X) d).pr (· = true)

theorem onSender_uniform (j : Fin J) : acceptsUniform (onSender B v j) = hybrid B v J (j + 1) := by
  rw [acceptsUniform, ex_unif_pair, hybrid_all]
  exact Law.ex_congr _ fun X => ex_mixed_succ (senderVector v X) j fun d => (finish B (stack.symm X) d).pr (· = true)

end EarlyWarning.Hybrid
