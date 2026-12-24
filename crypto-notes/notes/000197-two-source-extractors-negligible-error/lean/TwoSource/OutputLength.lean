import TwoSource.Statements
import TwoSource.Basic
import Shared.Probability.Entropy.MinEntropy

/-!
# The output has to shrink with the number of tamperings (Remark 12.4)

Shift the second input in `τ + 1` different ways. Each of the outputs is almost uniform given the others, so all of them
together are almost uniform, even given the second input. But then they are a function of the first source alone.
-/

noncomputable section

namespace TwoSource

variable {Ω α β ζ : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β] {μ : Law Ω} {Z : Ω → ζ} {ε δ : ℝ}

theorem uniformGiven_pair {A : Ω → α} {B : Ω → β} (hA : μ.UniformGiven A (fun ω => (Z ω, B ω)) ε)
    (hB : μ.UniformGiven B Z δ) : μ.UniformGiven (fun ω => (B ω, A ω)) Z (δ + ε) := by
  refine Law.uniformGiven_iff.2 fun T => ?_
  have first := Law.uniformGiven_iff.1 hA fun w a => T w.1 (w.2, a)
  have second := (le_abs_self _).trans <| hB.abs_ex_sub_le (fun z b => (unif α).pr fun a => T z (b, a))
    (fun _ _ => Law.pr_nonneg _ _) fun _ _ => Law.pr_le_one _ _
  rw [Law.ex_testFunction] at first ⊢
  simp only [pr_unif_prod]
  linarith

/-- The hybrid argument: variables that are each almost uniform given the others are jointly almost uniform. -/
theorem uniformGiven_tuple {t : ℕ} {A : Fin t → Ω → α}
    (h : ∀ j, μ.UniformGiven (A j) (fun ω => (Z ω, fun i : {i // i ≠ j} => A i ω)) ε) :
    μ.UniformGiven (fun ω j => A j ω) Z (t * ε) := by
  induction t with
  | zero =>
    refine Law.uniformGiven_iff.2 fun T => μ.ex_le_const fun ω => ?_
    rw [testFunction, Law.pr_congr _ fun a => iff_of_eq (congrArg (T (Z ω)) (Subsingleton.elim a fun j => A j ω))]
    simp [Law.pr, Law.ex_const]
  | succ t ih =>
    have tail := ih (A := fun j => A j.succ) fun j => (h j.succ).comp fun w =>
      (w.1, fun i : {i // i ≠ j} => w.2 ⟨i.1.succ, fun e => i.2 (Fin.succ_inj.1 e)⟩)
    have head := (h 0).comp fun w => (w.1, fun i : Fin t => w.2 ⟨i.succ, Fin.succ_ne_zero i⟩)
    have cons : Function.Bijective fun w : (Fin t → α) × α => (Fin.cons w.2 w.1 : Fin (t + 1) → α) :=
      (Fin.consEquiv fun _ => α).bijective.comp Prod.swap_bijective
    exact (((uniformGiven_pair head tail).map _ fun _ => law_bijective cons).congr
      fun ω _ => (Fin.cons_self_tail fun j => A j ω).symm).mono (by push_cast; linarith)

/-- The uniform law on `2 ^ k` or more strings has min-entropy `k`. -/
theorem hasMinEntropy_unifOn {n k : ℕ} {S : Finset (BitString n)} (ne : S.Nonempty) (large : 2 ^ k ≤ S.card) :
    (unifOn S ne).HasMinEntropy k := (Law.hasMinEntropy_unifOn_iff ne).2 (by exact_mod_cast large)

theorem output_must_shrink : OutputMustShrink := by
  intro n m k τ ε Ext hk hτ hε nonMalleable
  have room : 2 ^ k ≤ (Finset.univ : Finset (BitString n)).card := by
    rw [Finset.card_univ, card_bitString]
    exact Nat.pow_le_pow_right two_pos hk
  obtain ⟨S, -, card⟩ := Finset.exists_subset_card_eq room
  have ne : S.Nonempty := Finset.card_pos.1 (by rw [card]; positivity)
  obtain ⟨a⟩ : Nonempty (Fin (τ + 1) ↪ BitString n) :=
    Function.Embedding.nonempty_of_card_le (by rwa [card_bitString, Fintype.card_fin])
  have each (j : Fin (τ + 1)) : ((unifOn S ne).prod (unif (BitString n))).UniformGiven (fun w => Ext w.1 (w.2 + a j))
      (fun w => (w.2, fun i : {i // i ≠ j} => Ext w.1 (w.2 + a i))) ε := by
    have uniform := nonMalleable ((unifOn S ne).map id) (law (· + a j))
      (hasMinEntropy_unifOn ne card.ge) (by rw [law_add_right, unif_eq_unifOn]; exact hasMinEntropy_unifOn _ room)
      (fun _ x => x) (fun i y => y - a j + a (j.succAbove i))
      fun i => .inr fun y e => j.succAbove_ne i (a.injective (by linear_combination e))
    rw [law, Law.map_prod_map, Law.uniformGiven_map] at uniform
    refine uniform.of_determined fun w _ w' _ e => ?_
    obtain ⟨same, outputs⟩ := Prod.mk.inj e
    refine Prod.ext (add_right_cancel same) (funext fun ⟨i, hi⟩ => ?_)
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hi
    simpa using congrFun outputs i
  -- The test asks whether the outputs are among the `2 ^ k` that the first source can produce.
  have test := Law.uniformGiven_iff.1 (uniformGiven_tuple each) fun y v => v ∈ S.image fun x j => Ext x (y + a j)
  rw [Law.ex_testFunction, Law.pr_eq_one_iff.2 fun w hw =>
    Finset.mem_image_of_mem _ (support_unifOn S ne ▸ (Law.mem_support_prod.1 hw).1)] at test
  have rare := ((unifOn S ne).prod (unif (BitString n))).ex_le_const (c := 2 ^ k / 2 ^ ((τ + 1) * m))
    (φ := fun w => (unif _).pr (· ∈ S.image fun x j => Ext x (w.2 + a j))) fun w => by
      rw [pr_unif_mem, Fintype.card_fun, card_bitString, Fintype.card_fin, ← pow_mul, mul_comm]
      push_cast
      exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_image_le.trans card.le) (by positivity)
  have half : (1 / 2 : ℝ) ≤ 2 ^ k / 2 ^ ((τ + 1) * m) := by push_cast at test; linarith
  rw [div_le_div_iff₀ two_pos (by positivity), one_mul, ← pow_succ] at half
  exact (pow_le_pow_iff_right₀ one_lt_two).1 half

end TwoSource
