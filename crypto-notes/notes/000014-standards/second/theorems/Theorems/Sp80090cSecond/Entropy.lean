import Mathlib.Analysis.SpecialFunctions.Log.Base
import Standards.Basic.Lemmas
import Standards.Sp80090cSecond

/-! # SP 800-90C, second text: min-entropy -/
namespace Standards.Sp80090cSecond
open Finset
variable {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq γ] {p : α → ℝ} {q : β → ℝ} {a b : ℝ}

def Distribution (p : α → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- A.1.1: the best guess is correct with a probability of no more than `2^(-a)`. -/
def HasEntropy (p : α → ℝ) (a : ℝ) : Prop := ∀ x, p x ≤ 2 ^ (-a)

/-- Appendix D. -/
noncomputable def minEntropy [Nonempty α] (p : α → ℝ) : ℝ := -Real.logb 2 (univ.sup' univ_nonempty p)

/-- The distribution of two independent values, and of a function of a value. -/
def independent (p : α → ℝ) (q : β → ℝ) (x : α × β) : ℝ := p x.1 * q x.2
def image (f : α → γ) (p : α → ℝ) (z : γ) : ℝ := ∑ x with f x = z, p x

theorem hasEntropy_iff [Nonempty α] (hp : Distribution p) : HasEntropy p a ↔ a ≤ minEntropy p := by
  have pos : 0 < univ.sup' univ_nonempty p := by
    by_contra h
    have := sum_nonpos fun x hx => (le_sup' p hx).trans (not_lt.1 h)
    linarith [hp.2]
  simp [minEntropy, le_neg (a := a), Real.logb_le_iff_le_rpow one_lt_two pos, HasEntropy]

omit [Fintype α] [Fintype β] in
/-- Items 7 and 8 of 2.6. -/
theorem HasEntropy.independent (hp : HasEntropy p a) (hq : HasEntropy q b) (h : ∀ y, 0 ≤ q y) :
    HasEntropy (independent p q) (a + b) := fun x => by
  rw [neg_add, Real.rpow_add two_pos]
  exact mul_le_mul (hp _) (hq _) (h _) (by positivity)

/-- A combination that is injective in its first argument keeps the entropy of that argument. -/
theorem HasEntropy.combine {f : α × β → γ} (hf : ∀ y, Function.Injective fun x => f (x, y)) (hp : HasEntropy p a)
    (hq : Distribution q) : HasEntropy (image f (Sp80090cSecond.independent p q)) a := fun z => by
  simp only [image, sum_filter, Fintype.sum_prod_type_right, Sp80090cSecond.independent]
  calc _ ≤ ∑ y, 2 ^ (-a) * q y := sum_le_sum fun y _ => ?_
    _ = _ := by rw [← mul_sum, hq.2, mul_one]
  have := hq.1 y
  rw [← sum_filter]
  refine (sum_le_card_nsmul _ _ _ fun x _ => mul_le_mul_of_nonneg_right (hp x) this).trans ?_
  have : #{x | f (x, y) = z} ≤ 1 := card_le_one.2 fun _ h _ h' => hf y ((mem_filter.1 h).2.trans (mem_filter.1 h').2.symm)
  rw [nsmul_eq_mul]
  exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast this)

instance {n} : Fintype (Vector Bool n) :=
  .ofEquiv (Fin n → Bool) ⟨.ofFn, fun X i => X[i], fun _ => by simp, fun _ => by simp⟩

/-- 6.4: the output has the entropy of the entropy-source bits, and no less than that of the DRBG bits if the
sources fail. -/
theorem HasEntropy.xor {n} {p q : Vector Bool n → ℝ} :
    (HasEntropy p a → Distribution q → HasEntropy (image (fun x => x.1 ^^^ x.2) (Sp80090cSecond.independent p q)) a) ∧
    (HasEntropy p a → Distribution q → HasEntropy (image (fun x => x.2 ^^^ x.1) (Sp80090cSecond.independent p q)) a) := by
  constructor <;> refine combine fun y x x' h => ?_ <;> ext1 i hi <;>
    have := congrArg (·[i]) h <;> simp only [getElem_xor] at this <;> simpa using this

/-- 2.1: cutting off `k` bits costs at most `k` bits of entropy, so a string of `n + k` bits with as much entropy
leaves `n` bits with entropy `n`. -/
theorem HasEntropy.truncate {n k} {p : Vector Bool n × Vector Bool k → ℝ} (hp : HasEntropy p a) :
    HasEntropy (image Prod.fst p) (a - k) := fun z => by
  have : Fintype.card (Vector Bool k) = 2 ^ k := by rw [Fintype.ofEquiv_card]; simp
  simp only [image, sum_filter, Fintype.sum_prod_type_right, sum_ite_eq', mem_univ, ite_true]
  refine (sum_le_card_nsmul _ _ _ fun y _ => hp (z, y)).trans_eq ?_
  rw [card_univ, this, neg_sub, Real.rpow_sub two_pos, Real.rpow_neg two_pos.le]
  simp [div_eq_mul_inv]

/-- The entropy per bit may fall below the bound of 2.1, if the whole deficit lies in the bits that are kept. -/
theorem fullEntropy_truncate : ∃ (p : Vector Bool 1 × Vector Bool 1 → ℝ) (a : ℚ), Distribution p ∧ HasEntropy p a ∧
    FullEntropy 2 a ∧ ∀ b : ℚ, FullEntropy 1 b → ¬HasEntropy (image Prod.fst p) b := by
  have sum (f : Vector Bool 1 → ℝ) : ∑ x, f x = f #v[true] + f #v[false] := by
    rw [← Fintype.sum_bool fun b => f #v[b]]
    exact (Fintype.sum_bijective (fun b : Bool => #v[b]) (by decide) _ _ fun _ => rfl).symm
  let a : ℚ := 2 - 2 ^ (-31 : ℤ)
  have power {x y : ℝ} (h : x < y) : (2 : ℝ) ^ x < 2 ^ y := Real.rpow_lt_rpow_of_exponent_lt one_lt_two h
  have low : 1 / 4 < (2 : ℝ) ^ (-a : ℝ) := (power (x := -2) (by norm_num [a])).trans_eq' (by norm_num [Real.rpow_neg])
  have high : (2 : ℝ) ^ (-a : ℝ) < 1 / 2 := (power (y := -1) (by norm_num [a])).trans_eq (by norm_num [Real.rpow_neg])
  refine ⟨fun x => if x.1[0] then 2 ^ (-a : ℝ) else 1 / 2 - 2 ^ (-a : ℝ), a, ⟨fun x => ?_, ?_⟩, fun x => ?_,
    by norm_num [FullEntropy, a], fun b hb h => ?_⟩
  · dsimp only; split; exacts [by positivity, by linarith]
  · simp only [Fintype.sum_prod_type, sum]; simp; ring
  · dsimp only; split <;> linarith
  · have h := h #v[true]
    simp only [image, sum_filter, Fintype.sum_prod_type_right, sum] at h
    have hb : ((1 - 2 ^ (-32 : ℤ) : ℚ) : ℝ) ≤ b := by exact_mod_cast (one_mul _).symm.trans_le hb
    have := power (show (-b : ℝ) < 1 + -a by norm_num [a] at hb ⊢; linarith)
    rw [Real.rpow_add two_pos, Real.rpow_one] at this
    simp at h; linarith

end Standards.Sp80090cSecond
