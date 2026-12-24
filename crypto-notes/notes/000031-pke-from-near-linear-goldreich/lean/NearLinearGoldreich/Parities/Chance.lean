import ThreeXors.ThreeObjects.InvertingToDistinguishing.VotingForKeyBits
import Foundations.Prob.Bernoulli
import Foundations.Prob.Characters

/-! # Noise bits, repeated trials and a tail bound

A noise bit is a function of a uniform coin. Its bias is the mean of its sign, where `sign b` is (-1)^b. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich.Recovery
open Finset Function Pke
open Pke.F2 (sign)

variable {Ω Ω' I N N' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] [Fintype I] [Finite N] [Nonempty N]
  [Finite N'] [Nonempty N']

theorem ex_congr {α : Type} (μ : Law α) {φ ψ : α → ℝ} (h : ∀ a, φ a = ψ a) : μ.ex φ = μ.ex ψ := congrArg _ (funext h)

theorem abs_ex_le {α : Type} (μ : Law α) {φ : α → ℝ} {c : ℝ} (h : ∀ a, |φ a| ≤ c) : |μ.ex φ| ≤ c :=
  abs_le.2 ⟨μ.const_le_ex fun a => (abs_le.1 (h a)).1, μ.ex_le_const fun a => (abs_le.1 (h a)).2⟩

theorem ex_of_law {e : Ω' → Ω} (h : law e = unif Ω) (φ : Ω → ℝ) : ((unif Ω').ex fun ω => φ (e ω)) = (unif Ω).ex φ :=
  congrArg (·.ex φ) h

theorem pr_of_law {e : Ω' → Ω} (h : law e = unif Ω) (E : Ω → Prop) : ((unif Ω').pr fun ω => E (e ω)) = (unif Ω).pr E :=
  congrArg (·.pr E) h

/-- One of several independent values may be drawn again. -/
theorem ex_update [DecidableEq I] (j : I) (φ : (I → Ω) → ℝ) :
    (unif (I → Ω)).ex φ = (unif (I → Ω)).ex fun w => (unif Ω).ex fun a => φ (update w j a) :=
  congrArg (·.ex fun x => x) ((isPart_update (K := fun _ : I => Ω) j).law_eq φ)

/-- An experiment in two stages. -/
theorem mul_le_pr {E : Ω → Prop} {F : Ω × Ω' → Prop} {p q : ℝ} (hq : 0 ≤ q) (first : p ≤ (unif Ω).pr E)
    (second : ∀ ω, E ω → q ≤ (unif Ω').pr fun ω' => F (ω, ω')) : p * q ≤ (unif (Ω × Ω')).pr F := by
  classical
  refine (mul_le_mul_of_nonneg_right first hq).trans ?_
  rw [pr_unif_prod, mul_comm, Law.pr_eq, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun ω => ?_
  split_ifs with h
  · rw [mul_one]; exact second ω h
  · rw [mul_zero]; exact Law.pr_nonneg _ _

/-- Among k/p independent trials that succeed with probability p, all fail with probability at most 2^-k. -/
theorem some_trial {E : Ω → Prop} {p : ℝ} {k : ℕ} (h : p ≤ (unif Ω).pr E) (many : (k : ℝ) ≤ Fintype.card I * p) :
    1 - (1 / 2) ^ k ≤ (unif (I → Ω)).pr fun ω => ∃ i, E (ω i) := by
  have none := pr_unif_forall (ι := I) fun ω => ¬E ω
  have small := Prediction.vt_pow (Law.pr_le_one _ E) (many.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)))
  have same := Law.pr_mono (unif (I → Ω)) (E := fun ω => ¬∃ i, E (ω i)) (E' := fun ω => ∀ i, ¬E (ω i)) fun ω => not_exists.1
  rw [Law.pr_not] at none same
  linarith

/-- **Bernstein's bound,** for a sum of independent values of size at most 1, with second moment p and mean β p. -/
theorem pr_sum_nonpos {X : Ω → ℝ} {p β : ℝ} {k : ℕ} (bounded : ∀ ω, |X ω| ≤ 1) (β0 : 0 ≤ β) (β1 : β ≤ 1)
    (moment : ((unif Ω).ex fun ω => X ω ^ 2) ≤ p) (mean : β * p ≤ (unif Ω).ex X)
    (many : (k : ℝ) ≤ Fintype.card I * (β ^ 2 * p / 8)) : ((unif (I → Ω)).pr fun ω => ∑ i, X (ω i) ≤ 0) ≤ (1 / 2) ^ k := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : Ω → ℝ, g = fun ω => Real.exp (-(β / 4) * X ω) := ⟨_, rfl⟩
  have pos (ω) : 0 ≤ g ω := hg ▸ (Real.exp_pos _).le
  have one : (unif Ω).ex g ≤ 1 - β ^ 2 * p / 8 := by
    have a : (unif Ω).ex g ≤ (unif Ω).ex fun ω => 1 - β / 4 * X ω + β ^ 2 / 8 * X ω ^ 2 := Law.ex_mono _ fun ω => by
      have small : |-(β / 4) * X ω| ≤ 1 := (abs_mul ..).trans_le (mul_le_one₀ (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (bounded ω))
      rw [hg]
      linarith [le_of_abs_le (Real.abs_exp_sub_one_sub_id_le small), sq_nonneg (β * X ω)]
    rw [Law.ex_add, Law.ex_sub, Law.ex_const, Law.ex_const_mul, Law.ex_const_mul] at a
    have b := mul_le_mul_of_nonneg_left mean β0
    have c := mul_le_mul_of_nonneg_left moment (sq_nonneg β)
    linarith
  have nonneg := (unif Ω).const_le_ex pos
  calc _ ≤ (unif (I → Ω)).ex fun ω => ∏ i, g (ω i) := by
        rw [Law.pr_eq]
        refine Law.ex_mono _ fun ω => ?_
        rw [hg, ← Real.exp_sum, ← mul_sum]
        split_ifs with h
        · exact Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (by linarith) h)
        · exact (Real.exp_pos _).le
    _ = (unif Ω).ex g ^ Fintype.card I := by rw [ex_unif_prod fun _ : I => g, prod_const, card_univ]
    _ ≤ _ := (pow_le_pow_left₀ nonneg one _).trans (Prediction.vt_pow (by linarith) many)

/-! ## Noise bits -/

def bias (e : N → F2) : ℝ := (unif N).ex fun c => sign (e c)

theorem bias_eq (e : N → F2) : bias e = 1 - 2 * (unif N).pr fun c => e c = 1 := Law.ex_sign _ e

theorem abs_bias_le (e : N → F2) : |bias e| ≤ 1 := abs_ex_le _ fun _ => (F2.abs_sign _).le

theorem ex_bit (e : N → F2) (φ : F2 → ℝ) :
    ((unif N).ex fun c => φ (e c)) = (1 + bias e) / 2 * φ 0 + (1 - bias e) / 2 * φ 1 := by
  have linear (b : F2) : φ b = (φ 0 + φ 1) / 2 + (φ 0 - φ 1) / 2 * sign b := by
    rcases F2.eq_zero_or_one b with rfl | rfl
    · rw [F2.sign_zero]; ring
    · rw [F2.sign_one]; ring
  rw [ex_congr _ fun c => linear (e c), Law.ex_add, Law.ex_const, Law.ex_const_mul]
  unfold bias
  ring

theorem bias_threshold {a n : ℕ} [Nonempty (Fin n)] (h : a ≤ n) :
    bias (fun c : Fin n => if c.val < a then (1 : F2) else 0) = 1 - 2 * (a / n) := by
  have count : #{c : Fin n | (if c.val < a then (1 : F2) else 0) = 1} = a := by simpa [h] using Fin.card_filter_val_lt (n := n) (m := a)
  rw [bias_eq, pr_unif, count, Fintype.card_fin]

theorem bias_rational (e : N → F2) (h : 0 < bias e) : ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ bias e * q = p := by
  classical
  have := Fintype.ofFinite N
  have pos : (0 : ℝ) < Fintype.card N := Nat.cast_pos.2 Fintype.card_pos
  have eq : bias e * Fintype.card N = Fintype.card N - 2 * #{c | e c = 1} := by
    rw [bias_eq, pr_unif, sub_mul, mul_assoc, div_mul_cancel₀ _ pos.ne', one_mul]
  have lt : 2 * #{c | e c = 1} < Fintype.card N := (Nat.cast_lt (α := ℝ)).1 (by have := mul_pos h pos; push_cast; linarith)
  exact ⟨Fintype.card N - 2 * #{c | e c = 1}, _, by omega, Fintype.card_pos, eq.trans (by rw [Nat.cast_sub lt.le]; push_cast; rfl)⟩

/-- A noisier bit is the sum of a given noise bit and some further noise. -/
theorem exists_further_noise {ν : N → F2} {e : N' → F2} (pos : 0 < bias e) (le : bias e ≤ bias ν) :
    ∃ (C : Type) (_ : Finite C) (_ : Nonempty C) (f : C → F2), bias e = bias ν * bias f := by
  obtain ⟨p, q, -, q0, he⟩ := bias_rational e pos
  obtain ⟨p', q', p0, -, hν⟩ := bias_rational ν (pos.trans_le le)
  have n0 : 0 < 2 * (q * p') := by positivity
  have : Nonempty (Fin (2 * (q * p'))) := ⟨⟨0, n0⟩⟩
  have small : p * q' ≤ q * p' := (Nat.cast_le (α := ℝ)).1 (by
    have := mul_le_mul_of_nonneg_right le (show (0 : ℝ) ≤ q * q' by positivity)
    push_cast
    rw [← he, ← hν]
    linarith)
  refine ⟨Fin (2 * (q * p')), inferInstance, inferInstance, fun c => if c.val < q * p' - p * q' then 1 else 0, ?_⟩
  have ne : ((2 * (q * p') : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.2 n0).ne'
  refine mul_right_cancel₀ ne ?_
  rw [bias_threshold (by omega), mul_assoc, sub_mul, mul_assoc 2 (_ / _ : ℝ), div_mul_cancel₀ _ ne, Nat.cast_sub small]
  push_cast
  rw [← he, ← hν]
  ring

/-- Independent noise bits, one for each element of I. -/
def noiseString (I : Type) [Fintype I] (e : N → F2) : Law (I → F2) := law fun (c : I → N) i => e (c i)

/-- Biases multiply when noise is added. -/
theorem noiseString_add {e : Ω → F2} {ν : N → F2} {f : N' → F2} (h : bias e = bias ν * bias f) :
    noiseString I e = law fun (c : (I → N) × (I → N')) i => ν (c.1 i) + f (c.2 i) := by
  classical
  have same : bias (fun c : N × N' => ν c.1 + f c.2) = bias e := by
    rw [h]
    unfold bias
    simp only [ex_unif_pair, F2.sign_add, Law.ex_const_mul, mul_comm _ ((unif N').ex _)]
  rw [bias_eq, bias_eq] at same
  let η : Rate := ⟨(unif Ω).pr fun c => e c = 1, Law.pr_nonneg _ _, Law.pr_le_one _ _⟩
  let pair := (Equiv.arrowProdEquivProdArrow I (fun _ => N) fun _ => N').symm
  have := Fintype.ofFinite Ω
  have := Fintype.ofFinite (N × N')
  exact (law_eq_bernoulli (η := η) (ι := I) (X := e) rfl).trans
    ((law_equiv pair _).trans (law_eq_bernoulli (η := η) (X := fun c : N × N' => ν c.1 + f c.2)
      (show _ = (unif Ω).pr fun c => e c = 1 by linarith))).symm

end NearLinearGoldreich.Recovery
