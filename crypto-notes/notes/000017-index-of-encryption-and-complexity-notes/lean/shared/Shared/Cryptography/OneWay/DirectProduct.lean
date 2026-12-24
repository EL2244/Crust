import Shared.Cryptography.Definitions.Pseudorandomness
import Shared.Cryptography.Indist
import Shared.Cryptography.OneWay.Counting

/-!
# Yao's direct product theorem

If solutions can be checked, and every small circuit fails noticeably often on one instance, then small circuits hardly
ever solve many independent instances at once.
-/

noncomputable section
namespace Cryptography
open Complexity Finset Function

variable {X Y ι : Type} [Bits X] [Bits Y] [Nonempty X] [Fintype ι] {s t v : ℕ} {p γ : ℝ}

/-- `V` checks a solution. To solve one instance, the reduction hides it among random ones and tries `t` times. -/
theorem direct_product {μ : Law Y} {V : Y × X → F2} (hV : HasCirc V v) (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (hard : ∀ B : Y → X, HasCirc B (t * (v + 2 * s + 3 * len X)) → (μ.pr fun y => V (y, B y) = 1) ≤ p)
    {A : (ι → Y) → ι → X} (hA : HasCirc A s) :
    ((μ.iid ι).pr fun y => ∀ i, V (y i, A y i) = 1) ≤ (p + (1 - γ) ^ t) ^ Fintype.card ι + Fintype.card ι * γ := by
  classical
  let wins (i : ι) (y : Y) (z : ι → Y) : Prop := V (y, A (update z i y) i) = 1
  let easy (i : ι) (y : Y) : Prop := γ < (μ.iid ι).pr (wins i y)
  have tries (i : ι) (z : Fin t → ι → Y) : (μ.pr fun y => ∃ j, wins i y (z j)) ≤ p := by
    have one (j : Fin t) : HasCirc (fun y => A (update (z j) i y) i) s :=
      (IsProj.apply i).comp_circ (hA.comp_proj (by fun_prop))
    obtain ⟨B, small, passes⟩ := exists_hasCirc_passing (fun j => (one j).share hV) one
    refine (μ.pr_mono fun y h => ?_).trans (hard B (small.mono (Nat.mul_le_mul (by simp) (by omega))))
    obtain ⟨j, hj, e⟩ := passes y h
    exact e ▸ hj
  have few_easy (i : ι) : μ.pr (easy i) ≤ p + (1 - γ) ^ t := by
    have nonneg : 0 ≤ (1 - γ) ^ t := pow_nonneg (sub_nonneg.2 h1) t
    refine (μ.pr_le_ex (φ := fun y => (((μ.iid ι).iid (Fin t)).pr fun z => ∃ j, wins i y (z j)) + (1 - γ) ^ t)
      (fun _ => add_nonneg (Law.pr_nonneg _ _) nonneg) fun y hy => ?_).trans ?_
    · have fails := (μ.iid ι).pr_iid_forall (ι := Fin t) fun z => ¬wins i y z
      simp only [← not_exists, Law.pr_not, Fintype.card_fin] at fails
      linarith [pow_le_pow_left₀ (sub_nonneg.2 (Law.pr_le_one _ _)) (sub_le_sub_left (le_of_lt hy) 1) t]
    · rw [Law.ex_add, Law.ex_const]
      exact add_le_add ((Law.ex_comm _ _ _).trans_le (((μ.iid ι).iid (Fin t)).ex_le_const (tries i))) le_rfl
  refine (Law.pr_le_add _ (F := fun y => ∀ i, easy i (y i)) (G := fun y => ∃ i, ¬easy i (y i) ∧ V (y i, A y i) = 1)
    fun y h => (em _).imp_right fun no => (not_forall.1 no).imp fun i hi => ⟨hi, h i⟩).trans (add_le_add ?_ ?_)
  · rw [Law.pr_pi_forall]
    exact (prod_le_prod₀ (fun _ _ => Law.pr_nonneg _ _) fun i _ => few_easy i).trans_eq (by simp)
  · refine Law.pr_exists_le_card_mul_const _ fun i => ?_
    refine ((Law.pr_pi_update _ i _).trans (Law.ex_comm _ _ _)).trans_le (μ.ex_le_const fun y => ?_)
    change ((μ.iid ι).pr fun z => ¬easy i (update z i y i) ∧ V (update z i y i, A (update z i y) i) = 1) ≤ γ
    simp only [update_self]
    by_cases h : easy i y
    · simpa [h] using h0
    · exact (Law.pr_mono _ fun _ h => h.2).trans (not_lt.1 h)

/-- **A weak one-way function gives a strong one.** If inverting `f` fails with probability `1 / q`, then `2 q k` copies
of `f` are inverted with probability about `2 ^ (-k)` at most. -/
theorem OneWay.pi [Finite X] [Faithful Y] {f : X → Y} {c q G : ℕ} (hq : 0 < q) (hG : 0 < G) (circ : HasCirc f c)
    (h : OneWay f (2 * q * G * (c + 2 * len Y + 2 * s + 3 * len X)) (1 - 1 / q)) (k : ℕ) :
    OneWay (fun (x : Fin (2 * q * k) → X) i => f (x i)) s (1 / 2 ^ k + 2 * q * k / G) := by
  classical
  have q0 : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have le_one {N : ℕ} (hN : 0 < N) : (1 / N : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hN) N.cast_nonneg
  have halves {N : ℕ} (hN : 0 < N) (k : ℕ) : (1 - 1 / N : ℝ) ^ (N * k) ≤ 1 / 2 ^ k := by
    have N0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
    rw [pow_mul, ← one_div_pow]
    refine pow_le_pow_left₀ (pow_nonneg (sub_nonneg.2 (le_one hN)) _) ?_ k
    calc _ ≤ Real.exp (-(1 / N)) ^ N :=
          pow_le_pow_left₀ (sub_nonneg.2 (le_one hN)) (by linarith [Real.add_one_le_exp (-(1 / N))]) N
      _ = 1 / Real.exp 1 := by rw [← Real.exp_nat_mul, mul_neg, mul_one_div_cancel N0.ne', Real.exp_neg, one_div]
      _ ≤ _ := one_div_le_one_div_of_le two_pos (by linarith [Real.add_one_le_exp 1])
  intro A hA
  have check : HasCirc (fun p : Y × X => if f p.2 = p.1 then (1 : F2) else 0) (c + 2 * len Y) :=
    (circ.comp_proj IsProj.id.snd).eqTest (IsProj.id.fst.hasCirc (s := 0))
  have bound := direct_product (μ := law f) (t := 2 * q * G) (p := 1 - 1 / q) check (by positivity) (le_one hG)
    (fun B hB => by simpa using h B hB) hA
  rw [Law.iid, ← law_pi_eq_pi, Fintype.card_fin] at bound
  refine le_trans (le_trans ?_ bound) (add_le_add ?_ (by simp [div_eq_mul_inv]))
  · rw [pr_law]
    exact Law.pr_mono _ fun x e i => ite_eq_left (congrFun e i)
  have miss : (1 - 1 / G : ℝ) ^ (2 * q * G) ≤ 1 / (2 * q) :=
    (mul_comm G _ ▸ halves hG (2 * q)).trans
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.lt_two_pow_self.le))
  refine (pow_le_pow_left₀ (add_nonneg (sub_nonneg.2 (le_one hq)) (pow_nonneg (sub_nonneg.2 (le_one hG)) _)) ?_ _).trans
    (halves (Nat.mul_pos two_pos hq) k)
  push_cast
  linarith [show (1 / q : ℝ) = 2 * (1 / (2 * q)) by ring]

end Cryptography
