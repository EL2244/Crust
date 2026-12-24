import OneHardCode.Rules.AndGates
import Shared.Probability.Fourier.Bias
import Shared.Probability.Concentration.Hoeffding

/-!
# Circuits with coins, and how to fix the coins for all inputs at once

The code is chosen after the decoder, so it is not enough to wire in coins that are good on average. But there are only
`2 ^ O(n²)` inputs, and a list of `O(n²)` times as many samples as one input needs is good for all of them. The paper calls this
a deterministic estimate.
-/

noncomputable section
namespace OneHardCode.WorstCase
open Complexity Fintype

variable {X X' Ω : Type} [AddCommGroup X] [AddCommGroup X'] {m n : ℕ}

/-- Any function of the Hamming weight has a small circuit, which counts the ones in unary. -/
theorem ands_of_weight (φ : ℕ → F2) (n : ℕ) : Ands (fun x : Fin n → F2 => φ (hammingNorm x)) (n * (n + 1)) := by
  have count (S : Finset (Fin n)) : Ands (fun (x : Fin n → F2) (k : ZMod (n + 1)) =>
      if ((S.filter (x · ≠ 0)).card : ZMod (n + 1)) = k then (1 : F2) else 0) (S.card * (n + 1)) := by
    induction S using Finset.induction_on with
    | empty => exact .of_affine (by simp only [Finset.filter_empty]; exact .const _)
    | insert i S new ih =>
      refine (((Ands.affine fun x : Fin n → F2 => x i).map₂ ih fun b old k => old k + b * (old (k - 1) - old k)).congr
        fun x => funext fun k => ?_).mono (by simp [Finset.card_insert_of_notMem new, add_mul, add_comm])
      rcases F2.eq_zero_or_one (x i) with e | e <;> simp [Finset.filter_insert, e, new, eq_sub_iff_add_eq]
  refine (((count .univ).post fun table => ∑ k, table k * φ k.val).congr fun x => ?_).mono (by simp)
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ZMod.val_natCast]
  exact congrArg φ (Nat.mod_eq_of_lt (Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (card_fin n).le))).symm

/-- The union bound over all inputs. -/
theorem card_mul_exp_le [Module F2 X] [Fintype X] (k : ℕ) : card X * Real.exp (-(dim X + k : ℕ)) ≤ 1 / 2 ^ k := by
  have size : card X = 2 ^ dim X := Module.card_eq_pow_finrank (K := F2)
  rw [size, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul,
    ← mul_one ((dim X + k : ℕ) : ℝ), Real.exp_nat_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  exact pow_le_pow_left₀ two_pos.le Real.exp_one_gt_two.le _

theorem sum_bitSign (b : Fin n → F2) : ∑ i, bitSign (b i) = n - (2 * hammingNorm b : ℕ) := by
  rw [eq_sub_iff_add_eq, hammingNorm, Finset.card_filter, Finset.mul_sum, Nat.cast_sum, ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun i _ => ?_).trans (by simp)
  rcases F2.eq_zero_or_one (b i) with e | e <;> norm_num [e]

/-- `f x` is the mean of the sign `±1` that a random circuit with `n` AND gates outputs on `x`. -/
def IsBias (f : X → ℝ) (n : ℕ) : Prop :=
  ∃ μ : Law (X → F2), (∀ p ∈ μ.support, Ands p n) ∧ ∀ x, f x = μ.ex fun p => bitSign (p x)

namespace IsBias
variable {f g : X → ℝ}

theorem abs_le (h : IsBias f n) (x : X) : |f x| ≤ 1 :=
  let ⟨μ, _, e⟩ := h
  e x ▸ μ.abs_ex_le_const fun _ => (abs_bitSign _).le

theorem ex (ρ : Law Ω) {f : Ω → X → ℝ} (h : ∀ ω, IsBias (f ω) n) : IsBias (fun x => ρ.ex fun ω => f ω x) n := by
  choose μ small e using h
  exact ⟨ρ.bind μ, fun p hp => let ⟨ω, _, hp⟩ := Law.mem_support_bind.1 hp; small ω p hp, fun x => ρ.ex_congr fun ω => e ω x⟩

theorem mul (hf : IsBias f m) (hg : IsBias g n) : IsBias (fun x => f x * g x) (m + n) := by
  obtain ⟨μ, small, e⟩ := hf
  obtain ⟨ν, small', e'⟩ := hg
  refine ⟨(μ.prod ν).map fun p x => p.1 x + p.2 x, fun _ hp => ?_, fun x => ?_⟩
  · rw [Law.mem_support_map] at hp
    obtain ⟨p, hp, rfl⟩ := hp
    exact (small _ (Law.mem_support_prod.1 hp).1).add (small' _ (Law.mem_support_prod.1 hp).2)
  · simp only [e, e', Law.ex_map, bitSign_add]
    exact (Law.ex_prod_mul _ _ _ _).symm

theorem mul_bitSign (h : IsBias f n) (b : F2) : IsBias (fun x => f x * bitSign b) n :=
  h.mul (n := 0) ⟨.pure fun _ => b, by simpa using Ands.of_affine (.const b), fun _ => rfl⟩

theorem pre (h : IsBias f n) (a : X' → X) (ha : Affine a := by affine) : IsBias (fun x => f (a x)) n :=
  let ⟨μ, small, e⟩ := h
  ⟨μ.map fun p x => p (a x), fun _ hp => let ⟨p, hp, e⟩ := Law.mem_support_map.1 hp; e ▸ (small p hp).pre a ha, fun _ => e _⟩

/-- The majority of one list of `K` samples has the sign of `f` at every input where `|f|` exceeds `1 / M`. -/
theorem exists_sign [Module F2 X] [Finite X] (h : IsBias f n) {M K : ℕ} (pos : 0 < M) (many : 2 * M ^ 2 * (dim X + 2) ≤ K) :
    ∃ D : X → F2, Ands D (K * (K + 1) + K * n) ∧ ∀ x, -(1 / M) ≤ bitSign (D x) * f x := by
  have := Fintype.ofFinite X
  obtain ⟨μ, small, e⟩ := h
  have hoeffding : Real.exp (-(2 * card (Fin K) * (1 / M) ^ 2 / (1 - -1) ^ 2)) ≤ Real.exp (-(dim X + 2 : ℕ)) := by
    refine Real.exp_le_exp.2 (neg_le_neg (le_trans (b := (K : ℝ) / (2 * M ^ 2 : ℕ)) ?_ (le_of_eq ?_)))
    · exact (le_div_iff₀' (by positivity)).2 (by exact_mod_cast many)
    · rw [card_fin]; push_cast; field_simp; ring
  obtain ⟨p, hp, close⟩ := Law.exists_sample_forall_abs_lt (μ := μ) (ι := Fin K) (ε := 1 / M) .univ (fun x p => bitSign (p x))
    (fun _ _ _ => _root_.abs_le.1 (abs_bitSign _).le) (by positivity) (by
      rw [Finset.card_univ]
      linarith [card_mul_exp_le (X := X) 2, mul_le_mul_of_nonneg_left hoeffding (card X).cast_nonneg])
  refine ⟨fun x => if K < 2 * hammingNorm (p · x) then 1 else 0, ((ands_of_weight (if K < 2 * · then 1 else 0) K).comp
    (Ands.pi (f := fun x i => p i x) fun i => small _ (hp i))).mono (by simp), fun x => ?_⟩
  obtain ⟨lower, upper⟩ := abs_lt.1 (close x (by simp))
  rw [sum_bitSign (p · x), ← e, card_fin] at lower upper
  dsimp only
  split_ifs with most
  · rw [bitSign_one]
    linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ((Nat.cast_le (α := ℝ)).2 most.le)) K.cast_nonneg]
  · rw [bitSign_zero]
    linarith [div_nonneg (sub_nonneg.2 ((Nat.cast_le (α := ℝ)).2 (not_lt.1 most))) K.cast_nonneg]

end IsBias

/-- One list of coins contains a success for every input on which success is not too rare. -/
theorem exists_hitting_list [Module F2 X] [Finite X] (μ : Law Ω) (E : X → Ω → Prop) {M : ℕ} (pos : 0 < M) :
    ∃ list : Fin (M * (dim X + 1)) → Ω, (∀ i, list i ∈ μ.support) ∧ ∀ x, 1 / M ≤ μ.pr (E x) → ∃ i, E x (list i) := by
  have := Fintype.ofFinite X
  have missed (x : X) : ((μ.iid (Fin (M * (dim X + 1)))).pr fun list => 1 / M ≤ μ.pr (E x) ∧ ∀ i, ¬E x (list i)) ≤
      Real.exp (-(dim X + 1 : ℕ)) := by
    by_cases likely : 1 / M ≤ μ.pr (E x)
    · refine (Law.pr_mono _ fun _ => And.right).trans ((μ.pr_iid_forall (¬E x ·)).trans_le ?_)
      refine (pow_le_pow_left₀ (Law.pr_nonneg _ _) (b := Real.exp (-(1 / M)))
        (by linarith [μ.pr_not (E x), Real.add_one_le_exp (-(1 / M))]) _).trans_eq ?_
      rw [← Real.exp_nat_mul, card_fin]
      exact congrArg _ (by push_cast; field_simp)
    · exact (Law.pr_eq_zero _ fun _ h => likely h.1).trans_le (Real.exp_pos _).le
  obtain ⟨list, valid, hits⟩ := (μ.iid (Fin (M * (dim X + 1)))).exists_not_of_pr_lt_one <|
    (Law.pr_exists_le_card_mul_const _ missed).trans_lt ((card_mul_exp_le (X := X) 1).trans_lt (by norm_num))
  exact ⟨list, Law.mem_support_pi.1 valid, fun x likely => by_contra fun none => hits ⟨x, likely, not_exists.1 none⟩⟩

end OneHardCode.WorstCase
