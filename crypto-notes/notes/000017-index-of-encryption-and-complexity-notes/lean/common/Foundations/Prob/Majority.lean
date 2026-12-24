import Foundations.Circuit.Majority
import Foundations.Prob.Uniform

/-! Majority vote over independent runs: a tail bound, by Markov's inequality applied to an exponential moment,
and the passage from a random circuit with bounded error on each input to a single circuit. -/

noncomputable section

namespace Pke

open Finset

section Tail
variable {ι : Type} [Fintype ι] {Ω : ι → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]

/-- Chernoff bound: if independent events each have probability at least `1 / 2 + η`, then at most half of them
occur only with probability at most `(1 - η ^ 2) ^ |ι|`. -/
theorem pr_card_le_card_not {E : ∀ i, Ω i → Prop} [∀ i, DecidablePred (E i)] {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ i, 1 / 2 + η ≤ (unif (Ω i)).pr (E i)) :
    ((unif (∀ i, Ω i)).pr fun ω => #{i | E i (ω i)} ≤ #{i | ¬E i (ω i)}) ≤ (1 - η ^ 2) ^ Fintype.card ι := by
  set L := 1 + 2 * η with hL
  have one_le : 1 ≤ L := by linarith
  have pos : 0 < L := by linarith
  let φ (i : ι) (ω : Ω i) : ℝ := if E i ω then L⁻¹ else L
  have nonneg (i ω) : 0 ≤ φ i ω := by simp only [φ]; split_ifs <;> positivity
  have factor (i : ι) : (unif (Ω i)).ex (φ i) ≤ 1 - η ^ 2 := by
    have affine : φ i = fun ω => L - (L - L⁻¹) * if E i ω then 1 else 0 := by
      funext ω
      simp only [φ]
      split_ifs <;> ring
    rw [affine, Law.ex_sub, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq]
    have gap : 0 ≤ L - L⁻¹ := sub_nonneg.2 ((inv_le_one_of_one_le₀ one_le).trans one_le)
    have value : (L - L⁻¹) * (1 / 2 + η) = (L ^ 2 - 1) / 2 := by
      rw [show 1 / 2 + η = L / 2 by linarith]
      field_simp
    nlinarith [mul_le_mul_of_nonneg_left (h i) gap, sq_nonneg η]
  calc _ ≤ (unif (∀ i, Ω i)).pr fun ω => 1 ≤ ∏ i, φ i (ω i) := by
        refine Law.pr_mono _ fun ω hω => ?_
        rw [prod_ite, prod_const, prod_const, inv_pow, ← div_eq_inv_mul, one_le_div (by positivity)]
        exact pow_le_pow_right₀ one_le hω
    _ ≤ ∏ i, (unif (Ω i)).ex (φ i) := by
        simpa only [div_one, ex_unif_prod] using (unif (∀ i, Ω i)).pr_ge_le
          (φ := fun ω => ∏ i, φ i (ω i)) (fun ω => prod_nonneg fun i _ => nonneg i (ω i)) one_pos
    _ ≤ ∏ _i : ι, (1 - η ^ 2) := prod_le_prod₀ (fun i _ => Law.ex_nonneg _ _ (nonneg i)) fun i _ => factor i
    _ = _ := by rw [prod_const, card_univ]

/-- If independent bits each equal `c` with probability at least `1 / 2 + η`, their majority differs from `c`
with probability at most `(1 - η ^ 2) ^ |ι|`. -/
theorem pr_majority_ne_le {X : ∀ i, Ω i → F2} {c : F2} {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ i, 1 / 2 + η ≤ (unif (Ω i)).pr fun ω => X i ω = c) :
    ((unif (∀ i, Ω i)).pr fun ω => (majority fun i => X i (ω i)) ≠ c) ≤ (1 - η ^ 2) ^ Fintype.card ι :=
  (Law.pr_mono _ fun _ => card_le_of_majority_ne).trans (pr_card_le_card_not (E := fun i ω => X i ω = c) hη h)

end Tail

/-- Adleman's argument: take the majority of independent runs, then fix coins that work for every input. -/
theorem hasCirc_of_random {α Ω : Type} [Bits α] [Faithful α] [Finite Ω] [Nonempty Ω] {f : α → F2} {A : Ω → α → F2}
    {S : ℕ} (hA : ∀ ω, HasCirc (A ω) S) (h : ∀ x, ((unif Ω).pr fun ω => A ω x ≠ f x) ≤ 1 / 4) :
    HasCirc f (64 * (len α + 1) * (S + (len α + 8) ^ 2)) := by
  have : Finite α := .of_injective _ Faithful.inj
  have := Fintype.ofFinite α
  -- the number of runs lies between 32 (len α + 1) and 64 (len α + 1)
  set b := Nat.log 2 (len α + 1) + 6
  have upper : 2 ^ b ≤ 64 * (len α + 1) := by
    have := Nat.pow_log_le_self 2 (len α).add_one_ne_zero
    rw [pow_add]
    omega
  have lower : 16 * (len α + 1) ≤ 2 ^ b - 1 := by
    have := Nat.lt_pow_succ_log_self one_lt_two (len α + 1)
    rw [pow_add]
    omega
  have short : b + 2 ≤ len α + 8 := by
    have := Nat.log_lt_self 2 (len α).add_one_ne_zero
    omega
  have rare (x : α) : ((unif (Fin (2 ^ b - 1) → Ω)).pr fun ω => (majority fun i => A (ω i) x) ≠ f x) ≤
      (1 / 2) ^ (len α + 1) := by
    refine (pr_majority_ne_le (X := fun _ ω => A ω x) (η := 1 / 4) (by norm_num) fun _ => ?_).trans ?_
    · have := h x
      rw [Law.pr_not] at this
      linarith
    · rw [Fintype.card_fin]
      refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) lower).trans ?_
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  obtain ⟨ω, good⟩ := (unif _).exists_forall_not <| (sum_le_card_nsmul univ _ _ fun x _ => rare x).trans_lt <| by
    have count : (Fintype.card α : ℝ) ≤ 2 ^ len α := by exact_mod_cast card_le_two_pow_len
    rw [card_univ, nsmul_eq_mul, one_div, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]
    exact count.trans_lt (pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self _))
  refine (((hasCirc_majority b).comp (HasCirc.pi_const fun i => hA (ω i))).congr
    fun x => (not_not.1 (good x)).symm).mono ?_
  rw [Fintype.card_fin, mul_add, add_comm]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul upper (Nat.pow_le_pow_left short 2))

end Pke
