import Shared.Cryptography.Indist
import Shared.Cryptography.OneWay.Counting
import Shared.Cryptography.OneWay.Sampling

/-!
# Goldreich–Levin over any finite field

To test whether `x i = a`, add a uniform `τ` to `r i` and `τ a` to the inner product. The pair is still genuine if the guess
is right, and uniform if it is wrong. The distinguisher's acceptance probability is estimated at pairwise independent points,
whose inner products are guessed. The size and the loss are polynomial in the size of the field.
-/

noncomputable section
namespace Cryptography
open Complexity Finset

variable {K ι : Type} [Field K] [Fintype K] [Fintype ι] [DecidableEq ι]

/-- The pair that tests the guess `x i = a`, made from `v = (r, τ)` and the inner product `z` of `r` and `x`. -/
def guessTest (i : ι) (a : K) (v : (ι → K) × K) (z : K) : (ι → K) × K := (v.1 + Pi.single i v.2, z + v.2 * a)

theorem law_guessTest_right (x : ι → K) (i : ι) :
    (law fun v : (ι → K) × K => guessTest i (x i) v (v.1 ⬝ᵥ x)) = law fun r : ι → K => (r, r ⬝ᵥ x) := by
  rw [law_prod']
  refine (Law.bind_congr _ fun τ => ?_).trans (Law.bind_const _ _)
  rw [← law_comp (law_add_right (Pi.single i τ)) fun r : ι → K => (r, r ⬝ᵥ x)]
  simp only [guessTest, add_dotProduct, single_dotProduct]

theorem law_guessTest_wrong {x : ι → K} {i : ι} {a : K} (ne : a ≠ x i) :
    (law fun v : (ι → K) × K => guessTest i a v (v.1 ⬝ᵥ x)) = unif _ := by
  refine law_bijective (Finite.surjective_iff_bijective.1 fun ⟨r, u⟩ => ?_)
  obtain ⟨τ, hτ⟩ : ∃ τ, τ * (a - x i) = u - r ⬝ᵥ x := ⟨_, div_mul_cancel₀ _ (sub_ne_zero.2 ne)⟩
  refine ⟨(r - Pi.single i τ, τ), Prod.ext (sub_add_cancel ..) ?_⟩
  simp only [guessTest, sub_dotProduct, single_dotProduct]
  linear_combination hτ

/-- A bound on the number of sample points, for `n` hidden elements of a field of size `q` and the accuracy `1 / M`. -/
def glPoints (n q M : ℕ) : ℕ := q * (8 * n * q * M ^ 2 + 1)

variable {ν M : ℕ}

/-- The guess `x i = a` passes if `D` accepts about a fraction `g.2 / (4 M)` of its tests. `g.1` guesses inner products. -/
def GuessPasses (D : (ι → K) × K → F2) (ω : ((ι → K) × K) × (Fin ν → (ι → K) × K))
    (g : (K × (Fin ν → K)) × Fin (4 * M + 1)) (i : ι) (a : K) : Prop :=
  |(#{c : Fin ν → K | D (guessTest i a (affinePoint c ω) (affinePoint c g.1)) = 1} : ℝ) / Fintype.card (Fin ν → K) -
    g.2.val * (1 / (4 * M))| < 2 * (1 / (4 * M))

/-- If `D` distinguishes, then for most sample points some guesses make exactly the right values pass. -/
theorem le_pr_guessPasses {D : (ι → K) × K → F2} {x : ι → K} (hM : 0 < M)
    (gap : 1 / M ≤ |((unif (ι → K)).pr fun r => D (r, r ⬝ᵥ x) = 1) - (unif _).pr (D · = 1)|)
    (enough : 8 * Fintype.card ι * Fintype.card K * M ^ 2 ≤ Fintype.card (Fin ν → K)) :
    1 / 2 ≤ (unif _).pr fun ω => ∃ g, ∀ i a, GuessPasses (ν := ν) (M := M) D ω g i a ↔ a = x i := by
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have m0 : (0 : ℝ) < Fintype.card (Fin ν → K) := Nat.cast_pos.2 Fintype.card_pos
  let accepts (t : ι × K) (v : (ι → K) × K) : Prop := D (guessTest t.1 t.2 v (v.1 ⬝ᵥ x)) = 1
  have far := Law.pr_exists_le_card_mul_const _ fun t => pr_count_far_le
    (law_affinePoint_pair (K := K) (V := (ι → K) × K) (ν := ν)) law_affinePoint (accepts t) (δ := 1 / (4 * M)) (by positivity)
  have half : Fintype.card (ι × K) * (1 / (4 * (1 / (4 * M)) ^ 2 * Fintype.card (Fin ν → K))) ≤ (1 / 2 : ℝ) :=
    calc _ = (8 * Fintype.card ι * Fintype.card K * M ^ 2 : ℕ) / Fintype.card (Fin ν → K) / (2 : ℝ) := by
          rw [Fintype.card_prod]; push_cast; field_simp; ring
      _ ≤ _ := by gcongr; exact div_le_one_of_le₀ (Nat.cast_le.2 enough) m0.le
  refine le_trans (by norm_num) (((sub_le_sub_left (far.trans half) 1).trans (Law.pr_not _ _).ge).trans
    (Law.pr_mono _ fun ω near => ?_))
  set p := (unif (ι → K)).pr fun r => D (r, r ⬝ᵥ x) = 1
  obtain ⟨j, hj⟩ : ∃ j : Fin (4 * M + 1), |p - j.val * (1 / (4 * M))| ≤ 1 / (4 * M) := by
    have p0 : 0 ≤ p * (4 * M) := mul_nonneg (Law.pr_nonneg _ _) (by positivity)
    refine ⟨⟨⌊p * (4 * M)⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le ?_)⟩, ?_⟩
    · push_cast
      exact mul_le_of_le_one_left (by positivity) (Law.pr_le_one _ _)
    · rw [show p - ⌊p * (4 * M)⌋₊ * (1 / (4 * M)) = (p * (4 * M) - ⌊p * (4 * M)⌋₊) / (4 * M) by field_simp,
        abs_of_nonneg (div_nonneg (sub_nonneg.2 (Nat.floor_le p0)) (by positivity))]
      exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one (p * (4 * M))]) (by positivity)
  refine ⟨((ω.1.1 ⬝ᵥ x, fun l => (ω.2 l).1 ⬝ᵥ x), j), fun i a => ?_⟩
  have products (c : Fin ν → K) : affinePoint c (ω.1.1 ⬝ᵥ x, fun l => (ω.2 l).1 ⬝ᵥ x) = (affinePoint c ω).1 ⬝ᵥ x := by
    simp only [affinePoint, Prod.fst_add, Prod.fst_sum, Prod.smul_fst, add_dotProduct, sum_dotProduct, smul_dotProduct]
  have near : |(#{c : Fin ν → K | accepts (i, a) (affinePoint c ω)} : ℝ) / Fintype.card (Fin ν → K) -
      (unif _).pr (accepts (i, a))| < 1 / (4 * M) := by
    rw [div_sub' m0.ne', abs_div, abs_of_pos m0, div_lt_iff₀' m0]
    exact not_le.1 fun h => near ⟨(i, a), h⟩
  simp only [GuessPasses, products]
  change |(#{c : Fin ν → K | accepts (i, a) (affinePoint c ω)} : ℝ) / _ - _| < _ ↔ _
  rw [show (1 / M : ℝ) = 4 * (1 / (4 * M)) by ring] at gap
  rw [abs_lt] at near ⊢
  rw [abs_le] at hj
  by_cases h : a = x i
  · rw [show (unif _).pr (accepts (i, a)) = p from h ▸ congrArg (·.pr (D · = 1)) (law_guessTest_right x i)] at near
    exact iff_of_true ⟨by linarith [near.1, hj.1], by linarith [near.2, hj.2]⟩ h
  · rw [show (unif _).pr (accepts (i, a)) = (unif _).pr (D · = 1) from congrArg (·.pr (D · = 1)) (law_guessTest_wrong h)] at near
    exact iff_of_false (fun h => by rcases le_abs.1 gap with g | g <;> linarith [near.1, near.2, hj.1, hj.2, h.1, h.2]) h

/-- **Goldreich–Levin over a finite field,** where `N` is at least the number of sample points. -/
theorem Unpredictable.innerProduct_field [Bits K] {Y : Type} [Bits Y] {μ : Law (Y × (ι → K))} {s N : ℕ} {ε : ℝ}
    (hard : Unpredictable μ (Fintype.card ι * (Fintype.card K * (N * s + (N + 2) ^ 3 + 3 * len K))) ε) (hM : 0 < M)
    (hN : glPoints (Fintype.card ι) (Fintype.card K) M ≤ N) :
    PseudorandomGiven (μ.bind fun p => law fun r : ι → K => ((p.1, r), r ⬝ᵥ p.2)) s
      (1 / M + 2 * (Fintype.card K * N * (4 * M + 1)) * ε) := by
  intro D hD
  obtain ⟨ν, enough, few⟩ : ∃ ν, 8 * Fintype.card ι * Fintype.card K * M ^ 2 ≤ Fintype.card (Fin ν → K) ∧
      Fintype.card (Fin ν → K) ≤ N := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact ⟨_, (Nat.lt_pow_succ_log_self Fintype.one_lt_card _).le,
      ((pow_succ' ..).trans_le (Nat.mul_le_mul_left _ (Nat.pow_log_le_add_one _ _))).trans hN⟩
  let Guess := (K × (Fin ν → K)) × Fin (4 * M + 1)
  let heavy (p : Y × (ι → K)) : Prop :=
    1 / M ≤ |((unif (ι → K)).pr fun r => D ((p.1, r), r ⬝ᵥ p.2) = 1) - (unif ((ι → K) × K)).pr fun v => D ((p.1, v.1), v.2) = 1|
  have decodes (ω) (g : Guess) :
      (μ.pr fun p => ∀ i a, GuessPasses (fun v => D ((p.1, v.1), v.2)) ω g i a ↔ a = p.2 i) ≤ ε := by
    choose A small passes using fun i : ι => exists_hasCirc_passing (fun a : K => hasCirc_count
      (fun c : Fin ν → K => hD.comp_proj (f := fun y => ((y, (guessTest i a (affinePoint c ω) (affinePoint c g.1)).1),
        (guessTest i a (affinePoint c ω) (affinePoint c g.1)).2)) (by fun_prop)) few
      fun k => if |(k : ℝ) / Fintype.card (Fin ν → K) - g.2.val * (1 / (4 * M))| < 2 * (1 / (4 * M)) then 1 else 0)
      fun a => (IsProj.const a).hasCirc (s := 0)
    refine (μ.pr_mono fun p h => funext fun i => ?_).trans (hard (fun y i => A i y) (HasCirc.pi_const small))
    obtain ⟨a, ha, e⟩ := passes i p.1 ⟨p.2 i, ite_eq_left ((h i _).2 rfl)⟩
    exact e.trans ((h i a).1 (by_contra fun no => zero_ne_one ((ite_eq_right no).symm.trans ha)))
  have rare : μ.pr heavy ≤ 2 * (Fintype.card Guess * ε) := by
    refine (μ.pr_le_ex (φ := fun p => 2 * (unif _).pr fun ω => ∃ g : Guess, ∀ i a,
      GuessPasses (fun v => D ((p.1, v.1), v.2)) ω g i a ↔ a = p.2 i) (fun _ => mul_nonneg zero_le_two (Law.pr_nonneg _ _))
      fun p h => (div_le_iff₀' two_pos).1 (le_pr_guessPasses hM h enough)).trans ?_
    rw [Law.ex_const_mul]
    exact mul_le_mul_of_nonneg_left ((Law.ex_comm _ _ _).trans_le
      (Law.ex_le_const (unif _) fun ω => μ.pr_exists_le_card_mul_const (decodes ω))) zero_le_two
  have nonneg : 0 ≤ ε := (Law.pr_nonneg _ _).trans (hard _ (IsProj.const 0).hasCirc)
  refine (μ.abs_ex_sub_le fun _ => le_rfl).trans ((μ.ex_le_add_pr (bad := heavy) (c := 1 / M) (by positivity)
    (fun p => close_one (law fun r : ι → K => ((p.1, r), r ⬝ᵥ p.2)) ((law fun r : ι → K => (p.1, r)).prod (unif K)) (D · = 1))
    fun p h => ?_).trans (add_le_add le_rfl (rare.trans ?_)))
  · have := (not_le.1 h).le
    rwa [pr_unif_prod] at this
  · rw [← mul_assoc]
    simp only [Guess, Fintype.card_prod, Fintype.card_fin]
    push_cast
    gcongr

end Cryptography
