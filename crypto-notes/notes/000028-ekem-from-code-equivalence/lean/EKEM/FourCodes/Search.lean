import EKEM.FourCodes.Search.Rounds
import EKEM.FourCodes.Search.Cases
import EKEM.Background.Parameters

/-! # The images of `r` positions (Section 12.3, Step 3) -/

noncomputable section
namespace EKEM
open Real

theorem RatioTest.Expects.combine {T : RatioTest} {ν : Law Bool} {p length fail : ℝ} (hp : 0 ≤ p)
    (short : p * T.M ≤ 0.01)
    (h : T.Lasts ν length) (h' : T.Gives ν false fail) {bound : ℝ} (le : p * length + fail ≤ bound) :
    T.Expects ν p (if · = false then 1 else 0) 1.01 bound := by
  obtain ⟨φ, start, spec⟩ := h
  obtain ⟨φ', start', spec'⟩ := h'
  refine ⟨fun s => p * φ s + φ' s, le_trans (by dsimp only; gcongr) le, fun s => ?_⟩
  obtain ⟨low, high, drift⟩ := spec s
  obtain ⟨low', high', drift'⟩ := spec' s
  have sum (x : T.State ⊕ Bool) : x.elim (fun s => p * φ s + φ' s) (if · = false then 1 else 0) =
      p * x.elim φ (fun _ => 0) + x.elim φ' (if · = false then 1 else 0) := by cases x <;> simp
  simp only [sum, Law.ex_add, Law.ex_const_mul]
  exact ⟨by positivity, by linarith [mul_le_mul_of_nonneg_left high hp],
    by linarith [mul_le_mul_of_nonneg_left drift hp]⟩

namespace Search

/-- The number of positions whose images are found by tests. -/
irreducible_def r : ℕ := 3076

/-- A guess for the image of a position, with its sign. -/
abbrev Image : Type := Fin (n + 1) × Bool

/-- The number of rounds, which is `1024 N₀`. -/
irreducible_def rounds : ℕ := 1024 * (68 * 3076 * 12629)

/-- The guesses that the search holds at the end. -/
def search (T : RatioTest) (ν : Fin (r + 1) → Image → Law Bool) : Law (Fin (r + 1) → Image) :=
  (Law.steps (.pure (0, default, T.start)) (round T ν) rounds).map (·.2.1)

/-- If the test tells the wrong guesses from one guess with the right image, then the search usually finds all the
images. -/
theorem succeeds {T : RatioTest} {Wrong Target : ℝ → Prop} (hT : T.Separates Wrong Target)
    {ν : Fin (r + 1) → Image → Law Bool} (image : Fin (r + 1) → Fin (n + 1)) (sign : Fin (r + 1) → Bool)
    (wrong : ∀ i g, g.1 ≠ image i → Wrong ((ν i g).mass true))
    (target : ∀ i, Target ((ν i (image i, sign i)).mass true)) :
    0.57 ≤ (search T ν).pr fun found => ∀ i < .last r, (found i).1 = image i := by
  obtain ⟨short, M', pass, nonneg, cost, atWrong, atTarget⟩ := hT
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 1 / (2 * 12629 * 32.7 * 1024) := ⟨_, rfl⟩
  have pos : 0 ≤ p := by norm_num [hp]
  have short : p * T.M ≤ 0.01 := by
    have : (T.M : ℝ) ≤ 2 ^ 22 := by exact_mod_cast short
    rw [hp]; linarith
  have late := finishes (T := T) (ν := ν) pos
    (bound := fun i g => p * (M' + if g.1 = image i then (T.M : ℝ) else 0) +
      (1 - if g = (image i, sign i) then pass else 0))
    (fun i g => by
      by_cases right : g.1 = image i
      · split_ifs with eq
        · exact (T.lasts_M _).combine pos short (atTarget _ (eq ▸ target i)) (by gcongr; linarith)
        · exact (T.lasts_M _).combine pos short (T.gives_one _ _) (by gcongr <;> linarith)
      · exact (atWrong _ (wrong i g right)).1.combine pos short (T.gives_one _ _) (by simp [right, Prod.ext_iff]))
    (fun i => by
      have positions : ((unif Image).ex fun g => if g.1 = image i then (T.M : ℝ) else 0) = T.M / (n + 1) := by
        simp [ex_unif, Fintype.sum_prod_type_right]
        field_simp
      have one : ((unif Image).ex fun g => if g = (image i, sign i) then pass else 0) = pass / ((n + 1) * 2) := by
        simp [ex_unif]
      simp only [Law.ex_add, Law.ex_sub, Law.ex_const_mul, Law.ex_const, positions, one]
      rw [show (n : ℝ) = 12628 by exact_mod_cast n_eq, hp]
      linarith) (0, default, T.start) rounds
  have mistaken := errs (T := T) (ν := ν) (Right := fun i g => g.1 = image i) (exp_pos _).le
    (fun i g h => (atWrong _ (wrong i g h)).2) default rounds
  have small : exp ((r + 2) / 50 - rounds * p / 51.01) ≤ 0.325 :=
    calc _ ≤ exp (-1.13) := exp_le_exp.2 (by norm_num [r_def, rounds_def, hp])
      _ ≤ ((1 + 1.13 / 256) ^ 256)⁻¹ := (exp_neg _).trans_le (inv_anti₀ (by positivity) (pow_le_exp (by norm_num)))
      _ ≤ _ := by norm_num
  have small' : (rounds + 1) * exp (-31) ≤ 0.105 := by
    have : 2.71 ≤ exp 1 := le_trans (by norm_num) exp_one_gt_d9.le
    rw [exp_neg, show exp 31 = exp 1 ^ 31 by rw [← exp_nat_mul]; norm_num]
    calc _ ≤ (rounds + 1) * (2.71 ^ 31 : ℝ)⁻¹ := by gcongr
      _ ≤ _ := by norm_num [rounds_def]
  have either := (Law.steps (.pure (0, default, T.start)) (round T ν) rounds).pr_le_add
    (E := fun s => ¬ ∀ i < .last r, (s.2.1 i).1 = image i) (F := (·.1 ≠ .last r))
    (G := fun s => ∃ i < s.1, ¬ (s.2.1 i).1 = image i) fun s h => by grind
  rw [Law.pr_not] at either
  rw [search, Law.pr_map]
  linarith

end Search

end EKEM
