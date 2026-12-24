import RefutingSat.Dense.Votes

/-!
# The votes with the constants of the paper (Lemma 10.11)

Here a share `O(1 / Λ)` of the variables is unreliable, and a share `O(1 / Λ ^ 14)` of the equations is wrong. A majority is wrong
only if two of its votes are, so the share of wrong ballots is squared in each round until it meets that of the equations.
From then on the undecided ballots die out fast enough for 80 rounds.
-/

noncomputable section
namespace RefutingSat.Dense
open Complexity Ballot

/-- A majority is wrong only if two of its votes are. -/
theorem Ballot.wrong_majority_sq {V L : Type} (reliable : V → Prop) (x : V → F2) (μ : Law (Ballot V L)) (b : F2) :
    wrong reliable x ((μ.prod (μ.prod μ)).map majority) b ≤ 3 * wrong reliable x μ b ^ 2 := by
  classical
  let w (β : Ballot V L) : ℝ := if ¬Forces reliable x β b then 1 else 0
  have nonneg (β) : 0 ≤ w β := ite_nonneg zero_le_one le_rfl
  have term (β γ) : 0 ≤ w β * w γ := mul_nonneg (nonneg β) (nonneg γ)
  rw [wrong, Law.pr_map]
  refine (Law.pr_le_ex _ (φ := fun p => w p.1 * w p.2.1 + w p.1 * w p.2.2 + w p.2.1 * w p.2.2)
    (fun _ => add_nonneg (add_nonneg (term ..) (term ..)) (term ..)) ?_).trans_eq ?_
  · rintro ⟨β, γ, δ⟩ none
    by_cases f : Forces reliable x β b <;> by_cases g : Forces reliable x γ b <;> by_cases h : Forces reliable x δ b <;>
    first
      | norm_num [w, f, g, h]; done
      | exact absurd (forces_majority_of_two (by simp only [*, and_self, true_or, or_true])) none
  · rw [show wrong reliable x μ b = μ.ex w from μ.pr_eq _]
    simp only [Law.ex_prod, Law.ex_add, Law.ex_const_mul, Law.ex_mul_const, Law.ex_const]
    ring

variable {V I L : Type} [Fintype V] [Nonempty V] {H : System V I}

/-- The mixing property in the proof of Lemma 10.11. For `f ≥ 0`, the sum of `f` at the other two variables of an equation
exceeds five times the mean of `f` only by a function whose norm is at most `ϑ` times that of `f`. -/
def System.Mixes (H : System V I) (ϑ : ℝ) : Prop :=
  ∀ f : V → ℝ, (∀ a, 0 ≤ f a) →
    ((unif V).ex fun a => max (H.around f a - 5 * (unif V).ex f) 0 ^ 2) ≤ ϑ ^ 2 * (unif V).ex fun a => f a ^ 2

/-- A quasirandom system mixes. -/
theorem System.Quasirandom.mixes [Fintype I] {Λ : ℕ} (tests : H.Quasirandom Λ) (pos : 0 < Λ) : H.Mixes (5 / Λ ^ 20) := by
  intro f nonneg
  have mean : 0 ≤ (unif V).ex f := Law.ex_nonneg _ _ nonneg
  have square : 0 ≤ (unif V).ex fun a => f a ^ 2 := Law.ex_nonneg _ _ fun _ => sq_nonneg _
  have one : (1 : ℝ) ≤ Λ := Nat.one_le_cast.2 pos
  have small : tolerance Λ ≤ 1 / Λ ^ 20 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one (by omega))
  have : 0 ≤ tolerance Λ := by unfold tolerance; positivity
  refine ((unif V).ex_mono fun a => ?_).trans ((tests.around_sq f).trans ?_)
  · rcases le_total (H.around f a - 5 * (unif V).ex f) 0 with h | h
    · rw [max_eq_right h, zero_pow two_ne_zero]
      exact sq_nonneg _
    · rw [max_eq_left h]
      exact pow_le_pow_left₀ h (by linarith) 2
  · rw [← mul_assoc, div_eq_mul_one_div 5]
    exact mul_le_mul_of_nonneg_right (by nlinarith) square

/-- **One round.** Here `θ` bounds the share of wrong equations, and `ω` that of wrong ballots. -/
theorem System.Mixes.round {ϑ θ ω : ℝ} (mixes : H.Mixes ϑ) (μ : V → Law (Ballot V L)) (reliable : V → Prop) (x : V → F2)
    (tolerant : ϑ ^ 2 ≤ θ) (solves : H.error x ≤ θ) (right : ((unif V).ex fun a => wrong reliable x (μ a) (x a)) ≤ ω) :
    ((unif V).ex fun a => wrong reliable x (H.round μ a) (x a)) ≤ 18 * θ + 225 * ω ^ 2 ∧
      ((unif V).ex fun a => undecided reliable x (H.round μ a) ^ 2) ≤
        (10872 * θ + 135000 * ω ^ 2) * (unif V).ex fun a => undecided reliable x (μ a) ^ 2 := by
  let w (a : V) := wrong reliable x (μ a) (x a)
  let u (a : V) := undecided reliable x (μ a)
  let w' (a : V) := wrong reliable x (H.vote μ a) (x a)
  let e (a : V) := (H.equation a).pr fun e => x a + x e.1 + x e.2.1 ≠ e.2.2
  have excess (f : V → ℝ) (a) : H.around f a ≤ 5 * (unif V).ex f + max (H.around f a - 5 * (unif V).ex f) 0 := by
    linarith [le_max_left (H.around f a - 5 * (unif V).ex f) 0]
  have vote (a) : w' a ≤ e a + H.around w a := by
    simp only [w', e]
    rw [Law.pr_eq, System.around, ← Law.ex_add]
    refine (H.equation a).ex_mono fun e => ?_
    split_ifs with h
    · exact (Law.pr_le_one ..).trans (le_add_of_nonneg_right (add_nonneg (Law.pr_nonneg ..) (Law.pr_nonneg ..)))
    · have solve : ∀ a b c y : F2, ¬a + b + c ≠ y → y + b + c = a := by decide
      have := wrong_vote reliable x (μ e.1) (μ e.2.1) e.2.2 (x e.1) (x e.2.1)
      rw [solve _ _ _ _ h] at this
      exact this.trans (zero_add _).ge
  have w_mean : 0 ≤ (unif V).ex w := Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..
  have votes : ((unif V).ex fun a => w' a ^ 2) ≤ 6 * θ + 75 * ω ^ 2 := by
    have each (a) : w' a ^ 2 ≤ 3 * e a + 75 * (unif V).ex w ^ 2 + 3 * max (H.around w a - 5 * (unif V).ex w) 0 ^ 2 := by
      have e₀ : 0 ≤ e a := Law.pr_nonneg ..
      have e₁ : e a ≤ 1 := Law.pr_le_one ..
      refine (pow_le_pow_left₀ (Law.pr_nonneg ..) ((vote a).trans (add_le_add le_rfl (excess w a))) 2).trans ?_
      generalize max (H.around w a - 5 * (unif V).ex w) 0 = r
      nlinarith [sq_nonneg (e a - r), sq_nonneg (e a - 5 * (unif V).ex w), sq_nonneg (r - 5 * (unif V).ex w),
        mul_nonneg e₀ (sub_nonneg.2 e₁)]
    have bounded : ((unif V).ex fun a => w a ^ 2) ≤ 1 :=
      Law.ex_le_const _ fun a => pow_le_one₀ (Law.pr_nonneg ..) (Law.pr_le_one ..)
    have spread := (mixes w fun _ => Law.pr_nonneg ..).trans (mul_le_of_le_one_right (sq_nonneg ϑ) bounded)
    have total := (unif V).ex_mono each
    rw [Law.ex_add, Law.ex_add, Law.ex_const_mul, Law.ex_const_mul, Law.ex_const_mul, Law.ex_const] at total
    have : (unif V).ex e ≤ θ := solves
    linarith [pow_le_pow_left₀ w_mean right 2]
  constructor
  · refine ((unif V).ex_mono fun a => wrong_majority_sq reliable x (H.vote μ a) (x a)).trans ?_
    rw [Law.ex_const_mul]
    linarith
  have u_mean : 0 ≤ (unif V).ex u := Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..
  have each (a) : undecided reliable x (H.round μ a) ^ 2 ≤
      1800 * (unif V).ex u ^ 2 * w' a ^ 2 + 72 * max (H.around u a - 5 * (unif V).ex u) 0 ^ 2 := by
    have spread : undecided reliable x (H.vote μ a) ≤ H.around u a :=
      (H.equation a).ex_mono fun e => undecided_vote reliable x _ _ _
    have w₀ : 0 ≤ w' a := Law.pr_nonneg ..
    have w₁ : w' a ≤ 1 := Law.pr_le_one ..
    have r₀ := le_max_right (H.around u a - 5 * (unif V).ex u) 0
    replace spread := spread.trans (excess u a)
    generalize max (H.around u a - 5 * (unif V).ex u) 0 = r at r₀ spread ⊢
    have meet : undecided reliable x (H.round μ a) ≤ 6 * (5 * (unif V).ex u * w' a + r) :=
      (undecided_majority reliable x (H.vote μ a) (x a)).trans (by
        have := mul_le_mul_of_nonneg_right spread w₀
        nlinarith [mul_le_of_le_one_right r₀ w₁])
    refine (pow_le_pow_left₀ (Law.pr_nonneg ..) meet 2).trans ?_
    nlinarith [sq_nonneg (5 * (unif V).ex u * w' a - r)]
  refine ((unif V).ex_mono each).trans ?_
  have square : 0 ≤ (unif V).ex fun a => u a ^ 2 := Law.ex_nonneg _ _ fun _ => sq_nonneg _
  rw [Law.ex_add, Law.ex_const_mul, Law.ex_const_mul]
  change _ ≤ _ * (unif V).ex fun a => u a ^ 2
  linarith [mixes u fun _ => Law.pr_nonneg .., mul_le_mul_of_nonneg_right tolerant square,
    mul_le_mul ((unif V).ex_sq_le u) votes (Law.ex_nonneg _ _ fun _ => sq_nonneg _) square]

/-- What the paper knows before the votes, with the constant `K` for `O(·)`. -/
structure System.ReadyToVote (H : System V I) (K Λ : ℕ) (reliable : V → Prop) (x : V → F2) : Prop where
  pos : 0 < Λ
  mixes : H.Mixes (5 / Λ ^ 20)
  equations : H.error x ≤ K / Λ ^ 14
  unreliable : (unif V).pr (¬reliable ·) ≤ K / Λ

/-- The share of wrong ballots is of the order of `1 / Λ` to the powers 1, 2, 4, 8, 14, 14, … From the fourth round on,
the mean square of the probability of being undecided falls by the order of `1 / Λ ^ 14` in each round. -/
theorem wrong_ballots_fall (K s : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {V I : Type} [Fintype V] [Nonempty V] {H : System V I} {Λ reliable x}, H.ReadyToVote K Λ reliable x →
      ((unif V).ex fun a => wrong reliable x (H.ballot s a) (x a)) ≤ C * (1 / Λ) ^ min (2 ^ s) 14 ∧
        ((unif V).ex fun a => undecided reliable x (H.ballot s a) ^ 2) ≤ C * (1 / Λ) ^ (14 * (s - 3)) := by
  classical
  have K₀ : (0 : ℝ) ≤ K := K.cast_nonneg
  induction s with
  | zero =>
    refine ⟨K + 1, by linarith, fun {V I _ _ H Λ reliable x} ready => ⟨?_, Law.ex_le_const _ fun a => ?_⟩⟩
    · refine le_trans ?_ (ready.unreliable.trans ?_)
      · exact Law.pr_mono (unif V) (E := fun a => ¬Forces reliable x (Ballot.read a) (x a))
          fun a h good => h fun w hw => hw () good
      · rw [show min (2 ^ 0) 14 = 1 from rfl, pow_one, mul_one_div]
        gcongr
        linarith
    · rw [show 14 * (0 - 3) = 0 from rfl, pow_zero, mul_one]
      exact (pow_le_one₀ (Law.pr_nonneg ..) (Law.pr_le_one ..)).trans (by linarith)
  | succ s ih =>
    obtain ⟨C, large, ih⟩ := ih
    obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 10872 * (K + 25) + 135000 * C ^ 2 := ⟨_, rfl⟩
    have D₁ : 1 ≤ D := by nlinarith [sq_nonneg C]
    refine ⟨D * C, by nlinarith, fun {V I _ _ H Λ reliable x} ready => ?_⟩
    have one : (1 : ℝ) ≤ Λ := Nat.one_le_cast.2 ready.pos
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 1 / Λ := ⟨_, rfl⟩
    have y₀ : 0 ≤ y := by rw [hy]; positivity
    have y₁ : y ≤ 1 := by rw [hy]; exact (div_le_one (by linarith)).2 one
    have fall {a b : ℕ} (h : a ≤ b) : y ^ b ≤ y ^ a := pow_le_pow_of_le_one y₀ y₁ h
    have inverse (c : ℝ) (a : ℕ) : c / Λ ^ a = c * y ^ a := by rw [hy, one_div_pow, mul_one_div]
    have y₁₄ : 0 ≤ y ^ 14 := by positivity
    obtain ⟨before, decided⟩ := ih ready
    obtain ⟨right, decided'⟩ := ready.mixes.round (θ := (K + 25) * y ^ 14) (H.ballot s) reliable x
      (by rw [inverse, mul_pow, ← pow_mul]; nlinarith [fall (show 14 ≤ 20 * 2 by omega)])
      (ready.equations.trans (by rw [inverse]; nlinarith)) before
    rw [← hy] at *
    -- Both bounds of the round are at most `D y ^ a`.
    have factor {a : ℕ} (h₁ : a ≤ 14) (h₂ : a ≤ min (2 ^ s) 14 * 2) :
        10872 * ((K + 25) * y ^ 14) + 135000 * (C * y ^ min (2 ^ s) 14) ^ 2 ≤ D * y ^ a := by
      rw [mul_pow, ← pow_mul, hD]
      nlinarith [mul_le_mul_of_nonneg_left (fall h₁) (by linarith : (0 : ℝ) ≤ K + 25),
        mul_le_mul_of_nonneg_left (fall h₂) (sq_nonneg C)]
    constructor
    · have := factor (a := min (2 ^ (s + 1)) 14) (min_le_right ..) (by rw [pow_succ]; omega)
      have pos : 0 ≤ D * y ^ min (2 ^ (s + 1)) 14 := by positivity
      refine right.trans ?_
      nlinarith [sq_nonneg (C * y ^ min (2 ^ s) 14), mul_nonneg K₀ y₁₄]
    · have eight (h : 3 ≤ s) : 8 ≤ 2 ^ s := Nat.pow_le_pow_right two_pos h
      have := factor (a := 14 * (s + 1 - 3) - 14 * (s - 3)) (by omega) (by omega)
      refine decided'.trans ((mul_le_mul this decided (Law.ex_nonneg _ _ fun _ => sq_nonneg _)
        (by positivity)).trans_eq ?_)
      rw [mul_mul_mul_comm, ← pow_add]
      congr 2
      omega

/-- **Lemma 10.11.** With at most `Λ ^ 500` variables, ballots of depth 80 force an assignment within `1 / Λ ^ 13` of `x`,
except with probability `O(1 / Λ)`. -/
theorem ballots_force_in_eighty_rounds (K : ℕ) : ∃ K' : ℝ,
    ∀ {V I : Type} [Fintype V] [Nonempty V] {H : System V I} {Λ reliable x}, H.ReadyToVote K Λ reliable x →
      Fintype.card V ≤ Λ ^ 500 →
      1 - K' / Λ ≤ (Law.pi (H.ballot 80)).pr fun β =>
        ∃ z : V → F2, (∀ a, Forces reliable x (β a) (z a)) ∧ ((unif V).pr fun a => z a ≠ x a) ≤ 1 / Λ ^ 13 := by
  obtain ⟨C, large, fall⟩ := wrong_ballots_fall K 80
  refine ⟨2 * C, fun {V I _ _ H Λ reliable x} ready few => ?_⟩
  obtain ⟨right, decided⟩ := fall ready
  rw [show min (2 ^ 80) 14 = 14 by norm_num] at right
  rw [show 14 * (80 - 3) = 1078 from rfl] at decided
  generalize H.ballot 80 = ballot at *
  have one : (1 : ℝ) ≤ Λ := Nat.one_le_cast.2 ready.pos
  have some_undecided : ((Law.pi ballot).pr fun β => ∃ a, ¬∃ b, Forces reliable x (β a) b) ≤ C / Λ := by
    refine (Law.pr_exists_le _ _).trans ((Finset.sum_congr rfl fun a _ =>
      Law.pr_pi_apply ballot a fun β => ¬∃ b, Forces reliable x β b).trans_le ?_)
    change ∑ a, undecided reliable x (ballot a) ≤ _
    rw [sum_eq_card_mul_ex_unif]
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc _ = (Fintype.card V : ℝ) ^ 2 * ((unif V).ex fun a => undecided reliable x (ballot a)) ^ 2 := mul_pow ..
      _ ≤ ((Λ : ℝ) ^ 500) ^ 2 * (C * (1 / Λ) ^ 1078) :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast few) 2)
            (((unif V).ex_sq_le _).trans decided) (sq_nonneg _) (by positivity)
      _ = C / Λ ^ 78 := by rw [one_div_pow]; field_simp
      _ ≤ C ^ 2 / Λ ^ 2 := div_le_div₀ (sq_nonneg C) (by nlinarith) (by positivity) (pow_le_pow_right₀ one (by omega))
      _ = _ := (div_pow ..).symm
  have many_wrong : ((Law.pi ballot).pr fun β =>
      1 / Λ ^ 13 < (unif V).pr fun a => ¬Forces reliable x (β a) (x a)) ≤ C / Λ := by
    refine (Law.pr_gt_le _ (fun _ => Law.pr_nonneg ..) (by positivity)).trans ((div_le_iff₀ (by positivity)).2 ?_)
    refine le_trans (((Law.pi ballot).ex_comm _ _).trans_le (Law.ex_mono _ fun a => ?_)) (right.trans_eq ?_)
    · exact (Law.pr_pi_apply ballot a fun β => ¬Forces reliable x β (x a)).le
    · field_simp
  have := (Law.pi ballot).pr_le_add
    (E := fun β => ¬∃ z : V → F2, (∀ a, Forces reliable x (β a) (z a)) ∧ ((unif V).pr fun a => z a ≠ x a) ≤ 1 / Λ ^ 13)
    (F := fun β => ∃ a, ¬∃ b, Forces reliable x (β a) b)
    (G := fun β => 1 / Λ ^ 13 < (unif V).pr fun a => ¬Forces reliable x (β a) (x a)) fun β none => by
      refine or_iff_not_imp_left.2 fun all => not_le.1 fun rare => none ?_
      choose z forces using not_exists_not.1 all
      exact ⟨z, forces, (Law.pr_mono _ fun a ne f =>
        ne ((forces a _ fun _ _ => rfl).symm.trans (f _ fun _ _ => rfl))).trans rare⟩
  rw [Law.pr_not] at this
  rw [mul_div_assoc]
  linarith

end RefutingSat.Dense
