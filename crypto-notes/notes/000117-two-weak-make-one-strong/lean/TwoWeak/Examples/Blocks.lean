import TwoWeak.Examples.Decoherence
import Shared.Probability.Birthday
import Shared.Quantum.Switching

/-!
# A flaw that non-adaptive standard queries miss

This is the security half of Proposition 5.1. The points are divided into blocks, so that a point is a pair of a block in `B` and
a position in `Z`. The random permutation is `a w A`. The flaw `w` maps blocks to blocks, the random bijection `A` hides the
blocks at the input, and the fixed bijection `a` scrambles them at the output.
-/

noncomputable section
namespace TwoWeak.Examples
open Equiv Finset Function Matrix Shared.Quantum
variable {n Q : ℕ} {B Z K : Type} [Fintype B] [DecidableEq B] [Nonempty B] [Fintype Z] [Nonempty Z] [Finite K] [Nonempty K]
  {a : B × Z ≃ Block n} {A : K → Block n ≃ B × Z} {β γ : ℝ}

/-! ## The permutation -/

/-- The permutation `a w A`, where `w` permutes the blocks by `τ` and the positions in block `b` by `σ b`. -/
def flawed (a : B × Z ≃ Block n) (A : Block n ≃ B × Z) (τ : Perm B) (σ : B → Perm Z) : Perm (Block n) :=
  A.trans ((prodShear τ σ).trans a)

/-- Its distribution, when the key of `A` and the permutations `τ` and `σ b` are uniform. -/
def randomFlawed (a : B × Z ≃ Block n) (A : K → Block n ≃ B × Z) : Law (Perm (Block n)) :=
  (unif (K × Perm B)).bind fun ω => law (flawed a (A ω.1) ω.2)

/-- On the image of each block, every parity has a bias of at most `β`. -/
def Scrambles (β : ℝ) (a : B × Z ≃ Block n) : Prop := ∀ b c, |bias (law fun z => a (b, z)) c| ≤ β

/-- Two given points go to the same block with probability at most `γ`. -/
def Hides (γ : ℝ) (A : K → Block n ≃ B × Z) : Prop := ∀ x y, ((unif K).pr fun k => (A k x).1 = (A k y).1 ∧ x ≠ y) ≤ γ

/-- Most bijections scramble, by Hoeffding's inequality and a union bound. -/
theorem exists_scrambles {L : ℝ} (two : 2 ≤ L) (blocks : Fintype.card B = L) (positions : Fintype.card Z = L ^ 3)
    (e : B × Z ≃ Block n) : ∃ a : B × Z ≃ Block n, Scrambles (4 / L) a := by
  have pos : 0 < L := by linarith
  have rare (b c) : ((unif (Perm (Block n))).pr fun π => 4 / L < |bias (law fun z => π (e (b, z))) c|) ≤ 2 / L ^ 8 := by
    obtain rfl | nonzero := eq_or_ne c 0
    · exact (Law.pr_eq_zero _ fun _ => by simp only [bias, ite_true, abs_zero, not_lt]; positivity).trans_le (by positivity)
    let block := univ.map ⟨fun z => e (b, z), e.injective.comp (Prod.mk_right_injective b)⟩
    calc _ ≤ (unif (Perm (Block n))).pr fun π => 4 / L * L ^ 3 ≤ |∑ x ∈ block, χ c (π x)| := Law.pr_mono _ fun π large => by
          rw [bias, ite_eq_right nonzero, ex_law, ex_unif, positions, abs_div, abs_of_pos (pow_pos pos 3),
            lt_div_iff₀ (pow_pos pos 3)] at large
          exact large.le.trans_eq (congrArg _ (by rw [sum_map]; rfl))
      _ ≤ 2 * Real.exp (-((4 / L * L ^ 3) ^ 2 / (2 * L ^ 3))) :=
          pr_le_abs_sum_χ nonzero block (by simp [block, positions]) (by positivity)
      _ ≤ 2 / L ^ 8 := by
          rw [← mul_one_div 2]
          exact mul_le_mul_of_nonneg_left (exp_neg_le pos (le_of_eq (by field_simp; ring))) zero_le_two
  obtain ⟨π, good⟩ := Law.exists_forall_not _ <| (sum_le_sum (s := univ) fun (i : B × Block n) _ => rare i.1 i.2).trans_lt <|
    calc _ = 2 / L ^ 3 := by simp only [sum_const, card_univ, Fintype.card_prod, ← Fintype.card_congr e, nsmul_eq_mul,
          Nat.cast_mul, blocks, positions]; field_simp
      _ ≤ 2 / 2 ^ 3 := by gcongr
      _ < 1 := by norm_num
  exact ⟨e.trans π, fun b c => not_lt.1 (good (b, c))⟩

/-! ## Step 1: independent values -/

/-- The hybrid argument: replace independent components one at a time. -/
theorem abs_ex_pi_sub_le {α : Type} {μ ν : Law α} {f : (B → α) → ℝ} {ε : ℝ}
    (each : ∀ x b, |(μ.ex fun y => f (update x b y)) - ν.ex fun y => f (update x b y)| ≤ ε) :
    |(μ.iid B).ex f - (ν.iid B).ex f| ≤ Fintype.card B * ε := by
  suffices ∀ S : Finset B, |(Law.pi fun b => if b ∈ S then μ else ν).ex f - (ν.iid B).ex f| ≤ S.card * ε by simpa using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | insert b S new ih =>
    let hybrid (b : B) := if b ∈ S then μ else ν
    have step : |(Law.pi (update hybrid b μ)).ex f - (Law.pi (update hybrid b ν)).ex f| ≤ ε := by
      rw [Law.pi_update, Law.pi_update]
      exact Law.abs_ex_sub_le_const (Law.pi hybrid) (each · b)
    rw [show update hybrid b ν = hybrid from update_eq_self_iff.2 (ite_eq_right new).symm,
      show update hybrid b μ = fun i => if i ∈ insert b S then μ else ν by
        funext i; by_cases h : i = b <;> simp [hybrid, h]] at step
    rw [card_insert_of_notMem new, Nat.cast_succ, add_one_mul, add_comm]
    exact (abs_sub_le _ _ _).trans (add_le_add step ih)

/-- Zhandry's switching lemma, for any bounded polynomial of degree `2 Q`. -/
theorem switching {p : (Z → Z) → ℝ} (degree : DegreeIn (fun F : Z → Z => F) (2 * Q) p) (range : ∀ F, p F ∈ Set.Icc 0 1) :
    |((unif (Perm Z)).ex fun π => p π) - (unif (Z → Z)).ex p| ≤ 20 * Q ^ 3 / Fintype.card Z := by
  rw [abs_sub_comm, ← Nat.card_eq_fintype_card]
  refine (abs_ex_function_sub_injection_le injective_id degree (range · |>.1) (range · |>.2)).trans ?_
  have one : (Q : ℝ) ≤ Q ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero Q
  have two := mul_le_mul_of_nonneg_left one Q.cast_nonneg
  exact div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg _)

/-- Given `A` and `τ`, the value at `x` is a uniform point in the image of a known block. -/
def value (a : B × Z ≃ Block n) (A : Block n ≃ B × Z) (τ : Perm B) (x : Block n) : Law (Block n) := law fun z => a (τ (A x).1, z)

/-- The paper's `F`, whose values are independent given `A` and `τ`. -/
def independentValues (a : B × Z ≃ Block n) (A : K → Block n ≃ B × Z) : Law (Block n → Block n) :=
  (unif (K × Perm B)).bind fun ω => Law.pi (value a (A ω.1) ω.2)

/-- **Step 1.** In one block after another, replace the uniform bijection by a uniform function. -/
theorem abs_ex_flawed_sub_independent_le {p : (Block n → Block n) → ℝ} (range : ∀ F, p F ∈ Set.Icc 0 1)
    (degree : DegreeIn (fun F : Block n → Block n => F) (2 * Q) p) :
    |((randomFlawed a A).ex fun π => p π) - (independentValues a A).ex p| ≤ Fintype.card B * (20 * Q ^ 3 / Fintype.card Z) := by
  refine Law.abs_ex_sub_le_const (unif (K × Perm B)) (φ := fun ω => (law (flawed a (A ω.1) ω.2)).ex fun π => p π)
    (ψ := fun ω => (Law.pi (value a (A ω.1) ω.2)).ex p) fun (k, τ) => ?_
  let F (g : B → Z → Z) (x : Block n) := a (τ (A k x).1, g (A k x).1 (A k x).2)
  have bijections : ((law (flawed a (A k) τ)).ex fun π => p π) = ((law fun σ : Perm Z => ⇑σ).iid B).ex fun g => p (F g) := by
    rw [Law.iid, ← law_pi_eq_pi]
    rfl
  have functions : Law.pi (value a (A k) τ) = ((unif (Z → Z)).iid B).map F := by
    rw [← unif_fun]
    exact (law_pi_eq_pi _).symm.trans (law_equiv ((Equiv.curry B Z Z).symm.trans ((A k).symm.arrowCongr (.refl Z))) _).symm
  rw [bijections, functions, Law.ex_map]
  refine abs_ex_pi_sub_le fun g b => switching (p := fun y => p (F (update g b y))) ?_ fun _ => range _
  refine (degree.comp (m := 1) fun x => ⟨{(A k x).2}, le_rfl, fun y y' same => ?_⟩).mono (mul_one _).le
  by_cases inside : (A k x).1 = b <;> simp_all [F]

/-! ## Step 3: a classical bound -/

/-- **Step 3.** If the queried points lie in different blocks, then `τ` sends them to almost independent uniform blocks. -/
theorem independentValues_classicallySecure (hides : Hides γ A) :
    ClassicallySecure Q (Q ^ 2 * (1 / Fintype.card B + γ)) (independentValues a A) := fun S few => by
  let fill (b : S → B) : Law (S → Block n) := Law.pi fun x => law fun z => a (b x, z)
  have real : ((independentValues a A).map fun F (x : S) => F x) =
      ((unif K).bind fun k => law fun (τ : Perm B) (x : S) => τ (A k x).1).bind fill := by
    simp only [independentValues, Law.bind_map, Law.pi_map_comp _ Subtype.val_injective, unif_prod]
    rfl
  have ideal : unif (S → Block n) = ((unif K).bind fun _ => unif (S → B)).bind fill := by
    rw [Law.bind_const, unif_pi, unif_pi fun _ : S => B, ← law_bijective a.bijective, law_prod, Law.pi_bind]
  have collide : ((unif K).pr fun k => ¬Injective fun x : S => (A k x).1) ≤ S.card ^ 2 * γ :=
    calc _ ≤ (unif K).pr fun k => ∃ x : S × S, (A k x.1).1 = (A k x.2).1 ∧ x.1.1 ≠ x.2.1 := Law.pr_mono _ fun k h =>
          let ⟨x, y, same, ne⟩ := not_injective_iff.1 h; ⟨(x, y), same, Subtype.val_injective.ne ne⟩
      _ ≤ _ := (Law.pr_exists_le_card_mul_const _ fun x : S × S => hides x.1 x.2).trans_eq (by simp [sq])
  rw [real, ideal]
  refine ((Close.bind_of_bad (unif K) (bad := fun k => ¬Injective fun x : S => (A k x).1)
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) fun k apart => close_perm_comp (not_not.1 apart)).bind_left fill).mono ?_
  have pairs : ((Fintype.card S).choose 2 : ℝ) ≤ Q ^ 2 := by
    exact_mod_cast (Nat.choose_le_pow _ 2).trans (Nat.pow_le_pow_left (by simpa using few) 2)
  have nonneg : 0 ≤ γ := (Law.pr_nonneg _ _).trans (hides 0 0)
  rw [mul_add, mul_one_div]
  exact add_le_add (div_le_div_of_nonneg_right pairs (Nat.cast_nonneg _)) (collide.trans (by gcongr))

/-! ## Security -/

/-- The three steps lead from the flawed permutation to a uniform function, and the switching lemma leads on to a uniform
permutation. -/
theorem randomFlawed_secure (scrambles : Scrambles β a) (hides : Hides γ A) :
    SecureNonAdaptively forwardOracle Q (Fintype.card B * (20 * Q ^ 3 / Fintype.card Z) +
      (Q ^ 2 * (1 / Fintype.card B + γ) + 4 * √(Q * β ^ 2)) + 20 * Q ^ 3 / 2 ^ n) (randomFlawed a A) := fun D once => by
  let p (F : Block n → Block n) := D.acceptance (parallel Q (standardOracle F))
  have range (F) : p F ∈ Set.Icc 0 1 := ⟨D.prob_nonneg _ _, D.prob_le_one ((isUnitary_standardOracle F).parallel Q) _⟩
  have degree : DegreeIn (fun F : Block n → Block n => F) (2 * Q) p :=
    (((degreeIn_standardOracle _).parallel Q).prob D _).mono (by simpa using Nat.mul_le_mul_left Q once)
  have independent := abs_ex_flawed_sub_independent_le (a := a) (A := A) range degree
  have uniform := (independentValues_classicallySecure (a := a) hides).secureNonAdaptively (fun _ _ => scrambles _) D once
  have bijective := switching degree range
  rw [abs_sub_comm, card_block] at bijective
  exact (abs_sub_le _ _ _).trans (add_le_add ((abs_sub_le _ _ _).trans (add_le_add independent uniform)) bijective)

end TwoWeak.Examples
