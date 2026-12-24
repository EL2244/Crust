import Shared.Complexity.Definitions.Encoding
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Uniform

/-!
# Yao's amplification

An algorithm that now and then inverts many functions at once gives one that almost always inverts any function that
occurs often among them. It plants its challenge in each of the places of that function, many times over.
-/

noncomputable section
namespace OneWayHelp.Yao
open Complexity

variable {ι X : Type} [Finite ι] [DecidableEq ι] [Finite X] [Nonempty X] (f : ι → X → X) (A : (ι → X) → Law (ι → X))
  {k : ℕ} (place : Fin k → ι)

/-- The probability that `A` inverts all the functions `f i`, on independent inputs. -/
def invertsAll : ℝ := (unif (ι → X)).ex fun x => (A fun j => f j (x j)).pr fun x' => ∀ j, f j (x' j) = f j (x j)

/-- Plant `y` in the place `i`, among images of fresh inputs, and take the answer for that place. -/
def attempt (i : ι) (y : X) : Law X :=
  (law fun (x : ι → X) j => f j (x j)).bind fun images => (A fun j => if j = i then y else images j).map fun x' => x' i

/-- An input whose image is inverted with probability less than `θ` in every one of the places. -/
def Hard (g : X → X) (θ : ℝ) (x : X) : Prop := ∀ j, (attempt f A (place j) (g x)).pr (g · = g x) < θ

variable {f place} {g : X → X} {θ : ℝ}

/-- Either none of the places holds a hard input, or `A` is unlikely to succeed. -/
theorem invertsAll_le (distinct : Function.Injective place) (same : ∀ j, f (place j) = g) (nonneg : 0 ≤ θ) :
    invertsAll f A ≤ (1 - (unif X).pr (Hard f A place g θ)) ^ k + k * θ := by
  classical
  set hard := Hard f A place g θ
  let success (x : ι → X) : ℝ := (A fun j => f j (x j)).pr fun x' => ∀ j, f j (x' j) = f j (x j)
  have split (x : ι → X) : success x ≤
      (if ∀ j, ¬hard (x (place j)) then 1 else 0) + ∑ j, if hard (x (place j)) then success x else 0 := by
    have terms (j : Fin k) (_ : j ∈ Finset.univ) : 0 ≤ if hard (x (place j)) then success x else 0 := by
      split_ifs
      exacts [Law.pr_nonneg _ _, le_rfl]
    by_cases none : ∀ j, ¬hard (x (place j))
    · rw [ite_eq_left none]
      exact le_add_of_le_of_nonneg (Law.pr_le_one _ _) (Finset.sum_nonneg terms)
    · obtain ⟨j, hj⟩ := not_forall_not.1 none
      rw [ite_eq_right none, zero_add]
      exact (ite_eq_left hj).ge.trans (Finset.single_le_sum terms (Finset.mem_univ j))
  have none : ((unif (ι → X)).pr fun x => ∀ j, ¬hard (x (place j))) = (1 - (unif X).pr hard) ^ k := by
    have := congrArg (·.pr fun x => ∀ j, ¬hard (x j)) (Law.pi_map_comp (fun _ : ι => unif X) distinct)
    rw [unif_fun, ← Law.pr_not]
    exact this.trans (((unif X).pr_iid_forall (¬hard ·)).trans (by rw [Fintype.card_fin]))
  have one (j : Fin k) : ((unif (ι → X)).ex fun x => if hard (x (place j)) then success x else 0) ≤ θ := by
    rw [unif_fun, Law.ex_pi_update _ (place j), Law.ex_comm]
    refine Law.ex_le_const _ fun a => ?_
    by_cases h : hard a
    · refine le_trans ?_ (h j).le
      rw [attempt, law_bind, Law.pr_bind, unif_fun]
      refine Law.ex_mono _ fun x => ?_
      have planted :
          (fun i => f i (Function.update x (place j) a i)) = fun i => if i = place j then g a else f i (x i) :=
        funext fun i => by by_cases here : i = place j <;> simp [here, same]
      simp only [Function.update_self, ite_eq_left h, success, planted, Law.pr_map]
      exact Law.pr_mono _ fun x' all => by simpa [same] using all (place j)
    · simpa [h] using nonneg
  refine (Law.ex_mono _ split).trans ?_
  rw [Law.ex_add, ← Law.pr_eq, none, Law.ex_sum]
  exact add_le_add le_rfl ((Finset.sum_le_sum fun j _ => one j).trans_eq (by simp))

variable [DecidableEq X]

/-- The first of the candidates whose image is `y`. -/
def pick {M : ℕ} (y : X) (candidates images : Fin k × Fin M → X) : X :=
  ((allOf (Fin k × Fin M)).find? fun p => decide (images p = y)).elim y candidates

variable (f place) in
/-- Make `M` attempts in each place. -/
def retry (M : ℕ) (y : X) : Law X :=
  (Law.pi fun p : Fin k × Fin M => attempt f A (place p.1) y).map fun c => pick y c fun p => f (place p.1) (c p)

theorem pr_retry_fails (same : ∀ j, f (place j) = g) (M : ℕ) {x : X} (easy : ¬Hard f A place g θ x) :
    (retry f A place M (g x)).pr (g · ≠ g x) ≤ (1 - θ) ^ M := by
  obtain ⟨j, good⟩ := not_forall.1 easy
  have column := congrArg (·.pr fun c => ∀ r, g (c r) ≠ g x)
    (Law.pi_map_comp (fun p : Fin k × Fin M => attempt f A (place p.1) (g x)) (e := fun r : Fin M => (j, r))
      fun _ _ h => (Prod.mk.inj h).2)
  calc _ ≤ _ := Law.pr_mono (Law.pi fun p : Fin k × Fin M => attempt f A (place p.1) (g x))
          (E' := fun c => ∀ r, g (c (j, r)) ≠ g x) fun c fails r hit => fails <| by
        simp only [pick, same]
        rcases found : (allOf (Fin k × Fin M)).find? fun p => decide (g (c p) = g x) with _ | p
        · exact absurd (decide_eq_true hit) (List.find?_eq_none.1 found (j, r) (mem_allOf _))
        · simpa using List.find?_some found
    _ = _ := column.trans ((attempt f A (place j) (g x)).pr_iid_forall (g · ≠ g x))
    _ ≤ _ := by
      rw [Fintype.card_fin]
      exact pow_le_pow_left₀ (Law.pr_nonneg _ _) ((Law.pr_not _ _).trans_le (by linarith [not_lt.1 good])) M

/-- **Yao's theorem.** -/
theorem retry_inverts (distinct : Function.Injective place) (same : ∀ j, f (place j) = g) {m q : ℕ} (hm : 0 < m)
    (hq : 0 < q) (sometimes : (1 - 1 / q : ℝ) ^ k + k * (1 / m) < invertsAll f A) :
    ((unif X).ex fun x => (retry f A place (m * q) (g x)).pr (g · ≠ g x)) ≤ 2 / q := by
  have hm' : (1 : ℝ) ≤ m := mod_cast hm
  have hq' : (0 : ℝ) < q := mod_cast hq
  have rare : (unif X).pr (Hard f A place g (1 / m)) ≤ 1 / q := not_lt.1 fun many =>
    sometimes.not_ge <| (invertsAll_le A distinct same (by positivity)).trans <|
      add_le_add (pow_le_pow_left₀ (sub_nonneg.2 (Law.pr_le_one _ _)) (by linarith) k) le_rfl
  have unlucky : (1 - 1 / m : ℝ) ^ (m * q) ≤ 1 / q :=
    calc _ ≤ _ := Real.one_sub_pow_le_inv (by positivity) (div_le_one_of_le₀ hm' (by positivity)) _
      _ = 1 / (1 + q : ℝ) := by push_cast; field_simp
      _ ≤ _ := one_div_le_one_div_of_le hq' (by linarith)
  refine (Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one _ _)
    fun x easy => (pr_retry_fails A same _ easy).trans unlucky).trans ((add_le_add le_rfl rare).trans_eq (by ring))

end OneWayHelp.Yao
