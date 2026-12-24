import MerklePuzzles.Merkle

/-!
# Eve can try every point (Section 5)

She evaluates the function everywhere, which gives her a point behind each of Alice's values, and then she does what
Alice does. The point that matters is Bob's unless it takes part in a collision, so she is right almost as often as
Alice.
-/

noncomputable section
namespace MerklePuzzles
open Filter Finset

namespace Merkle

/-! ## Taking Alice's place -/

section
variable {A B Q R K ι : Type} (E : Exchange A B Q R K) (explain : Q → A)

/-- The exchange in which Alice forgets her coins, and uses others that explain her question. -/
def Exchange.forgetful : Exchange A B Q R K := { E with keep p := E.keep (explain (E.ask p.1), p.2) }

/-- Whatever this Alice can do, Eve can do too. -/
theorem Exchange.advantage_forgetful [Finite A] [Nonempty A] [Finite B] [Nonempty B] [Fintype ι]
    (code : K → ι → ZMod 2) (m : ℕ) :
    ((E.protocol code m).advantage fun view => .pure ((E.protocol code m).aliceBit (explain ∘ view.1, view.2))) =
      1 / 2 - ((E.forgetful explain).protocol code m).error := by
  have right {α : Type} (μ : Law α) (guess bit : α → Bool) :
      (μ.ex fun z => (Law.pure (guess z)).pr (· = bit z)) = 1 - μ.pr fun z => guess z ≠ bit z := by
    rw [Law.pr_not, sub_sub_cancel, Law.pr_eq]
    simp only [Law.pr_pure]
  simp only [Protocol.advantage, right, Law.ex_sub, Law.ex_const]
  rw [sub_right_comm, sub_half]
  rfl

end

/-! ## The attack -/

variable {S J V : Type} [Numbered J] [Nonempty J] (Φ : S → J → Option V)

/-- The first point with the value `y`. -/
def firstPreimage (s : S) (y : Option V) : J :=
  number.symm ((first fun k => Φ s (number.symm k) = y).getD ⟨0, (number (Classical.arbitrary J)).pos⟩)

theorem apply_firstPreimage (s : S) (x : J) : Φ s (firstPreimage Φ s (Φ s x)) = Φ s x := by
  unfold firstPreimage
  rcases found : first fun k => Φ s (number.symm k) = Φ s x with _ | k
  · exact absurd (by rw [Equiv.symm_apply_apply]) (first_eq_none.1 found (number x))
  · exact (first_eq_some.1 found).1

/-- Coins that explain Alice's question in a run. -/
def explainRun {T : ℕ} (question : S × (Fin T → Option V)) : S × (Fin T → J) :=
  (question.1, fun i => firstPreimage Φ question.1 (question.2 i))

variable [Finite S] [Nonempty S] [Fintype J] (T : ℕ) {β : ℝ}

/-- **Eve's guess.** -/
def bruteForce (m : ℕ) (view : AliceMessage S V T m × BobMessage J T m) : Bool :=
  (merkle Φ T m).aliceBit (fun t u => explainRun Φ (view.1 t u), view.2)

/-- Two points match, and Eve misses the second. Either they are different and collide with each other, or they are the
same and collide with a third. -/
theorem pr_missed [DecidableEq J] (h : AlmostInjective Φ β) (hβ : 0 ≤ β) (x x' : J) :
    ((unif S).pr fun s => Φ s x ≠ none ∧ Φ s x = Φ s x' ∧ firstPreimage Φ s (Φ s x) ≠ x') ≤
      β / Fintype.card J + β * if x = x' then 1 else 0 := by
  have points : (0 : ℝ) < Fintype.card J := Nat.cast_pos.2 Fintype.card_pos
  have nonneg := div_nonneg hβ points.le
  have collides (z : J) : ((unif S).pr fun s => x ≠ z ∧ Φ s x ≠ none ∧ Φ s x = Φ s z) ≤ β / Fintype.card J := by
    by_cases same : x = z
    · exact (Law.pr_eq_zero _ fun _ collision => collision.1 same).trans_le nonneg
    · rw [← Nat.card_eq_fintype_card]
      exact le_trans (Law.pr_mono _ fun _ => And.right) (h.collisions _ _ same)
  split_ifs with same
  · refine le_trans (Law.pr_mono _ fun s missed => ?_) ((Law.pr_exists_le_card_mul_const _ collides).trans ?_)
    · exact ⟨_, same.trans_ne missed.2.2.symm, missed.1, (apply_firstPreimage Φ s x).symm⟩
    · rw [mul_div_cancel₀ _ points.ne']
      linarith
  · rw [mul_zero, add_zero]
    exact le_trans (Law.pr_mono _ fun s missed => ⟨same, missed.1, missed.2.1⟩) (collides x')

/-- In one run, the bound on Eve's error is twice that on Alice's. -/
theorem error_forgetful_run (h : AlmostInjective Φ β) (hβ : 0 ≤ β) :
    ((run T Φ).forgetful (explainRun Φ)).error ≤ T * T * (2 * (β / Fintype.card J)) := by
  classical
  rw [Exchange.error, ← unif_prod_unif, Law.pr_prod']
  refine Law.ex_le_const _ fun x' => ?_
  rw [← unif_prod_unif, Law.pr_prod']
  calc _ ≤ (unif (Fin T → J)).ex fun x =>
          ∑ p : Fin T × Fin T, (β / Fintype.card J + β * if x p.1 = x' p.2 then 1 else 0) := by
        refine Law.ex_mono _ fun x => le_trans (le_trans (Law.pr_mono _ ?_) (Law.pr_exists_le _ _))
          (sum_le_sum fun p _ => pr_missed Φ h hβ (x p.1) (x' p.2))
        intro s (differ : ((matchOf T Φ s x x').map (·.1)).map (fun i => firstPreimage Φ s (Φ s (x i))) ≠
          (matchOf T Φ s x x').map (x' ·.2))
        rcases found : matchOf T Φ s x x' with _ | p
        · simp [found] at differ
        · obtain ⟨defined, same⟩ := of_findMatch_eq_some found
          exact ⟨p, defined, same, by simpa [found] using differ⟩
    _ = _ := by
        have common (p : Fin T × Fin T) :
            ((unif (Fin T → J)).ex fun x => if x p.1 = x' p.2 then 1 else 0) = 1 / Fintype.card J := by
          rw [← Law.pr_eq, unif_fun, Law.pr_pi_apply (fun _ => unif J) p.1 (· = x' p.2), pr_unif_eq]
        rw [Law.ex_sum]
        simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul, common, sum_const, card_univ, Fintype.card_prod,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
        ring

end Merkle

open Merkle

variable [Scale] {S J V : ℕ → Type} [∀ N, Finite (S N)] [∀ N, Nonempty (S N)] [∀ N, Fintype (J N)]
  [∀ N, Nonempty (J N)] [∀ N, Numbered (J N)] {Φ : ∀ N, S N → J N → Option (V N)} {T : ℕ → ℕ}

/-- **Eve almost always guesses Bob's bit.** -/
theorem Suitable.bruteForce_wins (suitable : Suitable Φ T) : Negligible fun N =>
    1 / 2 - (merkle (Φ N) (T N) (repetitions N)).advantage fun view => .pure (bruteForce (Φ N) (T N) _ view) := by
  have small := Negligible.pow_repetitions (Real.exp_pos (-(1 / 8))) (Real.exp_lt_one_iff.2 (by norm_num))
  refine small.of_eventually_le ?_
  filter_upwards [suitable.injective, suitable.pairs_le, eventually_le_repetitions 2400] with N injective pairs many
  replace many : (2400 : ℝ) ≤ repetitions N := by exact_mod_cast many
  have pos : (0 : ℝ) < repetitions N := by linarith
  have batch : (((run (T N) (Φ N)).forgetful (explainRun (Φ N))).batch (repetitions N)).error ≤ 1 / 4 :=
    calc _ ≤ repetitions N * ((run (T N) (Φ N)).forgetful (explainRun (Φ N))).error := Exchange.error_batch _
      _ ≤ repetitions N * (T N * T N * (2 * (1 / (repetitions N : ℝ) ^ 2 / Fintype.card (J N)))) :=
          mul_le_mul_of_nonneg_left (error_forgetful_run _ _ injective (by positivity)) pos.le
      _ = 2 * (T N * T N / Fintype.card (J N) : ℝ) / repetitions N := by field_simp
      _ ≤ 1 / 4 := (div_le_iff₀ pos).2 (by linarith)
  unfold bruteForce merkle
  refine sub_le_comm.1 (le_trans ?_ (Exchange.advantage_forgetful _ (explainRun (Φ N) ∘ ·) _ _).ge)
  exact sub_le_sub_left (Exchange.error_protocol _ _ batch) _

variable [Model] [∀ N, Stored (S N)] [∀ N, Stored (J N)] [∀ N, Stored (V N)] [Index J] [∀ N, Numbered (V N)] [Index V]
  {a j : ℝ} [index : Drawable S a] [point : Drawable J 0] [Sized V 0] [Param T] [Grows T a] [Count J j]

set_option synthInstance.maxSize 400 in
/-- **Her cost is the number of points.** She looks up all of Alice's values at once. -/
theorem bruteForce_cost (hΦ : Local fun N (p : S N × J N) => Φ N p.1 p.2) (le : a ≤ j) :
    Fast j fun N => bruteForce (Φ N) (T N) (repetitions N) := by
  have := index.samples.nonneg
  have : Sized S a := index.samples.output
  have : Sized J 0 := point.samples.output
  have found := Fast.first (a := j)
    (key := fun N (question : S N × (Fin (T N) → Option (V N))) k => Φ N question.1 (number.symm k))
    (query := fun _ question => question.2) Fast.of_local Fast.of_local
  have explain : Fast j fun N => explainRun (Φ N) (T := T N) := found.step fun N question found =>
    (question.1, fun i => (number.symm ((found i).getD ⟨0, (number (Classical.arbitrary (J N))).pos⟩) : J N))
  have coins := ((explain.times repetitions).times repetitions).call
    fun N (view : AliceMessage (S N) (V N) (T N) (repetitions N) × BobMessage (J N) (T N) (repetitions N)) => view.1
  exact ((merkle_cost hΦ).2.2.mono le).comp (coins.step fun _ view coins => (coins, view.2))

end MerklePuzzles
