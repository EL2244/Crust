import TweakableRounds.Model
import TweakableRounds.SecretKeys.Programs
import TweakableRounds.SecretKeys.OneUser

/-!
# A block cipher in place of the S-boxes

The `r` keyed copies of the block cipher are replaced by uniform permutations, one at a time. What remains is the game of
Definition 5.2 with one user and no queries to the S-boxes.
-/

noncomputable section
namespace TweakableRounds
open Cryptography QueryAlg Equiv Finset Function

variable {X Tw M K : Type} [Finite X] {r q c : ℕ} {keys : Law K} {C : K → (Fin r → Perm X) → Tweakable Tw M}
  {program : K → Program Tw M r X} {D : Law (QueryAlg (Tw × Bool × M) M Bool)}

/-- A reduction asks its oracle only for the entries of one S-box. -/
theorem reduction_atMost (computes : ∀ key, Computes (program key) (C key) c) (E : Law (Perm X))
    (hD : ∀ A ∈ D.support, A.AtMost q) (i : Fin r) : ∀ B ∈ (reduction keys program E D i).support, B.AtMost (c * q) := by
  simp only [reduction, Law.bind_eq, Law.pure_eq, Law.mem_support_bind, Law.support_pure, mem_singleton]
  rintro _ ⟨A, hA, key, -, S, -, rfl⟩
  have scale (A : QueryAlg (Tw × Bool × M) M Bool) (q) (h : A.AtMost q) : A.CostsAtMost (fun _ => c) (c * q) := by
    induction A generalizing q with
    | ret => simp
    | ask z k ih => cases q <;> simp_all [Nat.mul_succ]
  refine atMost_iff_costsAtMost.2 (((scale A q (hD A hA)).subst ((computes key).costs i)).subst fun lookup => ?_)
  split_ifs <;> simp

/-- **The hybrid argument.** -/
theorem hybrid (computes : ∀ key, Computes (program key) (C key) c) (E : Law (Perm X)) :
    randomizedAdvantage D (withBlockCipher keys C E) (withBlockCipher keys C (unif _)) ≤
      ∑ i, sprpAdvantage E (reduction keys program E D i) := by
  -- The probability that `D` accepts when S-box `k` is drawn from `μ k`, and the hybrid whose first `i` S-boxes are uniform.
  let accepts (μ : Fin r → Law (Perm X)) : ℝ :=
    D.ex fun A => keys.ex fun key => (Law.pi μ).pr fun S => A.run (access (C key S)) = true
  let mixed (i : ℕ) (k : Fin r) : Law (Perm X) := if k.val < i then unif _ else E
  have simulates (i : Fin r) (ν : Law (Perm X)) :
      ((reduction keys program E D i).ex fun B => (ν.map bothWays).pr (B.run · = true)) = accepts (update (mixed i) i ν) := by
    simp only [accepts, Law.pi_update]
    refine D.ex_congr fun A => keys.ex_congr fun key => (Law.pi (mixed i)).ex_congr fun S => ν.pr_congr fun π => ?_
    have oracle : (fun lookup => (if lookup.1 = i then query lookup.2 else ret (access S lookup)).run (bothWays π)) =
        access (update S i π) := funext fun lookup => by by_cases e : lookup.1 = i <;> simp [access, update_apply, e]
    simp only [run_subst, oracle, (computes key).run_eq]
  have step (i : Fin r) : sprpAdvantage E (reduction keys program E D i) = |accepts (mixed i) - accepts (mixed (i + 1))| := by
    refine congrArg₂ (|· - ·|) ((simulates i E).trans ?_) ((simulates i (unif _)).trans ?_) <;>
      exact congrArg accepts (funext fun k => by simp only [mixed, update_apply, Fin.ext_iff]; grind)
  simp only [step, ← Real.dist_eq]
  rw [Fin.sum_univ_eq_sum_range fun i => dist (accepts (mixed i)) (accepts (mixed (i + 1)))]
  refine le_of_eq_of_le ?_ (dist_le_range_sum_dist (fun i => accepts (mixed i)) r)
  rw [show mixed r = fun _ => unif _ from funext fun k => ite_eq_left k.2]
  rfl

/-- A block cipher as the S-boxes costs the advantages of the `r` reductions. -/
theorem advantage_withBlockCipher_le (computes : ∀ key, Computes (program key) (C key) c) (E : Law (Perm X))
    (hD : ∀ A ∈ D.support, A.AtMost q) {ideal : Law (Tw × Bool × M → M)} {bound : ℝ}
    (secure : QueryIndist q bound (withBlockCipher keys C (unif _)) ideal) :
    randomizedAdvantage D (withBlockCipher keys C E) ideal ≤ ∑ i, sprpAdvantage E (reduction keys program E D i) + bound :=
  (abs_sub_le _ _ _).trans (add_le_add (hybrid computes E) (secure.randomized hD))

/-- **Theorem 1.1 with a block cipher under `r` secret keys.** -/
theorem secret_sboxes : Statements.SecretSBoxes := by
  intro X Tw _ _ w r q δ layer E D hw hr hδ universal hD ε B small
  have secure := main X Tw w r q 0 δ layer hw hr hδ universal
  simp only [Nat.cast_zero, zero_add] at secure
  exact ⟨reduction_atMost networkProgram_computes E hD,
    advantage_withBlockCipher_le networkProgram_computes E hD (secure small).queryIndist⟩

end TweakableRounds
