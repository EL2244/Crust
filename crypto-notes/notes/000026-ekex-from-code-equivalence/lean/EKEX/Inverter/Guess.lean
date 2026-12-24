import EKEX.Inverter.Rounds
import EKEX.Inverter.Amplification
import EKEX.Geometry.Typical
import Shared.Probability.Birthday

/-! # Guessing the images of the marked coordinates

An attempt guesses, makes a pass, and checks the result. A wrong guess never passes the check, since almost no code has an
automorphism. So we know the chance of an attempt well enough to amplify it. -/

noncomputable section
namespace EKEX.Inverter
open Geometry Complexity
variable {p N : ℕ} [Modulus p] {G : GateSet} {pass : State p N → Law (State p N)} {u : Fin (N + 1)} {Y : Code p (Fin (N + 1))}
  {π : Equiv.Perm (Fin (N + 1))}

open Classical in
/-- The permutation that the pass has found, if it is a solution and extends the guess. -/
def verdict (u : Fin (N + 1)) (start result : State p N) : Option (Equiv.Perm (Fin (N + 1))) :=
  if start.1.1.restrict ⇑result.2.1⁻¹ = start.1.2 ∧ ∀ i < u, result.2.1 i = start.2.1 i then some result.2.1⁻¹ else none

def attempt (pass : State p N → Law (State p N)) (u : Fin (N + 1)) (x : Instance p N) : Law (Option (Equiv.Perm (Fin (N + 1)))) :=
  (law fun guess => (x, guess, u)).bind fun start => (pass start).map (verdict u start)

theorem pr_guess (π : Equiv.Perm (Fin (N + 1))) :
    ((unif (Equiv.Perm (Fin (N + 1)))).pr fun guess => ∀ i < u, π (guess i) = i) = 1 / (N + 1).descFactorial u := by
  have := pr_perm_forall_eq (Fin.castLE_injective u.2.le) (π.symm.injective.comp (Fin.castLE_injective u.2.le))
  simp only [Fintype.card_fin] at this
  exact Eq.trans (Law.pr_congr _ fun guess =>
    ⟨fun h i => π.eq_symm_apply.2 (h _ i.2), fun h i lt => π.eq_symm_apply.1 (h ⟨i, lt⟩)⟩) this

theorem le_attempt {w : ℝ} (wins : ∀ s, At Y π u s → w ≤ (pass s).pr (At Y π N)) :
    w / (N + 1).descFactorial u ≤ (attempt pass u (Y, Y.restrict π)).pr (· ≠ none) := by
  classical
  rw [← mul_one_div, ← pr_guess π, Law.pr_eq, ← Law.ex_const_mul, attempt, Law.pr_bind, ex_law]
  refine Law.ex_mono _ fun guess => ?_
  split_ifs with right
  swap
  · rw [mul_zero]; exact Law.pr_nonneg _ _
  rw [mul_one, Law.pr_map]
  refine (wins _ ⟨rfl, rfl, right⟩).trans (Law.pr_mono _ fun s done => ?_)
  have all (i) : π (s.2.1 i) = i := by
    by_cases early : i.val < N
    · exact done.right i early
    by_cases early' : (π (s.2.1 i)).val < N
    · exact s.2.1.injective (π.injective (done.right _ early'))
    · exact Fin.ext (by omega)
  rw [verdict, ite_eq_left ⟨by rw [inv_eq_of_mul_eq_one_left (a := π) (Equiv.ext all)], fun i lt => π.injective ((all i).trans (right i lt).symm)⟩]
  simp

theorem attempt_le (rigid : ∀ σ : Equiv.Perm (Fin (N + 1)), Y.restrict σ = Y.restrict π → σ = π) :
    (attempt pass u (Y, Y.restrict π)).pr (· ≠ none) ≤ 1 / (N + 1).descFactorial u := by
  classical
  rw [← pr_guess π, attempt, Law.pr_bind, ex_law, Law.pr_eq]
  refine Law.ex_mono _ fun guess => ?_
  split_ifs with right
  · exact Law.pr_le_one _ _
  rw [Law.pr_map]
  refine (Law.pr_eq_zero _ fun s => not_not.2 (ite_eq_right fun ⟨solves, agrees⟩ => right fun i lt => ?_)).le
  rw [← rigid _ solves]
  exact s.2.1.symm_apply_eq.2 (agrees i lt).symm

/-- **From a pass to a solver.** -/
theorem not_PCE_of_pass {pass : LongHash → State p N → Law (State p N)} {Fine : Code p (Fin (N + 1)) → Prop} {H P : ℕ}
    {R w M ψ ς : ℝ} (runs : Quantum G pass R)
    (wins : Mostly fun O => ∀ Y π s, Fine Y → At Y π u s → w ≤ (pass O s).pr (At Y π N))
    (often : ((randomCode p (Fin (N + 1)) H).pr fun Y => ¬Fine Y) ≤ ς) (amplifies : Amplifies G w ((N + 1).descFactorial u) M ψ)
    (sizes : 1000 ≤ N + 1 ∧ N + 1 ≤ 2 ^ 14 ∧ 305 ≤ H ∧ 2 * H ≤ N + 1 ∧ 200 ≤ P ∧ P ≤ 890) (large : 2 ^ 135 ≤ R)
    (fits : M * R ≤ 0.998 * 2 ^ P) (ψ0 : 0 ≤ ψ) (enough : 0.5001 ≤ ψ * (0.99999 - ς)) : ¬PCE G p (N + 1) H P := by
  classical
  obtain ⟨long, short, wide, even, P0, P1⟩ := sizes
  have budget : (2 : ℝ) ^ 200 ≤ 2 ^ P := pow_le_pow_right₀ one_le_two P0
  have guessing : Cheap fun x : Instance p N => law fun guess : Equiv.Perm (Fin (N + 1)) => (x, guess, u) := by cheap
  have attempts : Quantum G (fun O => attempt (pass O) u) (1.0001 * R) :=
    ((guessing.samples.quantum guessing.short).andThen (runs.call (s := preparation) (before := id)
      (after := fun x : State p N × State p N => verdict u x.1 x.2) (by unfold preparation; circuit [Function.id_def])
      (by unfold preparation; circuit [verdict]) (by unfold preparation; circuit))).mono
      (by simp only [preparation]; push_cast; linarith only [large])
  obtain ⟨K, cost, finds⟩ := amplifies _ _ attempts (by linarith only [large])
    (le_trans (by linarith only [fits, budget]) (pow_le_pow_right₀ one_le_two P1)) (by circuit)
  refine ((cost.call (s := preparation) (before := id) (after := fun x : Instance p N × Option (Equiv.Perm (Fin (N + 1))) =>
    fun i => x.2.elim i fun σ => σ i) (by unfold preparation; circuit [Function.id_def]) (by unfold preparation; circuit)
    (by unfold preparation; circuit)).mono (by simp only [preparation]; push_cast; linarith only [fits, budget])).not_PCE
    short (by omega) (by omega) (wins.mono fun O wins => enough.trans ?_)
  let Good (Y : Code p (Fin (N + 1))) : Prop := ¬(¬Fine Y ∨ ∃ σ : Equiv.Perm (Fin (N + 1)), σ ≠ 1 ∧ Y.restrict σ = Y)
  have good : 0.99999 - ς ≤ (randomCode p (Fin (N + 1)) H).pr Good := by
    rw [Law.pr_not]
    have rigid := pr_automorphism (p := p) (I := Fin (N + 1)) (by simpa using even) (by simpa using long) (by simpa using short) wide
    have := (Law.pr_or_le _ _ _).trans (add_le_add often rigid)
    unfold negligible at this
    linarith only [this]
  refine (mul_le_mul_of_nonneg_left good ψ0).trans ?_
  rw [Law.pr_eq, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun Y => Law.const_le_ex _ fun π => ?_
  by_cases isGood : Good Y
  swap
  · rw [ite_eq_right isGood, mul_zero]; exact Law.pr_nonneg _ _
  rw [ite_eq_left isGood, mul_one, Law.pr_map]
  refine (finds O (Y, Y.restrict π) (le_attempt fun s => wins Y π s (not_not.1 fun no => isGood (.inl no)))
    (attempt_le fun σ same => by_contra fun ne => isGood (.inr ⟨σ * π⁻¹, mt mul_inv_eq_one.1 ne, ?_⟩))).trans
    (Law.pr_mono _ fun o ⟨answers, possible⟩ => ?_)
  · refine Eq.trans (Submodule.ext fun _ => ?_) ((congrArg (LinearCode.restrict · π.symm) same).trans (restrict_restrict_symm π Y))
    simp only [mem_restrict_equiv]; rfl
  · obtain ⟨_, start, possible⟩ := Law.mem_support_bind.1 possible
    obtain ⟨guess, rfl⟩ := mem_support_law.1 start
    obtain ⟨s, -, rfl⟩ := Law.mem_support_map.1 possible
    unfold verdict at answers ⊢
    split_ifs at answers ⊢ with checked
    exacts [⟨_, rfl, checked.1⟩, absurd rfl answers]

end EKEX.Inverter
