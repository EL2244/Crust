import SymmetricActions.Statements
import Shared.Complexity.Circuit.Boolean
import Shared.Probability.Basic

/-! # Diffie–Hellman on two halves (Section 4.1)

If one party slips in a hidden rotation, Eve must still find the other party's key, or that party could detect the change. So
when both do it, she finds Alice's key and she finds Bob's. But then these keys differ. -/

noncomputable section
namespace SymmetricActions
open Equiv Complexity Cryptography

variable {A : Action} {n : ℕ}

/-- Whoever computes a key from a shuffled object can check a guess at it, so the guess stays right when `α` is slipped in. -/
theorem Hides.still_found {U : Subgroup (Perm (Fin n))} {α g : Perm (Fin n)} {x : A.Object n} {S T : ℕ} {ε : ℝ}
    {guess : A.Object n → Str (A.length n)} (h : Hides U α x (S + T + 2 * A.length n) ε) (small : HasCirc guess S)
    (key : HasCirc (fun y : A.Object n => g • y) T) :
    ((unif U).pr fun u => guess (u.1 • x) = (g • u.1 • x).1) ≤
      ((unif U).pr fun u => guess (u.1 • α • x) = (g • u.1 • α • x).1) + ε := by
  have read : IsProj fun y : A.Object n => y.1 := .pi fun i => IsProj.bit (f := fun y : A.Object n => y) i .id
  have close := (abs_le.1 (h _ ((small.eqTest ((read.hasCirc (s := 0)).comp key)).mono (by simp)))).2
  simp only [pr_law, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at close
  linarith

theorem twoHalves : TwoHalves := by
  intro A n x U V α β S T ε relabel commute differ hidesα hidesβ eve small
  -- The probability that Eve finds the object `key u v` when the parties slip in `a` and `b`.
  let finds (a b : A.Object n) (key : U → V → A.Object n) : ℝ :=
    (unif U).ex fun u => (unif V).pr fun v => eve (u.1 • a, v.1 • b) = (key u v).1
  have alice (b) (g : Perm (Fin n)) :
      finds x b (fun u v => (v * g) • u.1 • x) ≤ finds (α • x) b (fun u v => (v * g) • u.1 • α • x) + ε := by
    have := (unif V).ex_mono fun v => hidesα.still_found (small.comp_proj (f := (·, v.1 • b)) (by fun_prop)) (relabel (v * g))
    rw [Law.ex_add, Law.ex_const] at this
    exact ((Law.ex_comm ..).trans_le this).trans_eq (congrArg (· + ε) (Law.ex_comm ..))
  have bob (a) (g : Perm (Fin n)) :
      finds a x (fun u v => (u * g) • v.1 • x) ≤ finds a (β • x) (fun u v => (u * g) • v.1 • β • x) + ε := by
    have := (unif U).ex_mono fun u => hidesβ.still_found (small.comp_proj (f := (u.1 • a, ·)) (by fun_prop)) (relabel (u * g))
    rwa [Law.ex_add, Law.ex_const] at this
  have swap {g h : Perm (Fin n)} (c : Commute g h) (y : A.Object n) : h • g • y = g • h • y := by rw [smul_smul, ← c.eq, mul_smul]
  -- The real keys agree.
  have agree (u : U) (v : V) (y : A.Object n) := swap (commute u u.2 v v.2).1 y
  have pastα (v : V) (y : A.Object n) := (swap (commute 1 U.one_mem v v.2).2.2 y).symm
  have pastβ (u : U) (y : A.Object n) := swap (commute u u.2 1 V.one_mem).2.1 y
  have both := And.intro (And.intro (alice x 1) (bob (α • x) α)) (And.intro (bob x 1) (alice (β • x) β))
  simp only [mul_smul, one_smul, pastα, pastβ, agree] at both
  have exclusive : finds (α • x) (β • x) (fun u v => u.1 • v.1 • α • β • x) +
      finds (α • x) (β • x) (fun u v => u.1 • v.1 • β • α • x) ≤ 1 := by
    refine (Law.ex_add ..).symm.trans_le (Law.ex_le_const _ fun u => ?_)
    rw [← le_sub_iff_add_le, ← Law.pr_not]
    exact Law.pr_mono _ fun v h h' => differ (smul_left_cancel v.1 (smul_left_cancel u.1 (Subtype.ext (h.symm.trans h'))))
  rw [pr_law, pr_unif_prod]
  show finds x x (fun u v => u.1 • v.1 • x) ≤ _
  linarith [both.1.1, both.1.2, both.2.1, both.2.2]

end SymmetricActions
