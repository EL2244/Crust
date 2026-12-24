import MirrorTheory.Statements
import MirrorTheory.Systems.GluingHelps
import MirrorTheory.Constructions.TwoWorlds
import Shared.LinearAlgebra.Estimates
/-!
# The example of the introduction

Each output of `π(0‖x) ⊕ π(1‖x)` glues two values of `π` into a rod. By the mirror theorem, every transcript without a zero is
at least as likely as for a random function. So the advantage is at most the probability that a random function shows a zero,
and waiting for a zero attains it.
-/
noncomputable section
open Finset Cryptography
open Fintype (card)

namespace MirrorTheory

/-- The rod `i` has the ends `(i, 0)` and `(i, 1)`, with the difference `y i`. -/
def rods {G ι : Type} [Group G] (y : ι → G) : Glued G (ι × ZMod 2) ι := ⟨Prod.fst, fun a => if a.2 = 0 then 1 else y a.1⟩

/-- The mirror theorem for at most `N / 64` rods. -/
theorem rods_noCollision {G ι : Type} [Group G] [Fintype G] [Fintype ι] {y : ι → G} (hy : ∀ i, y i ≠ 1)
    (few : 64 * card ι ≤ card G) :
    (card G).descFactorial (card ι * 2) / (card G : ℝ) ^ (card ι * 2) ≤ (rods y).noCollision := by
  classical
  have size (i : ι) : #((rods y).points i) = 2 := by
    rw [show (rods y).points i = {i} ×ˢ univ by ext ⟨j, b⟩; simp [Glued.points, rods, eq_comm]]
    simp
  have nondegenerate : (rods y).NonDegenerate := by
    have two : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rintro ⟨i, b⟩ ⟨j, c⟩ (rfl : i = j)
    obtain rfl | rfl := two b <;> obtain rfl | rfl := two c <;> simp [rods, hy i, (hy i).symm]
  simpa using (rods y).mirror nondegenerate (by simp [size]; omega)

/-- Non-zero outputs are likely, with the inputs indexed by any finite type. -/
theorem xor_outputs_ge {n : ℕ} {ι : Type} [Fintype ι] {x : ι → Fin n → ZMod 2} {y : ι → Fin (n + 1) → ZMod 2}
    (few : 64 * card ι ≤ 2 ^ (n + 1)) (hx : x.Injective) (hy : ∀ i, y i ≠ 0) :
    (1 / 2 ^ (n + 1) : ℝ) ^ card ι ≤ (law xorOfPermutation).pr fun f => ∀ i, f (x i) = y i := by
  classical
  let X : Glued (BitStrings (n + 1)) _ ι := rods fun i => .ofAdd (y i)
  have order : card (BitStrings (n + 1)) = 2 ^ (n + 1) := (Fintype.card_congr Multiplicative.toAdd).trans (by simp)
  have mirror : _ ≤ X.noCollision := rods_noCollision hy (order ▸ few)
  rw [order] at mirror
  have tuples_pos : (0 : ℝ) < (2 ^ (n + 1)).descFactorial (card ι * 2) :=
    Nat.cast_pos.2 (Nat.descFactorial_pos.2 (by omega))
  -- A placement of the rods without a collision prescribes `2 q` distinct values of `π`.
  have placement (g : ι → BitStrings (n + 1)) (hg : (X.throw g).Injective) :
      (1 : ℝ) / (2 ^ (n + 1)).descFactorial (card ι * 2) ≤ (unif (Equiv.Perm (Fin (n + 1) → ZMod 2))).pr fun f =>
        (fun i => Multiplicative.ofAdd (f (Fin.cons 0 (x i)))) = g ∧ ∀ i, xorOfPermutation f (x i) = y i := by
    have inputs : Function.Injective fun a : ι × ZMod 2 => (Fin.cons a.2 (x a.1) : Fin (n + 1) → ZMod 2) :=
      fun a b h => Prod.ext (hx (Fin.cons_inj.1 h).2) (Fin.cons_inj.1 h).1
    refine le_trans (by simp) ((pr_perm_forall_eq inputs (Multiplicative.toAdd.injective.comp hg)).ge.trans
      (Law.pr_mono _ fun f h => ⟨funext fun i => ?_, fun i => ?_⟩))
    · simp [h (i, 0), X, rods, Glued.throw]
    · simp [xorOfPermutation, h (i, 0), h (i, 1), X, rods, Glued.throw, ← add_assoc, ZModModule.add_self]
  rw [pr_law]
  refine le_trans ?_ (count_mul_le_pr _ placement)
  rw [← Glued.noCollision, Fintype.card_fun, order]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right mirror (Nat.cast_nonneg _))
    (one_div_pos.2 tuples_pos).le)
  push_cast
  rw [pow_mul, one_div_pow]
  field_simp

theorem xor_outputs_are_likely : XorOutputsAreLikely := fun n q x y few hx hy => by
  simpa only [Fintype.card_fin] using xor_outputs_ge (by rwa [Fintype.card_fin]) hx hy

/-- In `q` queries, a random oracle gives the answer `z` no more often than `q` uniform samples include it. -/
theorem pr_answer_le {Q R α : Type} [Fintype Q] [Fintype R] [Nonempty R] {A : QueryAlg Q R α} {q : ℕ} (hA : A.AtMost q) (z : R) :
    ((randomOracle Q R).pr fun O => ∃ x, (x, z) ∈ A.trace O) ≤ 1 - (1 - 1 / card R) ^ q := by
  classical
  have bound := ex_occurrences_le (QueryAlg.atMost_iff_costsAtMost.1 hA) Function.injective_id (fun _ => rfl) z
    (φ := fun a => 1 - 0 ^ a) fun a b h => sub_le_sub_left (pow_le_pow_of_le_one le_rfl zero_le_one h) 1
  rw [(binomial _ _).ex_sub, Law.ex_const, ex_binomial_pow (by positivity) ((pr_unif_eq z).ge.trans (Law.pr_le_one _ _)),
    mul_zero, zero_add] at bound
  refine (Law.pr_le_ex _ (fun O => sub_nonneg.2 (pow_le_one₀ le_rfl zero_le_one)) fun O ⟨x, hx⟩ => ?_).trans bound
  have occurs : occurrences id z (A.trace O) ≠ 0 := card_ne_zero_of_mem (mem_filter.2 ⟨mem_univ x, hx⟩)
  rw [zero_pow occurs, sub_zero]

theorem xor_is_pseudorandom : XorIsPseudorandom := by
  intro n q few N ideal
  have exact : QueryIndist q (1 - (1 - 1 / N) ^ q) (law xorOfPermutation) ideal := fun D hD => by
    refine (D.h_coefficient _ ideal (fun τ => ∃ x, (x, 0) ∈ τ) le_rfl ?_).trans (by simpa [N] using pr_answer_le hD 0)
    rintro O - τ rfl nonzero
    have short := (D.trace O).toFinset_card_le.trans (hD.length_trace_le O)
    have likely := xor_outputs_ge (ι := (D.trace O).toFinset) (x := (·.1.1)) (y := (·.1.2)) (by rw [Fintype.card_coe]; omega)
      (fun a b h => Subtype.ext ((D.agrees_trace O).injOn_fst a.2 b.2 h))
      fun a h => nonzero ⟨a.1.1, h ▸ List.mem_toFinset.1 a.2⟩
    rw [Fintype.card_coe] at likely
    rw [pr_agrees_randomOracle (D.agrees_trace O)]
    simpa [Agrees] using likely
  refine ⟨exact, exact.mono le_rfl ?_⟩
  have : 1 / N ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
  linarith [Real.one_sub_mul_le_one_sub_pow (x := 1 / N) (by linarith) q, mul_one_div (q : ℝ) N]

theorem run_waitForZero {Q R : Type} [Zero R] [DecidableEq R] (O : Q → R) (xs : List Q) :
    (waitForZero xs).run O = true ↔ ¬∀ x ∈ xs, ¬O x = 0 := by
  induction xs with
  | nil => simp [waitForZero]
  | cons x xs ih => by_cases h : O x = 0 <;> simp [waitForZero, h, ih]

theorem waiting_for_zero_is_best : WaitingForZeroIsBest := by
  intro n xs distinct D advantage
  suffices attained : D.AtMost xs.length ∧ advantage D = 1 - (1 - 1 / 2 ^ (n + 1)) ^ xs.length from
    ⟨attained.1, attained.2, fun few D' hD' => attained.2 ▸ (xor_is_pseudorandom n _ few).1 D' hD'⟩
  refine ⟨?_, ?_⟩
  · clear distinct
    induction xs with
    | nil => simp [D, waitForZero]
    | cons x xs ih =>
      refine QueryAlg.atMost_ask_succ.2 fun r => ?_
      split_ifs
      exacts [QueryAlg.atMost_ret _, ih]
  have real : (law xorOfPermutation).pr (D.run · = true) = 0 := by
    rw [pr_law]
    refine Law.pr_eq_zero _ fun f h => (run_waitForZero _ xs).1 h fun x _ zero => ?_
    have same : f (Fin.cons 0 x) = f (Fin.cons 1 x) :=
      (add_eq_zero_iff_eq_neg.1 zero).trans (add_eq_zero_iff_neg_eq.1 (ZModModule.add_self _))
    exact zero_ne_one (Fin.cons_inj.1 (f.injective same)).1
  have ideal : (randomOracle _ _).pr (D.run · = true) = 1 - (1 - 1 / 2 ^ (n + 1)) ^ xs.length := by
    simp only [D, run_waitForZero, ← List.mem_toFinset]
    rw [Law.pr_not, randomOracle, unif_fun, Law.pr_pi_forall_mem _ _ fun _ r => ¬r = 0, prod_const, Law.pr_not, pr_unif_eq,
      List.toFinset_card_of_nodup distinct]
    simp
  simp only [advantage]
  rw [QueryAlg.advantage, real, zero_sub, abs_neg, abs_of_nonneg (Law.pr_nonneg _ _), ideal]

end MirrorTheory
