import OneInstance.Cost.BlackBox
import OneInstance.Solver.Trials
import Shared.Complexity.Circuit.Majority
import Shared.Complexity.Circuit.Numbers

/-!
# The gates of a vote

Each candidate has a binary counter. The counters are then compared in turn with the highest so far.
-/

noncomputable section
namespace OneInstance
open Complexity

variable {Q R X Y : Type} [Bits Q] [Bits R] [Bits X] [Bits Y] [Zero Y]

/-- The winner is found from counters of `b` digits with one comparison and one selection for each candidate. -/
theorem hasCirc_winner (candidates : Finset Y) (b : ℕ) :
    HasCirc (fun counter : candidates → Fin b → F2 => winner fun y => num (counter y))
      (candidates.card * (7 * b + 3 * len Y)) := by
  -- The best candidate so far is kept together with its counter.
  let entry (counter : candidates → Fin b → F2) (y : candidates) := (y.val, counter y)
  have step (y : candidates) : HasCirc (fun p : (candidates → Fin b → F2) × Y × (Fin b → F2) =>
      if num p.2.2 < num (p.1 y) then entry p.1 y else p.2) (7 * b + 3 * len Y) := by
    have higher := (hasCirc_num_lt b).comp_proj
      (f := fun p : (candidates → Fin b → F2) × Y × (Fin b → F2) => (p.2.2, p.1 y)) (by fun_prop)
    refine (higher.ifThenElse (s := 0) (t := 0) (IsProj.hasCirc (by unfold entry; fun_prop)) IsProj.id.snd.hasCirc).mono ?_
    rw [len_prod, len_fun, len_F2, Fintype.card_fin]
    omega
  have scan (list : List candidates) :
      HasCirc (fun counter => (list.argmax fun y => num (counter y)).elim 0 (entry counter))
        (list.length * (7 * b + 3 * len Y)) := by
    induction list using List.reverseRecOn with
    | nil => exact (IsProj.const 0).hasCirc
    | append_singleton list y before =>
      obtain rfl | nonempty := eq_or_ne list []
      · exact ((IsProj.const y.val).prodMk (IsProj.apply y)).hasCirc
      refine ((before.share (step y)).congr fun counter => ?_).mono (by simp [add_one_mul])
      rw [List.argmax_concat]
      cases best : list.argmax fun y => num (counter y) with
      | none => exact absurd (List.argmax_eq_none.1 best) nonempty
      | some z => exact apply_ite (Option.elim · 0 (entry counter)) _ _ _
  refine ((IsProj.id.fst.comp_circ (scan Finset.univ.toList)).congr fun counter => ?_).mono (by simp)
  rw [winner]
  cases Finset.univ.toList.argmax fun y => num (counter y) <;> rfl

/-- The gates that a vote adds to each trial, for counters of `b` digits and candidates of `width` bits. -/
def voteGates (b width : ℕ) : ℕ := b * (b + 2) + (7 * b + 3 * width)

/-- A vote with `N` trials for each of at most `c` candidates. -/
theorem blackBox_vote {N b c s : ℕ} {candidates : Finset Y} {trial : (Q → Law R) → X → Y → Law Bool}
    (few : candidates.card ≤ c) (positive : 0 < N) (fits : N < 2 ^ b) (each : ∀ y, BlackBox (fun A x => trial A x y) 1 s) :
    BlackBox (fun A x => vote N candidates (trial A x)) (c * N) (c * N * (s + voteGates b (len Y))) := by
  have trials := BlackBox.pi fun y : candidates => BlackBox.pi fun _ : Fin N => each y
  have count (y : candidates) :
      HasCirc (fun results : candidates → Fin N → Bool => bin b (acceptances (results y))) (N * (b * (b + 2))) := by
    have result (i : Fin N) : IsProj fun results : candidates → Fin N → Bool => results y i := by fun_prop
    have counter := hasCirc_bin_card (s := 0) Finset.univ (fun i _ => (result i).ofBool.hasCirc) b
    rw [Finset.card_univ, Fintype.card_fin, zero_add] at counter
    exact counter.congr fun results => by simp only [acceptances, F2.ofBool_eq_one]
  have noOverflow (results : Fin N → Bool) : num (bin b (acceptances results)) = acceptances results :=
    num_bin (((Finset.card_le_univ _).trans (Fintype.card_fin N).le).trans_lt fits)
  have choose := ((hasCirc_winner candidates b).comp (HasCirc.pi_const count)).comp_proj (IsProj.id.snd (β := X))
  simp only [noOverflow] at choose
  have whole := trials.map
    (g := fun (_ : X) (results : candidates → Fin N → Bool) => winner fun y : candidates => acceptances (results y)) choose
  rw [Fintype.card_coe, Fintype.card_fin, mul_one] at whole
  refine whole.mono (Nat.mul_le_mul_right N few) ?_
  have shared := Nat.le_mul_of_pos_left (7 * b + 3 * len Y) positive
  rw [← mul_add, ← mul_add, mul_assoc c, voteGates]
  exact Nat.mul_le_mul few (by linarith)

end OneInstance
