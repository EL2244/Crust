import SumOfPermutations.Programming.Steps

/-! # A program is as secure and as fast as the procedure that it implements -/

noncomputable section
namespace SumOfPermutations
open Cryptography

theorem Proc.meanTicks_bind {X Y α β : Type} (F : X → Y) (p : Proc X Y α) (f : α → Proc X Y β) :
    (p >>= f).meanTicks F = p.meanTicks F + (p.run F).ex fun a => (f a).meanTicks F := by
  induction p <;> simp [meanTicks, run, Law.ex_add, add_assoc, *]

namespace SimulatorProgram
variable {X Y Q R : Shape} (S : SimulatorProgram X Y Q R)

/-- A bound on the number of steps between two ticks. -/
def size : ℕ := S.start.size + S.answer.size + 1

theorem start_size_le : S.start.size ≤ S.size := by rw [size]; omega
theorem answer_size_le : S.answer.size ≤ S.size := by rw [size]; omega

variable {G K M : Type} [AddGroup G] [Fintype G] (F : X.Value G K → Y.Value G K)

/-- The interaction of a distinguisher with the program, as a procedure. -/
def unfolded (D : QueryAlg (X.Value G K ⊕ Q.Value G K) (Y.Value G K ⊕ R.Value G K) Bool) (m : S.memory.Value G K) :
    Proc (X.Value G K) (Y.Value G K) Bool :=
  match D with
  | .ret b => pure b
  | .ask (.inl x) next => Proc.query x >>= fun y => unfolded (next (.inl y)) m
  | .ask (.inr a) next => S.answer.toProc G K (m, a) >>= fun r => unfolded (next (.inr r.1)) r.2

theorem mean_interact (D) (m : S.memory.Value G K) (φ : Bool → ℝ) :
    (S.interact G K F D m).mean (fun b _ => φ b) = fun _ => ((S.unfolded D m).run F).ex φ := by
  induction D generalizing m with
  | ret b => rfl
  | ask c next ih =>
    obtain x | a := c
    · exact ih _ m
    · simp only [interact, unfolded, Metered.mean_bind, ih, Proc.run_bind]
      exact funext (S.answer.mean_run_result F _ _)

/-- The steps of the last answer are bounded by its ticks. -/
theorem last_steps_le (A : QueryAlg _ _ (Q.Value G K)) (m : S.memory.Value G K) (c : Cost) :
    (S.interact G K F (A.bind fun a => .ask (.inr a) fun _ => .ret true) m).mean (fun _ c' => c'.steps) c ≤
      (S.interact G K F (A.bind fun _ => .ret true) m).mean (fun _ c' => c'.steps) c + S.size *
        (1 + (S.unfolded (A.bind fun a => .ask (.inr a) fun _ => .ret true) m).meanTicks F -
          (S.unfolded (A.bind fun _ => .ret true) m).meanTicks F) := by
  induction A generalizing m c with
  | ret a =>
    refine (S.answer.mean_run_steps_le F (m, a) S.answer_size_le c).trans_eq ?_
    simp only [QueryAlg.bind, interact, unfolded, Proc.meanTicks_bind, Metered.mean_pure]
    simp [pure, Proc.meanTicks]
  | ask query next ih =>
    obtain x | a := query
    · exact ih _ m c
    · refine (((S.answer.run G K F (m, a)).run c).ex_mono fun out => ih (.inr out.1.1) out.1.2 out.2).trans_eq ?_
      have result := fun φ => S.answer.mean_run_result F (m, a) φ c
      simp only [QueryAlg.bind, interact, unfolded, Proc.meanTicks_bind, Metered.mean_bind, ← result]
      simp only [Metered.mean, Law.ex_add, Law.ex_sub, Law.ex_const_mul, Law.ex_const]
      ring

namespace Implements
variable {S} {P : Procedure (X.Value G K) (Y.Value G K) (Q.Value G K) (R.Value G K) M} (h : S.Implements G K P)
include h

/-- The program starts from one memory, and from there it mirrors the procedure through the whole interaction. -/
theorem exists_start : ∃ m, (∀ F c, ∀ out ∈ ((S.start.run G K F ()).run c).support, out.1 = m) ∧
    ∀ D, Proc.Mirrors id id id (S.unfolded D m) (P.interact D P.start) := by
  obtain ⟨write, start, answer⟩ := h
  refine ⟨write P.start, fun F c => Law.pr_eq_one_iff.1 ?_, fun D => ?_⟩
  · classical
    rw [Law.pr_eq]
    refine (S.start.mean_run_queries F () (fun m _ => if m = write P.start then 1 else 0) c).trans ?_
    rw [start.mean_tally]
    exact ite_eq_left rfl
  · generalize P.start = m
    induction D generalizing m with
    | ret b => exact .pure b
    | ask c next ih =>
      obtain x | a := c
      · exact .bind (w := id) (fun _ _ _ _ same φ => same x φ) fun y => ih _ m
      · exact (answer m a).bind fun r => ih _ r.2

/-- If a step costs `x` and a query `y`, the program needs the procedure's savings and income, and one more tick for
each. -/
theorem price_le {x y savings income : ℝ} (hx : 0 ≤ x) (nonneg : 0 ≤ income) (lives : P.LivesOn (x * S.size) y savings income)
    {D} {q : ℕ} (hD : D.AtMost q) : ∀ out ∈ (S.play G K F D).support,
      x * out.2.steps + y * out.2.queries ≤ x * S.size + savings + q * (x * S.size + income) := by
  obtain ⟨write, start, answer⟩ := h
  obtain ⟨credit, credit_nonneg, initial, within⟩ := lives
  have each : 0 ≤ x * S.size + income := by positivity
  have rest (m : M) (c : Cost) : ∀ out ∈ ((S.interact G K F D (write m)).run c).support,
      x * out.2.steps + y * out.2.queries ≤ x * c.steps + y * c.queries + credit m + q * (x * S.size + income) := by
    induction D generalizing q m c with
    | ret b =>
      intro out mem
      obtain rfl := Metered.mem_support_pure.1 mem
      linarith [credit_nonneg m, mul_nonneg q.cast_nonneg each]
    | ask query next ih =>
      obtain _ | q := q
      · exact hD.elim
      intro out mem
      push_cast
      obtain z | a := query
      · linarith [ih _ (hD _) m c out mem]
      · obtain ⟨⟨_, c'⟩, first, mem⟩ := Metered.mem_support_bind.1 mem
        obtain ⟨r, rfl, le⟩ := Program.run_within F S.answer_size_le (answer m a) hx (within m a) c _ first
        push_cast at le
        linarith [ih _ (hD _) r.2 c' out mem]
  intro out mem
  obtain ⟨⟨_, c⟩, first, mem⟩ := Metered.mem_support_bind.1 mem
  obtain ⟨m, rfl, le⟩ := Program.run_within F S.start_size_le start hx (y := y) (reserve := credit) initial _ _ first
  push_cast at le
  linarith [rest m c out mem]

theorem isFast {n c : ℝ} (fast : P.IsFast n c) (hn : 1 ≤ n) (hc : 0 ≤ c) {c' : ℝ} (le : S.size * (c + 1) ≤ c') :
    S.IsFast G K n c' := fun F D q hD out mem => by
  have pos : (0 : ℝ) < S.size := Nat.cast_pos.2 (Nat.succ_pos _)
  have queries := h.price_le F (x := 0) le_rfl zero_le_two (by rw [zero_mul]; exact fast.1) hD out mem
  have steps := h.price_le F (inv_pos.2 pos).le hc (by rw [inv_mul_cancel₀ pos.ne']; exact fast.2) hD out mem
  rw [inv_mul_cancel₀ pos.ne', zero_mul, add_zero, inv_mul_le_iff₀ pos] at steps
  have larger := mul_le_mul_of_nonneg_right le (add_nonneg q.cast_nonneg (zero_le_one.trans hn))
  exact ⟨by linarith, by linarith [mul_le_mul_of_nonneg_left hn pos.le]⟩

variable [Finite (X.Value G K)] [Finite (Y.Value G K)] [Nonempty (Y.Value G K)]

theorem simulates {C} {q : ℕ} {ε : ℝ} (secure : P.Simulates C q ε) : S.Simulates G K C q ε := fun D hD => by
  obtain ⟨m, start, mirrors⟩ := h.exists_start
  have same (F) (φ : Bool → ℝ) : (S.play G K F D).ex (φ ·.1) = ((P.interact D P.start).run F).ex φ := by
    refine (((S.start.run G K F ()).run ⟨0, 0⟩).ex_congr_support fun out mem => ?_).trans (Law.ex_const _ _)
    refine (congrFun (S.mean_interact F D out.1 φ) out.2).trans ?_
    rw [start F _ out mem, ← Proc.mean_tally_result F 0 _ φ ⟨0, 0⟩, (mirrors D).mean_tally]
    exact Proc.mean_tally_result ..
  exact (congrArg (|_ - ·|) (Law.ex_congr _ fun F => same F _)).trans_le (secure D hD)

theorem isPrompt {q : ℕ} {c : ℝ} (prompt : P.IsPrompt q c) {c' : ℝ} (le : S.size * (c + 1) ≤ c') : S.IsPrompt G K q c' := by
  intro A hA
  obtain ⟨m, start, mirrors⟩ := h.exists_start
  have ticks (F D) : (S.unfolded D m).meanTicks F = (P.interact D P.start).meanTicks F := by
    simpa [Proc.mean_tally_steps] using congrFun ((mirrors D).mean_tally F 1 fun _ c => c.steps) ⟨0, 0⟩
  have each (F) := ((S.start.run G K F ()).run ⟨0, 0⟩).ex_mono_support fun out mem =>
    (S.last_steps_le F A out.1 out.2).trans_eq (congrArg (_ + ·) (by rw [start F _ out mem, ticks, ticks]))
  refine ((randomOracle _ _).ex_mono each).trans ?_
  simp only [Law.ex_add, Law.ex_sub, Law.ex_const_mul, Law.ex_const]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (by linarith [prompt A hA]) S.size.cast_nonneg).trans le)

end Implements
end SimulatorProgram
end SumOfPermutations
