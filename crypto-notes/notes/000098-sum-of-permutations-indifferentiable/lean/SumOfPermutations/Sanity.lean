import SumOfPermutations.Limits
import SumOfPermutations.Programming.UsualSense
import Shared.Cryptography.Ideal.RandomOracle

/-!
# The definitions reject what they should

The theorems of `Main.lean` are instances that meet the definitions. Here are a construction, a simulator and a program
that fail them.
-/

noncomputable section
namespace SumOfPermutations
open Cryptography
variable {G K : Type} [AddGroup G] [Fintype G] {ε : ℝ}

/-! ## The game -/

/-- One public permutation is not a random function: one query inverts it and a second checks the answer, while the simulator
cannot invert `F`. -/
theorem one_summand_fails {qS : ℕ} (h : (sumOfMany G 1).Indifferentiable 2 qS ε) : 1 - (qS + 1) / Fintype.card G ≤ ε := by
  classical
  obtain ⟨B, few, le⟩ := Cryptography.Indifferentiable.game (q := 1) (q' := 1) h (A := .query (0, false, 0))
    (QueryAlg.atMost_query _) (V := fun x => (QueryAlg.query x).map fun y => decide (y = 0))
    fun x => (QueryAlg.atMost_query x).map _
  have ideal := few.pr_output_hit_le (E := fun _ y => y = 0) (p := 1 / Fintype.card G) (by positivity)
    fun _ => (pr_unif_eq 0).le
  rw [Law.pr_eq_one_iff.2 fun P real => by
    obtain ⟨E, rfl⟩ := mem_support_law.1 real
    simp [sumOfMany, bothWays]] at le
  simp only [QueryAlg.run_map, QueryAlg.run_query] at le
  rw [mul_one_div] at ideal
  linarith [le.trans (add_le_add ((Law.pr_mono _ fun _ => of_decide_eq_true).trans ideal) le_rfl)]

/-- So no fast program simulates a single summand. -/
theorem SimulatorProgram.IsFast.one_summand_fails {S : PermutationSimulator 1} {n c : ℝ} (fast : S.IsFast G Unit n c)
    (nonneg : 0 ≤ n) (secure : S.Simulates G Unit (sumOfMany G 1) 2 ε) : 1 - (n + 5) / Fintype.card G ≤ ε := by
  refine le_trans (sub_le_sub_left (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) 1)
    (SumOfPermutations.one_summand_fails (programs_are_simulators S G Unit _ 2 n c ε fast secure))
  have := Nat.floor_le (a := 2 * ((2 : ℕ) : ℝ) + n) (by positivity)
  push_cast at this ⊢
  linarith

/-- A simulator for the sum of two permutations that does not read `F` is caught by three queries. -/
theorem simulator_must_query (h : (sumOfTwo G).Indifferentiable 3 0 ε) : 1 - 1 / Fintype.card G ≤ ε := by
  classical
  obtain ⟨B, few, le⟩ := Cryptography.Indifferentiable.game (q := 2) (q' := 1) h
    (A := (QueryAlg.query (0, true, 0)).bind fun a => (QueryAlg.query (1, true, 0)).map (a + ·))
    ((QueryAlg.atMost_query _).bind (m := 1) (n := 1) fun _ => (QueryAlg.atMost_query _).map _)
    (V := fun z => (QueryAlg.query 0).map fun y => decide (y = z)) fun _ => (QueryAlg.atMost_query _).map _
  obtain z | _ := B
  · have ideal := (QueryAlg.atMost_ret (Q := G) (R := G) (n := 0) (0 : G)).pr_output_hit_le (E := fun _ y => y = z)
      (p := 1 / Fintype.card G) (by positivity) fun _ => (pr_unif_eq z).le
    rw [Law.pr_eq_one_iff.2 fun P _ => by simp [sumOfTwo]] at le
    simp only [QueryAlg.run_map, QueryAlg.run_query, QueryAlg.run_ret] at le ideal
    push_cast at ideal
    linarith [le.trans (add_le_add ((Law.pr_mono _ fun _ => of_decide_eq_true).trans ideal) le_rfl)]
  · exact few.elim

/-! ## The cost -/

/-- A program that makes `|G|` queries to `F` before it answers. -/
def greedy : PermutationSimulator 2 where
  memory := .choice Unit
  start := .operation .copy
  answer := .both
    (.andThen (.both (.operation (.numeral 1 0 0)) (.operation .zero))
      (.andThen (.loop (.operation (.constant true)) .query) (.operation .second)))
    (.operation .first)

private theorem run_queries (F : G → G) (k : ℕ) (a : G) (c : Cost) :
    (countDown ((Program.operation (.constant true) : Program element element element bit).run G K F)
      ((Program.query : Program element element _ _).run G K F) k a).run c =
      Law.pure ((0, F^[k] a), ⟨c.steps + 2 * k, c.queries + k⟩) := by
  induction k generalizing a c with
  | zero => rfl
  | succ k ih =>
    refine (ih (F a) ⟨c.steps + 1 + 1, c.queries + 1⟩).trans ?_
    simp only [Function.iterate_succ_apply]
    congr 3 <;> omega

private theorem play_greedy (F : G → G) (a : Fin 2 × Bool × G) :
    greedy.play G K F (.ask (.inr a) fun _ => .ret true) = Law.pure (true, ⟨2 * Fintype.card G + 6, Fintype.card G⟩) := by
  have loop := run_queries (K := K) F (1 * Fintype.card G + 0 * Nat.log 2 (Fintype.card G) + 0) 0 ⟨4, 0⟩
  refine (congrArg (Law.bind · fun out : (ℕ × G) × Cost => Law.pure (true, Cost.mk (out.2.steps + 1 + 1) out.2.queries)) loop).trans ?_
  refine congrArg (fun c => Law.pure (true, c)) ?_
  dsimp only
  congr 1 <;> omega

/-- It is not fast, in queries or in steps, unless the group is tiny. -/
theorem greedy_not_fast {n c : ℝ} (h : greedy.IsFast G K n c) : Fintype.card G ≤ 2 + n ∧ Fintype.card G ≤ c * (1 + n) := by
  have := h (fun _ => 0) (.ask (.inr (0, true, 0)) fun _ => .ret true) 1 (by simp) (true, ⟨_, _⟩)
    (by rw [play_greedy, Law.support_pure]; exact Finset.mem_singleton_self _)
  push_cast at this
  constructor <;> linarith [this.1, this.2, (Fintype.card G).cast_nonneg (α := ℝ)]

/-- Nor is it prompt. -/
theorem greedy_not_prompt {c : ℝ} (h : greedy.IsPrompt G K 0 c) : Fintype.card G ≤ c := by
  have idle (F : G → G) : greedy.play G K F (.ret true) = Law.pure (true, ⟨1, 0⟩) := rfl
  have := h (.ret (0, true, 0)) (QueryAlg.atMost_ret _)
  simp only [SimulatorProgram.idealWorld, QueryAlg.ret_bind] at this
  rw [funext fun F => play_greedy (K := K) F (0, true, 0), funext idle] at this
  simp only [Law.ex_bind, Law.ex_pure, Law.ex_const] at this
  push_cast at this
  linarith [(Fintype.card G).cast_nonneg (α := ℝ)]

namespace SimulatorProgram
variable {X Y Q R : Shape} {S : SimulatorProgram X Y Q R}

/-- Answer the construction queries from `F`, and ask only the primitive queries. -/
private def primitiveOnly {X Y Q R : Type} (F : X → Y) : QueryAlg (X ⊕ Q) (Y ⊕ R) Bool → QueryAlg (X ⊕ Q) (Y ⊕ R) Bool
  | .ret b => .ret b
  | .ask (.inl x) next => primitiveOnly F (next (.inl (F x)))
  | .ask (.inr a) next => .ask (.inr a) fun r => primitiveOnly F (next r)

/-- `IsFast` counts all the queries of the distinguisher. Since it holds for every `F`, it is enough to count those that
the simulator answers, as the paper does. -/
theorem IsFast.of_primitive_queries {n c : ℝ} (fast : S.IsFast G K n c) (F) (D) (j : ℕ)
    (few : D.CostsAtMost (Sum.elim (fun _ => 0) fun _ => 1) j) :
    ∀ outcome ∈ (S.play G K F D).support, outcome.2.queries ≤ 2 * j + n ∧ outcome.2.steps ≤ c * (j + n) := by
  have same (m) : S.interact G K F D m = S.interact G K F (primitiveOnly F D) m := by
    clear few
    induction D generalizing m with
    | ret b => rfl
    | ask query next ih =>
      obtain x | a := query
      · exact ih _ m
      · simp only [primitiveOnly, interact, ih]
  have count : (primitiveOnly F D).AtMost j := by
    clear same
    induction D generalizing j with
    | ret b => trivial
    | ask query next ih =>
      obtain x | a := query
      · exact ih _ j (few.2 _)
      · obtain _ | j := j
        · exact absurd few.1 (by simp)
        · exact fun r => ih r j (few.2 r)
  rw [play, funext same]
  exact fast F _ j count

/-- Coins do not help a distinguisher. -/
theorem Simulates.randomized [Finite (X.Value G K)] [Finite (Y.Value G K)] [Nonempty (Y.Value G K)] {C} {q : ℕ}
    (h : S.Simulates G K C q ε) (D : Law (QueryAlg _ _ Bool)) (few : ∀ d ∈ D.support, d.AtMost q) :
    |(D.ex fun d => C.primitive.pr fun P => d.run (Sum.map (C.function P) P) = true) -
      D.ex fun d => (S.idealWorld G K d).pr (·.1 = true)| ≤ ε := by
  rw [← Law.ex_sub]
  exact (D.abs_ex_le _).trans (D.ex_le_const_support fun d mem => h d (few d mem))

end SimulatorProgram

end SumOfPermutations
