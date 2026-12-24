import FunctionInversion.Definitions
import FunctionInversion.Background.Probability
import Shared.Cryptography.Ideal.Basic

/-!
# A successful inverter finds many points

The opening of the proof of Lemma 5.3. On the challenge `f x`, an inverter may output any preimage. But a random
function has few collisions, so it often outputs `x` itself.

The paper makes the inverter query its output. Here a point counts as found when it is the output, so no query is added.
-/

noncomputable section
namespace FunctionInversion
open Finset Cryptography

/-! ## Stopping at the first preimage -/

section
variable {X V : Type} [DecidableEq V]

/-- Run a search, but stop as soon as it has queried a preimage of `y`, and output that preimage. -/
def stopAtPreimage (y : V) : QueryAlg X V X → QueryAlg X V X
  | .ret x => .ret x
  | .ask x next => .ask x fun v => if v = y then .ret x else stopAtPreimage y (next v)

theorem atMost_stopAtPreimage (y : V) {A : QueryAlg X V X} {T : ℕ} (h : A.AtMost T) :
    (stopAtPreimage y A).AtMost T := by
  induction A generalizing T with
  | ret x => exact h
  | ask x next ih =>
    obtain _ | T := T
    · exact h
    · refine QueryAlg.atMost_ask_succ.2 fun v => ?_
      split_ifs
      exacts [QueryAlg.atMost_ret x, ih v (h v)]

theorem run_stopAtPreimage {y : V} {A : QueryAlg X V X} {f : X → V} (h : f (A.run f) = y) :
    f ((stopAtPreimage y A).run f) = y := by
  induction A with
  | ret x => exact h
  | ask x next ih =>
    rw [stopAtPreimage, QueryAlg.run_ask]
    split_ifs with hit
    exacts [hit, ih _ h]

theorem countP_stopAtPreimage (y : V) (A : QueryAlg X V X) (f : X → V) :
    ((stopAtPreimage y A).asked f).countP (f · = y) ≤ 1 := by
  induction A with
  | ret x => simp [stopAtPreimage]
  | ask x next ih => by_cases hit : f x = y <;> simp [stopAtPreimage, hit, ih]

/-! ## Fibers of a random function -/

variable [Fintype X] [Fintype V]

/-- The number of preimages of `y`. -/
private def fiber (f : X → V) (y : V) : ℝ := #{x | f x = y}

private theorem sum_fiber_mul (f : X → V) (φ : V → ℝ) : ∑ y, fiber f y * φ y = ∑ x, φ (f x) := by
  simpa [fiber] using sum_fiberwise' univ f φ

private theorem ex_sum_fiber_sq [DecidableEq X] [Nonempty V] (le : Fintype.card X ≤ Fintype.card V) :
    𝐄 f : X → V, ∑ y, fiber f y ^ 2 ≤ 2 * Fintype.card X := by
  have collide (x z : X) : Pr[f : X → V | f z = f x] ≤ 𝟙[z = x] + 1 / Fintype.card V := by
    by_cases h : z = x
    · simp [h]
    · rw [← ex_ind, ← ex_update z]
      simp [Function.update_of_ne (Ne.symm h), ex_ind, pr_unif_eq, h]
  have others : (Fintype.card X : ℝ) / Fintype.card V ≤ 1 :=
    div_le_one_of_le₀ (Nat.cast_le.2 le) (Nat.cast_nonneg _)
  calc 𝐄 f : X → V, ∑ y, fiber f y ^ 2 = ∑ x : X, ∑ z : X, Pr[f : X → V | f z = f x] := by
        simp only [sq, sum_fiber_mul]
        simp only [fiber, ← sum_ind, Law.ex_sum, ex_ind]
    _ ≤ Fintype.card X * 2 := sum_le_mul le_rfl zero_le_two fun x _ => (sum_le_sum fun z _ => collide x z).trans <| by
        simp only [sum_add_distrib, ind_eq_ite, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul,
          mul_one_div]
        linarith only [others]
    _ = 2 * Fintype.card X := mul_comm _ _

end

/-! ## Found points -/

variable {M N S T : ℕ} {ε : ℝ}

/-- The inverter queries at most one preimage of its challenge. -/
def Inverter.StopsAtPreimage (A : Inverter M N S T) : Prop :=
  ∀ advice y f, ((A.search advice y).asked f).countP (f · = y) ≤ 1

/-- A point is *found* if it is the output on its own value. -/
def Inverter.found (A : Inverter M N S T) (f : Fin M → Fin N) : Finset (Fin M) := {x | A.output f (f x) = x}

/-- There is one found point for each value that is inverted. -/
theorem Inverter.card_found (A : Inverter M N S T) (f : Fin M → Fin N) :
    (#(A.found f) : ℝ) = ∑ y, 𝟙[f (A.output f y) = y] := by
  rw [sum_ind, Nat.cast_inj]
  refine card_bij' (fun x _ => f x) (fun y _ => A.output f y) ?_ ?_ ?_ ?_ <;> simp +contextual [found]

variable [NeZero M] [NeZero N]

/-- A deterministic inverter with success probability `ε` finds `ε² M / 2` points on average. -/
theorem Inverter.le_ex_card_found (A : Inverter M N S T) (pos : 0 < ε) (le : M ≤ N)
    (succeeds : ε ≤ 𝐄 f : Fin M → Fin N, Pr[x : Fin M | f (A.output f (f x)) = f x]) :
    ε ^ 2 * M / 2 ≤ 𝐄 f : Fin M → Fin N, (#(A.found f) : ℝ) := by
  -- A value with `s` preimages accounts for `s` successes, and `ε s ≤ 1 + (ε s)² / 4`.
  have value (p : Prop) (s : ℝ) : ε * (s * 𝟙[p]) ≤ 𝟙[p] + ε ^ 2 / 4 * s ^ 2 := by
    by_cases h : p
    · rw [ind_pos h]; linarith only [sq_nonneg (ε * s - 2)]
    · rw [ind_neg h]; linarith only [sq_nonneg (ε * s)]
  have table (f : Fin M → Fin N) : ε * (M * Pr[x : Fin M | f (A.output f (f x)) = f x]) ≤
      #(A.found f) + ε ^ 2 / 4 * ∑ y, fiber f y ^ 2 := by
    have h := sum_le_sum (s := univ) fun y _ => value (f (A.output f y) = y) (fiber f y)
    rwa [sum_add_distrib, ← mul_sum, ← mul_sum, sum_fiber_mul, sum_eq_card_mul_ex_unif, Fintype.card_fin,
      ← card_found] at h
  have mean := (unif (Fin M → Fin N)).ex_mono table
  simp only [Law.ex_add, Law.ex_const_mul] at mean
  have squares := ex_sum_fiber_sq (X := Fin M) (V := Fin N) (by simpa using le)
  rw [Fintype.card_fin] at squares
  linarith only [mean, mul_le_mul_of_nonneg_left squares (sq_nonneg ε),
    mul_le_mul_of_nonneg_left succeeds (mul_nonneg pos.le (Nat.cast_nonneg M))]

/-- Fix the coins, and stop at the first preimage. -/
theorem exists_inverter_finding {𝒜 : Law (Inverter M N S T)} (pos : 0 < ε) (le : M ≤ N)
    (succeeds : ε ≤ success 𝒜 (randomFunction M N)) :
    ∃ A : Inverter M N S T, A.StopsAtPreimage ∧ ε ^ 2 * M / 2 ≤ 𝐄 f : Fin M → Fin N, (#(A.found f) : ℝ) := by
  simp only [success, Law.pr_prod, randomFunction] at succeeds
  obtain ⟨A, best⟩ := 𝒜.exists_ex_le fun A => 𝐄 f : Fin M → Fin N, Pr[x : Fin M | f (A.output f (f x)) = f x]
  refine ⟨⟨A.advice, fun a y => stopAtPreimage y (A.search a y), fun a y => atMost_stopAtPreimage y (A.queries a y)⟩,
    fun _ y f => countP_stopAtPreimage y _ f, Inverter.le_ex_card_found _ pos le ?_⟩
  exact (succeeds.trans best).trans (Law.ex_mono _ fun f => Law.pr_mono _ fun x => run_stopAtPreimage)

end FunctionInversion
