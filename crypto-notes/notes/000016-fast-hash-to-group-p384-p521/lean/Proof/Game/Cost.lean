import Spec.Tries
import Proof.Game.Sampler
import Proof.Simulator

/-! # The cost of the simulator: tries -/
namespace HashToGroup.Game
open Proof
open Function Finset
open scoped Classical
set_option linter.unusedSectionVars false

variable {α β Ω Ω' : Type} [Fintype Ω] [Nonempty Ω] [Fintype Ω'] [Nonempty Ω']

theorem uniform_prod (F : Ω × Ω' → PMF β) :
    (PMF.uniformOfFintype (Ω × Ω')).bind F
      = (PMF.uniformOfFintype Ω).bind fun a => (PMF.uniformOfFintype Ω').bind fun b => F (a, b) := by
  ext x
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, ENNReal.tsum_prod', ← ENNReal.tsum_mul_left,
    Fintype.card_prod, Nat.cast_mul]
  rw [ENNReal.mul_inv (by simp) (by simp)]; simp only [mul_assoc]

theorem uniform_equiv (e : Ω ≃ Ω') (F : Ω' → PMF β) :
    (PMF.uniformOfFintype Ω').bind F = (PMF.uniformOfFintype Ω).bind fun a => F (e a) := by
  ext x
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_congr e]
  exact (e.tsum_eq _).symm

theorem tries_asks (k : ℕ) : (tries (α := α) k).Asks k := by
  induction k with
  | zero => trivial
  | succ k ih => rintro (_ | a); exacts [ih, trivial]

/-- The loop that draws a coin for each try has the law of the loop on k coins drawn at once. -/
theorem tries_law (attempt : Ω → Option α) (k n : ℕ) :
    ((tries k).run (tryOracle attempt) n).map Prod.fst
      = (PMF.uniformOfFintype (Fin k → Ω)).map (retry attempt k) := by
  induction k generalizing n with
  | zero =>
    simp only [tries, Prog.run, PMF.pure_map]
    exact (PMF.map_const _ _).symm
  | succ k ih =>
    change _ = PMF.bind _ _
    rw [uniform_equiv (Fin.consEquiv fun _ : Fin (k + 1) => Ω), uniform_prod]
    simp only [tries, Prog.run, tryOracle, PMF.bind_map, PMF.map_bind, comp_def]
    refine congrArg _ (funext fun ω => ?_)
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, retry, Fin.cons_zero, Fin.tail_cons]
    cases attempt ω with
    | none => exact ih _
    | some a => simp [Prog.run, PMF.pure_map]

/-- If a try succeeds with probability s, the mean number of tries is at most 1 / s. -/
theorem meanTries_le (attempt : Ω → Option α) (k : ℕ) :
    (#{ω | (attempt ω).isSome} : ENNReal) * meanTries attempt k ≤ Fintype.card Ω := by
  set s : ENNReal := (#{ω | (attempt ω).isSome} : ENNReal) with hs
  have hΩ : (Fintype.card Ω : ENNReal) ≠ 0 := by simp
  suffices ∀ n : ℕ, s * ∑' r, (tries k).run (tryOracle attempt) n r * r.2 ≤ s * n + Fintype.card Ω by
    simpa [meanTries] using this 0
  have point (a : Option α) (n : ℕ) : ∑' r : Option α × ℕ, PMF.pure (a, n) r * r.2 = n := by
    rw [tsum_eq_single (a, n) fun r hr => by simp [hr]]; simp
  induction k with
  | zero => intro n; simp only [tries, Prog.run, point]; exact le_self_add
  | succ k ih =>
    intro n
    simp only [tries, Prog.run, tryOracle, PMF.bind_map, comp_def, PMF.bind_apply, ← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    simp only [mul_assoc, ENNReal.tsum_mul_left, PMF.uniformOfFintype_apply]
    rw [mul_left_comm, ← ENNReal.tsum_mul_left, tsum_fintype]
    have split : s + #{ω | ¬(attempt ω).isSome} = Fintype.card Ω := by
      rw [hs]; exact_mod_cast card_filter_add_card_filter_not _
    calc _ ≤ (Fintype.card Ω : ENNReal)⁻¹
          * ∑ ω, (s * (n + 1 : ℕ) + if ¬(attempt ω).isSome then (Fintype.card Ω : ENNReal) else 0) := by
          gcongr with ω
          cases attempt ω with
          | none => simpa using ih (n + 1)
          | some a => simp only [Prog.run, point]; simp
      _ = _ := by
          rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul,
            mul_comm (_ : ENNReal) (Fintype.card Ω : ENNReal), ← mul_add, ← mul_assoc,
            ENNReal.inv_mul_cancel hΩ (by simp), one_mul, ← split]
          push_cast; ring

end HashToGroup.Game
