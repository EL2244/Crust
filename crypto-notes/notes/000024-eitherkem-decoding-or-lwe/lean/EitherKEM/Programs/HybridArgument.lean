import EitherKEM.Circuits.Residues
import EitherKEM.Programs.SolverPrograms
import OneInstance.Main
import Shared.LinearAlgebra.Estimates
/-!
# Making the syndromes uniform (Lemma 11.4)

This is the only place where LWE has to be hard. The assumption about programs covers the class of solvers, whose costs
add, so the hybrid argument of the companion paper (note 000059) applies.
-/
noncomputable section
namespace EitherKEM
open Classical Sum ShannonKEM.KEM
open ShannonKEM (Bits)
open Complexity (binDigit bits)
open OneInstance (ℓB Zq)
variable {L : Level} {W : ℕ} {classical : Prop}

/-- An instance, as a program receives it. -/
def Level.instanceBits (L : Level) (x : OneInstance.System Zq (Fin L.lwe.r₀) (Fin L.lwe.n₀)) : Bits L.LWEInstance :=
  pack ((fun (i, j) => x.1 i j) ⧺ x.2)

/-- `pack` writes out the shared library's bits of each residue. -/
theorem exists_digit (j : Complexity.Idx Zq) : ∃ b : Fin 13, ∀ x : Zq, binDigit x.val b = bits x j :=
  ⟨Fin.cast (show Nat.clog 2 8191 = 13 by decide +kernel) j, fun x => (bit_residue j x).symm⟩

/-- A program without quantum gates gains nothing from its random function. -/
theorem Level.LWEIsHard.no_gates (hard : L.LWEIsHard W) (M : QuantumProgram randomFunction L.LWEInstance L.LWESecret)
    (cheap : M.classicalCost ≤ W) (noGates : M.gates = 0) :
    L.lweSuccess (fun x s => (unif (Bits (Fin (3 * 1088)) → Bits (Fin 1088))).ex fun R => M.prob (fun _ => R) x s)
      < 1 / 2 := by
  obtain ⟨E, cost, deterministic⟩ := exists_classical_of_quantum M noGates
  obtain ⟨Coins, μ, programs, costs, same⟩ := exists_random_program E
  obtain ⟨best, good⟩ := μ.exists_ex_le fun r => L.lweSuccess fun x s => if (programs r).eval x = s then 1 else 0
  refine lt_of_eq_of_lt ?_ (good.trans_lt (hard _ ((costs best).trans (cost.trans cheap))))
  refine Eq.trans (Law.ex_congr _ fun ((A, b), s) => ?_) (Law.ex_comm ..)
  refine Eq.trans (Law.ex_congr _ fun R => ?_) (same _ fun y => if y = pack s then 1 else 0)
  rw [deterministic]
  congr

/-- The assumption about programs covers the class of solvers. -/
theorem hard_for_solvers (rows : 0 < L.lwe.r₀) (room : W < 2 ^ 600)
    (hard : L.LWEIsQuantumHard (W + 2) ∨ (classical ∧ L.LWEIsHard (W + 2))) : L.lwe.Hard (solvers classical) W := by
  intro S (solver : Solver classical S W)
  have : Nonempty L.LWEInstance := ⟨(inr ⟨0, rows⟩, 0)⟩
  obtain ⟨M, cheap, noGates, better⟩ := solver.exists_program room (read := L.instanceBits)
    (fun
      | inl ⟨i, k, j⟩ => (exists_digit j).elim fun b same => ⟨(inl (i, k), b), fun _ => same _⟩
      | inr ⟨i, j⟩ => (exists_digit j).elim fun b same => ⟨(inr i, b), fun _ => same _⟩)
    (isProj_pack .id) L.lwe.lwe.planted
  obtain hard | ⟨h, hard⟩ := hard
  exacts [better.trans_lt (hard M cheap), better.trans_lt (hard.no_gates M (Nat.le_of_add_right_le cheap) (noGates h))]

/-- **Lemma 11.4.** Let each event `F c` have probability at most `p` when the key and the challenge `c` are uniform,
and let the tests cost a little less than `Trun`. This bounds the probability of the union in the real experiment. -/
theorem hybrid_argument (listed : L ∈ levels) (positive : 0 < W) (small : W ≤ L.lwe.Wmax)
    (hard : L.LWEIsQuantumHard W ∨ (classical ∧ L.LWEIsHard W))
    {J T Trun : ℕ} {O : Type} (X : L.lwe.Experiment J O) (F : Fin J → O → Prop) {p : ℝ}
    (rare : ∀ c, (L.lwe.uniformAt X c).pr (F c) ≤ p)
    (keyTests : ∀ i, Solver classical (L.lwe.keyTest X (fun o => ∃ c, F c o) i) T)
    (challengeTests : ∀ c j, Solver classical (L.lwe.challengeTest X (F c) c j) T) (cheap : T + 2 ^ 50 ≤ Trun) :
    √((L.lwe.real X).pr fun o => ∃ c, F c o) ≤ √(L.lwe.ρ ^ L.lwe.ℓ * J * p) + √(L.Φ J * Trun / W) := by
  obtain ⟨mem, loss, rows, vectors, overhead, limit⟩ : L.lwe ∈ OneInstance.sets ∧ 1 ≤ L.lwe.Λ ∧ 0 < L.lwe.r₀ ∧
      1 ≤ L.ℓA ∧ L.lwe.G ≤ 2 ^ 49 ∧ L.lwe.Wmax < 2 ^ 600 := by
    simp only [levels, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl <;> exact ⟨by simp [OneInstance.sets, level1, level3, level5],
      Real.one_le_rpow one_le_two (by norm_num), by decide +kernel⟩
  have ties : 1 ≤ L.lwe.ρ ^ L.lwe.ℓ := one_le_pow₀ L.lwe.one_le_ρ
  have steps : 1 ≤ L.ℓA + ℓB * √J :=
    le_add_of_le_of_nonneg (Nat.one_le_cast.2 vectors) (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  have hW : (0 : ℝ) < W := by exact_mod_cast positive
  obtain slow | fast := le_total W Trun
  · -- If one run costs more than `W`, the bound is at least 1.
    refine le_add_of_nonneg_of_le (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt ((Law.pr_le_one _ _).trans ?_))
    rw [mul_div_assoc]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le ties (one_le_pow₀ steps)) loss) ((one_le_div hW).2 (by exact_mod_cast slow))
  have room := small.trans_lt limit
  obtain ⟨V, rfl⟩ : ∃ V, W = V + 2 := ⟨W - 2, by clear room limit; omega⟩
  replace hard := hard_for_solvers rows ((Nat.le_add_right _ _).trans_lt room) hard
  clear room limit
  have ratio : (T + L.lwe.G : ℝ) / V ≤ Trun / (V + 2 : ℕ) := by
    have longer := Nat.mul_le_mul_right V (show T + L.lwe.G + 2 ≤ Trun by omega)
    rw [div_le_div_iff₀ (by exact_mod_cast show 0 < V by omega) hW]
    exact_mod_cast show (T + L.lwe.G) * (V + 2) ≤ Trun * V by rw [Nat.add_mul] at longer; rw [Nat.mul_add]; omega
  refine ((OneInstance.any_algorithms _ (solvers_costsAdd classical)).2.2 _ mem V (by omega) (by omega) hard J O X F p T
    rare keyTests challengeTests).trans ?_
  calc _ ≤ √L.lwe.ρ ^ L.lwe.ℓ * (√(J * p) + (L.ℓA + ℓB * √J) * √(L.lwe.Λ * (Trun / (V + 2 : ℕ)))) := by
        rw [mul_div_assoc]
        gcongr _ * (_ + _ * √(_ * ?_))
    _ = _ := by
      rw [Level.Φ, mul_div_assoc, mul_assoc, mul_assoc, mul_assoc, Real.sqrt_mul (zero_le_one.trans ties),
        Real.sqrt_mul (zero_le_one.trans ties), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (zero_le_one.trans steps),
        Real.sqrt_pow L.lwe.ρ_nonneg, mul_add]

end EitherKEM
