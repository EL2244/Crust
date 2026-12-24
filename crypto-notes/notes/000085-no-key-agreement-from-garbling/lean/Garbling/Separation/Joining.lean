import Garbling.Separation.FixedTable
import Garbling.Separation.Security

/-!
# The reduction and Eve together are one adversary

At the security parameter `κ` the reduction can afford to call Eve only at parameters up to a polynomial in `κ`. So the
two together have polynomial cost, and advice of polynomial length: that of the reduction, and Eve's for each of these
parameters.
-/

noncomputable section
namespace Garbling.Separation
open Cryptography Classical Filter Shared

/-- Read a string as a list of numbers in unary, followed by another string. -/
def unpack : List Bool → List ℕ × List Bool
  | [] | [true] => ([], [])
  | false :: s => ([], s)
  | true :: false :: s => (0 :: (unpack s).1, (unpack s).2)
  | true :: true :: s => ((unpack s).1.modifyHead (· + 1), (unpack s).2)

theorem length_unpack_le (s : List Bool) : (unpack s).2.length ≤ s.length := by
  fun_induction unpack s <;> simp only [List.length_cons, List.length_nil] <;> omega

theorem exists_packed {numbers : List ℕ} {b : ℕ} (small : ∀ j ∈ numbers, j ≤ b) (s : List Bool) :
    ∃ packed, unpack packed = (numbers, s) ∧ packed.length ≤ numbers.length * (2 * b + 2) + s.length + 1 := by
  induction numbers with
  | nil => exact ⟨false :: s, by rw [unpack], by simp⟩
  | cons j numbers ih =>
    obtain ⟨t, read, short⟩ := ih fun j mem => small j (List.mem_cons_of_mem _ mem)
    have write (j : ℕ) : ∃ packed, unpack packed = (j :: numbers, s) ∧ packed.length = 2 * j + 2 + t.length := by
      induction j with
      | zero => exact ⟨true :: false :: t, by rw [unpack, read], by simp only [List.length_cons]; omega⟩
      | succ j ih =>
        obtain ⟨u, read, length⟩ := ih
        exact ⟨true :: true :: u, by rw [unpack, read]; rfl, by simp only [List.length_cons]; omega⟩
    have := small j List.mem_cons_self
    exact (write j).imp fun _ h => ⟨h.1, by rw [List.length_cons, Nat.succ_mul]; omega⟩

variable {L : Language lengths} {blind : Bool} {H : Table} {α : Type} {n : ℕ}

namespace AdvisedEve
variable (eve : AdvisedEve) {alg : QueryAlg (Call ⊕ ℕ × List (List Bool)) (List Bool) α}

/-- How the oracle serves the two kinds of call that a reduction makes. -/
def serve (advice : ℕ → ℕ) : Call ⊕ ℕ × List (List Bool) → QueryAlg EveQuery Answer (List Bool)
  | .inl call => asEve (Separation.algorithm call)
  | .inr (κ, tr) => eve.algorithm κ (advice κ) tr

theorem serve_cost (h : alg.CostsAtMost (Sum.elim (Call.wires lengths) Prod.fst) n) (advice : ℕ → ℕ) :
    (alg.subst (eve.serve advice)).CostsAtMost EveQuery.length ((8 + (n + 2) ^ eve.degree) * n) := by
  refine costsAtMost_subst h ?_
  rintro (call | ⟨κ, tr⟩) affordable
  · exact (asEve_cost (algorithm_cost call)).mono (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  · exact (eve.cost κ _ tr).mono (Nat.mul_le_mul_right _
      ((Nat.pow_le_pow_left (Nat.add_le_add_right affordable 2) _).trans (Nat.le_add_left _ _)))

/-- Eve's advice matters only at the parameters that the reduction can afford. -/
theorem run_serve (h : alg.CostsAtMost (Sum.elim (Call.wires lengths) Prod.fst) n) {advice advice' : ℕ → ℕ}
    (agree : ∀ κ ≤ n, advice' κ = advice κ) :
    (alg.subst (eve.serve advice')).run (eveOracle (format L) H) =
      alg.run (Sum.elim (ofTable L H) (Function.uncurry (eve.run (eveOracle (format L) H) advice))) := by
  rw [QueryAlg.run_subst]
  refine QueryAlg.run_congr ?_
  rintro (call | ⟨κ, tr⟩) asked
  · exact run_asEve _ _ _
  · rw [serve, agree κ ((Within.asked h _).cost_le asked)]; rfl

end AdvisedEve

variable (X : Construction (withGarbling L blind)) (eve : AdvisedEve)

/-- The reduction, with its calls served by the oracle and by Eve. -/
def joined : Adversary (withGarbling L blind) where
  algorithm game advice challenge :=
    (X.reduction game (unpack advice).2 challenge).map (QueryAlg.subst (eve.serve ((unpack advice).1.getD · 0)))
  cost := by
    obtain ⟨d, le⟩ := (polyBounded_iff_le_pow (f := fun m =>
      (8 + ((m + 2) ^ X.degree + 2) ^ eve.degree) * (m + 2) ^ X.degree)).1 (by fun_prop)
    refine ⟨d, fun game advice challenge _ mem => ?_⟩
    obtain ⟨alg, possible, rfl⟩ := Law.mem_support_map.1 mem
    refine (eve.serve_cost ((X.reduction_cost _ _ _ alg possible).mono ?_) _).mono (le _)
    exact Nat.pow_le_pow_left (by have := length_unpack_le advice; omega) _

/-- If the reduction breaks `P_H` with Eve's help, then so does the joined adversary. -/
theorem brokenBy_joined {advice : ℕ → ℕ} (short : PolyBounded advice)
    (broken : (withGarbling L blind).BrokenBy (ofTable L H) fun game own challenge =>
      (X.reduction game own challenge).map
        (·.run (Sum.elim (ofTable L H) (Function.uncurry (eve.run (eveOracle (format L) H) advice))))) :
    (withGarbling L blind).BrokenBy (ofTable L H) ((joined X eve).run (eveOracle (format L) H)) := by
  obtain ⟨c, often⟩ := broken
  obtain ⟨bound, bound_poly, mono, le⟩ := short.exists_monotone
  -- The reduction calls Eve at parameters up to `reach κ`, and all the advice fits into `κ ^ c'` bits.
  obtain ⟨reach, reach_poly, reach_eq⟩ : ∃ reach, PolyBounded reach ∧ ∀ κ, reach κ = (κ ^ c + 2) ^ X.degree :=
    ⟨_, by fun_prop, fun _ => rfl⟩
  obtain ⟨c', fits⟩ := (polyBounded_iff_eventually (f := fun κ =>
    (reach κ + 1) * (2 * bound (reach κ) + 2) + κ ^ c + 1)).1 (by fun_prop)
  refine ⟨c', (often.and_eventually (fits.and (eventually_gt_atTop 0))).mono ?_⟩
  rintro κ ⟨⟨game, own, parameter, size, wins⟩, fits, pos⟩
  obtain ⟨packed, read, length⟩ := exists_packed (numbers := (List.range (reach κ + 1)).map advice)
    (List.forall_mem_map.2 fun i mem => (le i).trans (mono (Nat.le_of_lt_succ (List.mem_range.1 mem)))) own
  rw [List.length_map, List.length_range] at length
  have weaker : 1 / (κ : ℝ) ^ c' ≤ 1 / (κ : ℝ) ^ c :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : κ ^ c ≤ κ ^ c'))
  refine ⟨game, packed, parameter, by omega, weaker.trans (wins.trans_eq ?_)⟩
  refine congrArg ((withGarbling L blind).advantage _ · game) (funext fun challenge => Eq.symm ?_)
  simp only [Adversary.run, joined, read]
  refine (Law.map_map ..).trans (Law.map_congr_support _ fun alg mem => ?_)
  refine eve.run_serve (n := reach κ) ((X.reduction_cost _ _ _ alg mem).mono ?_) fun i le => ?_
  · rw [reach_eq]; exact Nat.pow_le_pow_left (by omega) _
  · simp [Nat.lt_succ_of_le le]

end Garbling.Separation
