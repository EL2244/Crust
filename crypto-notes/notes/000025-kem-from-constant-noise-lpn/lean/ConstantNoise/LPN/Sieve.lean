import Shared.Probability.Basic
import Shared.Probability.MarkovChain

/-!
# One sample for every bucket

The solver draws samples with uniform first parts `u`. Some first parts are the names of buckets, and a sample that has
such a name overwrites the entry of its bucket. After enough draws every entry has been written, and the entries are
independent.
-/

noncomputable section
namespace ConstantNoise.LPN
open Finset Function
variable {U K V : Type} [Fintype U] [Nonempty U] [DecidableEq U] [Fintype K] [DecidableEq K]
  (name : K → U) (bucketOf : U → K) (rest : U → Law V)

def sieveStep (table : K → V) : Law (K → V) :=
  (unif U).bind fun u => (rest u).map fun v => if name (bucketOf u) = u then update table (bucketOf u) v else table

def sieve (draws : ℕ) (table : K → V) : Law (K → V) := (Law.pure table).steps (sieveStep name bucketOf rest) draws

/-- The law of the table when exactly the buckets in `empty` still have their old entries. -/
def partlyFilled (old : K → V) (empty : Finset K) : Law (K → V) :=
  Law.pi fun i => if i ∈ empty then .pure (old i) else rest (name i)

theorem partlyFilled_step (old : K → V) (empty : Finset K) :
    (partlyFilled name rest old empty).bind (sieveStep name bucketOf rest) =
      (unif U).bind fun u => partlyFilled name rest old (if name (bucketOf u) = u then empty.erase (bucketOf u) else empty) := by
  unfold sieveStep
  rw [Law.bind_comm]
  refine Law.bind_congr _ fun u => ?_
  split_ifs with named
  · refine (Law.pi_update _ _ _).symm.trans (congrArg Law.pi (funext fun i => ?_))
    by_cases h : i = bucketOf u <;> simp [h, named]
  · simp only [Law.map_const]
    exact Law.bind_pure _

variable {name bucketOf}

/-- A bucket stays empty with probability (1 - 1 / |U|)^m. -/
theorem sieve_fills (inverse : ∀ i, bucketOf (name i) = i) (old : K → V) (m : ℕ) :
    Close (Fintype.card K * (1 - 1 / Fintype.card U) ^ m) (sieve name bucketOf rest m old) (Law.pi fun i => rest (name i)) := by
  suffices h : ∀ empty : Finset K, Close (#empty * (1 - 1 / Fintype.card U) ^ m)
      ((partlyFilled name rest old empty).steps (sieveStep name bucketOf rest) m) (Law.pi fun i => rest (name i)) by
    simpa only [sieve, partlyFilled, mem_univ, ite_true, Law.pi_pure, card_univ] using h univ
  induction m with
  | zero =>
    intro empty
    rcases empty.eq_empty_or_nonempty with rfl | h
    · exact .of_eq (by simp [partlyFilled]) (by simp)
    · exact (close_one _ _).mono (by rw [pow_zero, mul_one]; exact_mod_cast h.card_pos)
  | succ m ih =>
    intro empty
    rw [Law.steps_succ', partlyFilled_step, Law.steps_eq_bind, Law.bind_bind,
      ← (unif U).bind_const (Law.pi fun i => rest (name i))]
    simp only [← Law.steps_eq_bind]
    refine (Close.bind_ex _ fun u => ih _).mono (le_of_eq ?_)
    have left (u : U) : (if name (bucketOf u) = u then empty.erase (bucketOf u) else empty) = {i ∈ empty | ¬u = name i} := by
      ext i
      split_ifs with named
      · rw [mem_erase, mem_filter, and_comm]
        exact and_congr_right fun _ => not_congr ⟨fun e => by rw [e, named], fun e => by rw [e, inverse]⟩
      · rw [mem_filter, and_iff_left fun e => named (by rw [e, inverse])]
    simp only [left, Law.ex_mul_const]
    rw [Law.ex_card_filter]
    simp only [Law.pr_not, pr_unif_eq, sum_const, nsmul_eq_mul]
    ring

end ConstantNoise.LPN
