import Shared.Cryptography.Efficient
import Shared.Cryptography.Spaces
import SparseSearchToDecision.Tightness.Parity
import SparseSearchToDecision.Tightness.Twins

/-!
# The distinguisher that compares the labels of twins

The planted labels of twins are two independent noisy copies of one parity, so their sum has bias `θ²`. The sum of two
uniform labels has none.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Filter Finset Function

variable {n m k : ℕ} {P : Predicate k} {I : Finset (Fin k)} {θ : ℝ}

/-! ## Its advantage -/

/-- The planted labels of twins have correlation `θ²`. -/
theorem Twins.correlation {a a' : Tuple n k} (twins : Twins I a a') (parity : ActsAsParity P I θ)
    (distinct : Injective a) (distinct' : Injective a') :
    ((unif (Str n)).ex fun x => meanSign (P (x ∘ a)) * meanSign (P (x ∘ a'))) = θ ^ 2 := by
  have each := parity.ex_prod (A := fun c : Bool => bif c then a else a') (Bool.forall_bool.2 ⟨distinct', distinct⟩)
    (by rintro (_ | _) (_ | _) other e outside e' <;> simp [twins e e', twins.symm e e', outside] at other ⊢) univ
  refine Eq.trans (Law.ex_congr _ fun x => ?_) each
  have same_parity : Cube.chi I (x ∘ a) = Cube.chi I (x ∘ a') :=
    Cube.chi_congr fun e mem => congrArg x (twins.agree mem)
  rw [Fintype.prod_bool, Bool.cond_true, Bool.cond_false, same_parity, mul_mul_mul_comm, Cube.chi_mul_self, mul_one]

namespace Tightness

theorem ex_bitSign_add (μ : Fin m → Law F2) {i j : Fin m} (distinct : i ≠ j) :
    ((Law.pi μ).ex fun y => bitSign (y i + y j)) = meanSign (μ i) * meanSign (μ j) := by
  simpa only [prod_pair distinct, bitSign_add, meanSign] using Law.ex_pi_prod_finset μ {i, j} fun _ => bitSign

/-- On a given hypergraph, planting raises the mean sign of the answer by `θ²` if there are twins. -/
theorem planted_sub_uniform (parity : ActsAsParity P I θ) {A : Tuples n m k} (distinct : ∀ i, Injective (A i)) :
    ((unif (Str n)).ex fun x => (Law.pi fun i => P (x ∘ A i)).ex fun y => bitSign (compareTwins I (A, y))) -
      ((unif (Str m)).ex fun y => bitSign (compareTwins I (A, y))) = θ ^ 2 * ind (HasTwins I A) := by
  simp only [compareTwins]
  cases found : firstTwins I A with
  | none =>
    have no_twins : ¬HasTwins I A := by simpa [firstTwins, HasTwins] using found
    simp [no_twins]
  | some p =>
    obtain ⟨two, twins⟩ : p.1 ≠ p.2 ∧ Twins I (A p.1) (A p.2) := by simpa using List.find?_some found
    rw [ind_pos ⟨p.1, p.2, two, twins⟩, unif_fun (Fin m)]
    simp only [Option.elim_some, ex_bitSign_add _ two, twins.correlation parity (distinct _) (distinct _),
      meanSign_unif]
    ring

/-- The advantage is `θ² / 2` times the chance of twins. -/
theorem labelAdvantage_compareTwins [NeZero n] (parity : ActsAsParity P I θ) (large : 2 * k ^ 2 ≤ n) :
    labelAdvantage (distinctTuples n m k) P (deterministic (compareTwins I)) =
      θ ^ 2 / 2 * (distinctTuples n m k).pr (HasTwins I) := by
  set A := distinctTuples n m k
  have signs : meanSign ((planted A P).bind (deterministic (compareTwins I))) -
      meanSign ((A.prod (unif (Str m))).bind (deterministic (compareTwins I))) = θ ^ 2 * A.pr (HasTwins I) := by
    have average := A.ex_congr_support fun G possible =>
      planted_sub_uniform parity (injective_of_possible large possible)
    rwa [Law.ex_sub, Law.ex_const_mul] at average
  rw [meanSign_eq, meanSign_eq] at signs
  rw [labelAdvantage, advantage, abs_of_nonpos]
  · linarith
  · linarith [mul_nonneg (sq_nonneg θ) (A.pr_nonneg (HasTwins I))]

/-! ## Its running time -/

theorem efficient_compareTwins (I : Finset (Fin k)) :
    Efficient fun (p : ℕ × ℕ) (seen : Samples p.1 p.2 k) => compareTwins I seen := by
  unfold compareTwins firstTwins Twins
  efficient

/-- The number of samples need not be computable from `n`, since it can be read off the input. -/
theorem efficient_compareTwins_of_length (I : Finset (Fin k)) (m : ℕ → ℕ) :
    Efficient fun n (seen : Samples n (m n) k) => compareTwins I seen := by
  have labels : PTime (ext enc fun n => Samples n (m n) k) fun p => p.2.2 := by ptime
  have length : PTime (ext enc fun n => Samples n (m n) k) fun p => m p.1 := .of_listed_fin labels.listed
  exact efficient_iff.2 ((efficient_compareTwins I).call (n := fun p : Σ n, Samples n (m n) k => (p.1, m p.1))
    (x := fun p => p.2) (PTime.self.weaken.pair length) .var)

theorem polySize_compareTwins (I : Finset (Fin k)) {m : ℕ → ℕ} (few : Shared.PolyBounded m) :
    PolySize fun n (seen : Samples n (m n) k) => compareTwins I seen :=
  .of_advice m (pbound_of_polyBounded few).size_enc_nat fun e hn hm =>
    ⟨(efficient_compareTwins I).call (n := fun p : Σ n, Samples n (m n) k => (p.1, m p.1)) (x := fun p => p.2)
      (by ptime) .var, by ptime, by ptime⟩

end Tightness
end SparseSearchToDecision
