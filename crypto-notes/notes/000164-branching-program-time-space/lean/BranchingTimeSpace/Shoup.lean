import BranchingTimeSpace.Statements
import BranchingTimeSpace.Shoup.Tower
import BranchingTimeSpace.Shoup.Subfield
import BranchingTimeSpace.Shoup.Compositum
import Shared.Complexity.PolyTime.Binary.Nat
import Shared.Complexity.PolyTime.Search.Field

/-!
# Shoup's theorem over `𝔽₂`

The paper cites this theorem to put its function in P, and the lower bound does not depend on it. The plan is Shoup's. For
each prime power `d` in the factorization of `N`:

* `tower` builds a field whose degree is a multiple of `d`, by repeated factoring with Berlekamp's algorithm;
* `subfield` cuts it down to degree exactly `d`;
* `compositum` joins it to the field made from the smaller primes.

Where Shoup uses explicit formulas to get a good exponent, we solve a linear system.
-/

noncomputable section

namespace BranchingTimeSpace.Shoup

open Complexity Polynomial Finset

variable {N : ℕ}

theorem prime_of_ordProj_ne_one {q : ℕ} (ne : ordProj[q] N ≠ 1) : q.Prime := by_contra fun h => ne (Nat.ordProj_of_not_prime N q h)

theorem coprime_ordProj {p q : ℕ} (ne : p ≠ q) : (ordProj[p] N).Coprime (ordProj[q] N) := by
  by_cases hp : ordProj[p] N = 1
  · simp [hp]
  by_cases hq : ordProj[q] N = 1
  · simp [hq]
  exact Nat.coprime_pow_primes _ _ (prime_of_ordProj_ne_one hp) (prime_of_ordProj_ne_one hq) ne

theorem prod_ordProj (hN : N ≠ 0) {n : ℕ} (lt : N < n) : ∏ q ∈ range n, ordProj[q] N = N :=
  (N.factorization.prod_of_support_subset (fun _ hq => mem_range.2 ((Nat.le_of_mem_primeFactors hq).trans_lt lt)) (· ^ ·)
    fun _ _ => pow_zero _).symm.trans (Nat.prod_factorization_pow_eq_self hN)

theorem prod_ordProj_le (hN : N ≠ 0) (n : ℕ) : ∏ q ∈ range n, ordProj[q] N ≤ N :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hN) ⟨_, (prod_ordProj hN (n := n + (N + 1)) (by omega)).symm.trans (prod_range_add ..)⟩

/-- Brings in `ordProj[q] N`, the largest power of the prime `q` that divides `N`, which is 1 if `q` is not prime. -/
def addPrime (N q : ℕ) (f : Poly) : Poly :=
  if ordProj[q] N = 1 then f else compositum f (subfield (tower q (ordProj[q] N)) q (ordProj[q] N))

theorem addPrime_spec {q a : ℕ} {f : Poly} (hf : IrreducibleOfDegree f a) (coprime : a.Coprime (ordProj[q] N)) :
    IrreducibleOfDegree (addPrime N q f) (a * ordProj[q] N) := by
  unfold addPrime
  split_ifs with one
  · rwa [one, mul_one]
  have hq := prime_of_ordProj_ne_one one
  obtain ⟨k, power⟩ := Nat.exists_eq_add_one_of_ne_zero (n := N.factorization q) fun zero => one (by rw [zero, pow_zero])
  obtain ⟨irreducible, dvd⟩ := tower_spec hq (k + 1)
  rw [power] at coprime ⊢
  exact compositum_spec hf (subfield_spec irreducible hq dvd) coprime

/-- The polynomial that the algorithm holds after the primes below `n`. -/
def build (N n : ℕ) : Poly := repeatBelow N (fun q f => addPrime N q f) X n

theorem build_spec (hN : N ≠ 0) (n : ℕ) : IrreducibleOfDegree (build N n) (∏ q ∈ range n, ordProj[q] N) := by
  unfold build
  induction n with
  | zero => exact ⟨irreducible_X, natDegree_X⟩
  | succ n ih =>
    have next := addPrime_spec (N := N) (q := n) ih (Nat.Coprime.prod_left fun q hq => coprime_ordProj (mem_range.1 hq).ne)
    rw [← prod_range_succ fun q => ordProj[q] N] at next
    rwa [repeatBelow, ite_eq_left (next.degree.trans_le (prod_ordProj_le hN _))]

@[polytime] theorem ptime_ordProj {α : Type} {e : α → Complexity.Tree} {N q : α → ℕ} (hN : PTime e N) (hq : PTime e q) :
    PTime e fun a => ordProj[q a] (N a) := by
  have le (N q : ℕ) : ordProj[q] N ≤ N + 1 := by
    obtain rfl | hN := eq_or_ne N 0
    · simp
    · exact Nat.le_succ_of_le (Nat.ordProj_le q hN)
  have count (N q : ℕ) : N.factorization q = if q.Prime then #{k ∈ Ico 1 N | q ^ k ∣ N} else 0 := by
    split_ifs with prime
    exacts [Nat.factorization_eq_card_pow_dvd N prime, Nat.factorization_eq_zero_of_not_prime N prime]
  exact PTime.powNat hq (PTime.congr (by polytime) fun a => count (N a) (q a)) (hN.succ.pbound.of_le fun a => le (N a) (q a))

end Shoup

open Complexity Shoup

theorem findIrreducible : FindIrreducible := by
  refine ⟨fun N i => (build N (N + 1)).coeff i, by polytime, fun N pos => ?_⟩
  obtain ⟨irreducible, degree⟩ := build_spec (N := N) (by omega) (N + 1)
  rw [prod_ordProj (by omega) N.lt_succ_self] at degree
  rwa [← monicWith_coeff (monic_of_ne_zero irreducible.ne_zero) degree] at irreducible

end BranchingTimeSpace
