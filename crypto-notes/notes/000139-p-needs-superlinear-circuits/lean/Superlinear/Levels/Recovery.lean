import Superlinear.Oracles.Runs

/-! # From signs to words (Lemma 18.7, Steps 2 and 3)

Let `move` be an additive map on strings; later it will permute a list of words. Suppose that we can compute
`Ψ(Y, Z)`, the sign of the inner product of `move Y` and `Z` times an amplitude `u(Y, Z)`. The amplitude is close to a
constant `c`, but only on average over `Y` and `Z`.

Step 2 reaches a given `X`, however untypical, by averaging the product of the values at `Y` and at `X + Y`. As a
function of `Z`, the result is nearly `c²` times the character of `move X`. Step 3 squares its Fourier transform, which
leaves nearly a point mass of weight `c⁴` at `move X`. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
variable {V : Type} [Strings V] [Fintype V] {c ε δ K : ℝ}

/-- **Step 3.** A character with a nearly constant amplitude has almost all its Fourier weight at one point. -/
theorem fourier_weight_close (goal : V) (small : |c| ≤ 1) (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1) {amplitude : V → ℝ}
    (close : (unif V).ex (fun Z => (amplitude Z - c) ^ 2) ≤ ε ^ 2) :
    ∑ y, |coefficient (fun Z => character goal Z * amplitude Z) y ^ 2 - c ^ 2 * 𝟙[y = goal]| ≤ 3 * ε := by
  -- The transform is a point mass plus a rest, whose squares have a small sum by Parseval's identity.
  let rest := coefficient fun Z => character goal Z * (amplitude Z - c)
  have split (y : V) : coefficient (fun Z => character goal Z * amplitude Z) y = c * 𝟙[y = goal] + rest y := by
    simp only [rest, coefficient, ← ex_character_mul, ← Law.ex_const_mul, ← Law.ex_add]
    exact Law.ex_congr _ fun Z => by ring
  have energy : ∑ y, rest y ^ 2 ≤ ε ^ 2 := by
    simpa only [rest, parseval, mul_pow, sq (character _ _), character_mul_self, one_mul] using close
  -- Squaring gives a cross term at the goal, and nowhere else.
  have atGoal : |rest goal| ≤ ε :=
    abs_le_of_sq_le_sq ((single_le_sum (fun y _ => sq_nonneg (rest y)) (mem_univ goal)).trans energy) ε0
  have cross : |c * rest goal| ≤ ε := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) small).trans atGoal
  have each (y : V) :
      |(c * 𝟙[y = goal] + rest y) ^ 2 - c ^ 2 * 𝟙[y = goal]| ≤ 𝟙[y = goal] * (2 * ε) + rest y ^ 2 := by
    by_cases hit : y = goal
    · rw [ind_pos hit, hit, abs_le]
      constructor <;> linarith [(abs_le.1 cross).1, (abs_le.1 cross).2, sq_nonneg (rest goal)]
    · rw [ind_neg hit, abs_le]
      constructor <;> linarith [sq_nonneg (rest y)]
  simp only [split]
  refine (sum_le_sum fun y _ => each y).trans ?_
  rw [sum_add_distrib, sum_ind_eq goal fun _ => 2 * ε]
  linarith [mul_le_mul_of_nonneg_left ε1 ε0]

variable [AddCommGroup V]

/-- **Step 2.** If the amplitude `u` is within `δ` of `c` in the mean square and never exceeds `K`, then its
autocorrelation is within `2 K δ` of `c²`, at every shift `X`. -/
theorem autocorrelation_close {u : V → V → ℝ} (bounded : ∀ Y Z, |u Y Z| ≤ K) (small : |c| ≤ K)
    (close : (unif V).ex (fun Y => (unif V).ex fun Z => (u Y Z - c) ^ 2) ≤ δ ^ 2) (X : V) :
    (unif V).ex (fun Z => ((unif V).ex (fun Y => u Y Z * u (X + Y) Z) - c ^ 2) ^ 2) ≤ (2 * K * δ) ^ 2 := by
  have square {a : ℝ} (h : |a| ≤ K) : a ^ 2 ≤ K ^ 2 := sq_abs a ▸ pow_le_pow_left₀ (abs_nonneg a) h 2
  -- Write `a b - c²` as `(a - c) b + c (b - c)`.
  have product (a b : ℝ) (hb : |b| ≤ K) : (a * b - c ^ 2) ^ 2 ≤ 2 * K ^ 2 * (a - c) ^ 2 + 2 * K ^ 2 * (b - c) ^ 2 := by
    linarith [sq_nonneg ((a - c) * b - c * (b - c)), mul_le_mul_of_nonneg_right (square hb) (sq_nonneg (a - c)),
      mul_le_mul_of_nonneg_right (square small) (sq_nonneg (b - c))]
  -- Both `Y` and `X + Y` are uniform.
  have each (Z : V) : ((unif V).ex (fun Y => u Y Z * u (X + Y) Z) - c ^ 2) ^ 2 ≤
      4 * K ^ 2 * (unif V).ex fun Y => (u Y Z - c) ^ 2 := by
    have jensen := (Law.ex_sq_le _ _).trans ((unif V).ex_mono fun Y => product (u Y Z) _ (bounded (X + Y) Z))
    rw [Law.ex_sub, Law.ex_const, Law.ex_add, Law.ex_const_mul, Law.ex_const_mul,
      ex_unif_comp (law_add_left X) fun Y => (u Y Z - c) ^ 2] at jensen
    linarith
  refine (Law.ex_mono _ each).trans ?_
  rw [Law.ex_const_mul, Law.ex_comm]
  linarith [mul_le_mul_of_nonneg_left close (sq_nonneg K)]

/-- The kernel that the two steps make from `Ψ`: the weight of the output `y` on the input `X`. -/
def recovered (Ψ : V → V → ℝ) (X y : V) : ℝ := coefficient (fun Z => (unif V).ex fun Y => Ψ Y Z * Ψ (X + Y) Z) y ^ 2

variable [LinearBits V]

/-- It takes four runs of `Ψ`, which may have a further input in `α`. -/
theorem Runs.recovered {O : Oracle} {α : Type} [Strings α] {Ψ : α → V → V → ℝ} {N cost : ℕ}
    (runs : Runs O N (fun (x : α × V × V) (_ : Unit) => Ψ x.1 x.2.1 x.2.2) cost) :
    Runs O N (fun x : α × V => recovered (Ψ x.1) x.2) (4 * cost + 25 * len V + 8) := by
  -- Here `z` is `(((x, X), Z), Y)`.
  have atY := runs.pre (s := 0) fun z : ((α × V) × V) × V => (z.1.1.1, z.2, z.1.2)
  have atSum := runs.pre (s := len V) fun z : ((α × V) × V) × V => (z.1.1.1, z.1.1.2 + z.2, z.1.2)
  exact (atY.mul atSum).average.fourier.le (by omega)

/-- **Steps 2 and 3.** On every input `X`, the kernel is close to the single output `move X` with the weight `c⁴`. -/
theorem recovered_close {move : V → V} (additive : ∀ X Y, move (X + Y) = move X + move Y) {u : V → V → ℝ}
    (bounded : ∀ Y Z, |u Y Z| ≤ K) (close : (unif V).ex (fun Y => (unif V).ex fun Z => (u Y Z - c) ^ 2) ≤ δ ^ 2)
    (small : |c| ≤ 1) (K1 : 1 ≤ K) (δ0 : 0 ≤ δ) (accurate : 2 * K * δ ≤ 1) (X : V) :
    ∑ y, |recovered (fun Y Z => character (move Y) Z * u Y Z) X y - c ^ 4 * 𝟙[y = move X]| ≤ 3 * (2 * K * δ) := by
  have signs (Y Z : V) : character (move Y) Z * u Y Z * (character (move (X + Y)) Z * u (X + Y) Z) =
      character (move X) Z * (u Y Z * u (X + Y) Z) := by
    rw [additive, add_character]
    linear_combination character (move X) Z * (u Y Z * u (X + Y) Z) * character_mul_self (move Y) Z
  have squareSmall : |c ^ 2| ≤ 1 := (abs_pow c 2).trans_le (pow_le_one₀ (abs_nonneg c) small)
  simp only [recovered, signs, Law.ex_const_mul]
  rw [show c ^ 4 = (c ^ 2) ^ 2 by ring]
  exact fourier_weight_close (move X) squareSmall (mul_nonneg (by linarith) δ0) accurate
    (autocorrelation_close bounded (small.trans K1) close X)

end Superlinear.Recursion
