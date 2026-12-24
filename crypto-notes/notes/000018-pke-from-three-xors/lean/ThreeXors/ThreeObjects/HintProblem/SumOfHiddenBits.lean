import ThreeXors.Background.Probability.SumOfUnpredictableBits
import ThreeXors.ThreeObjects.HintProblem.ReductionsBetweenHintProblems
import ThreeXors.ThreeObjects.InvertingToDistinguishing.CheckingCandidateKeys
import ThreeXors.ThreeObjects.InvertingToDistinguishing.RandomLocalFunctions
import ThreeXors.ThreeObjects.InvertingToDistinguishing.SelectingSamples

/-! # One very hard bit

Lemma 16.4. We start from a hard planted distribution (`Lock`, Definition 16.2), whose whole string of hidden bits no
small circuit finds with probability above 3/4, and make a generalized hint problem in which one bit is very hard to
guess.

1. Some hidden bit, with the index i, is slightly hard to guess (`exists_unpredictable_hidden_bit`).
2. By the XOR lemma, its sum over ν independent copies is very hard to guess.
3. This sum becomes a new hidden bit, which needs two labels of its own.

For the third step every label is cut in half. The first halves remain the labels of the old bits. Public corrections ζ
adjust the second halves of bit i so that, in every copy, those for the values 0 and 1 differ by the same secret string
Δ. After the corrections the selected halves add up to one of two strings that differ by Δ, and the sum of the hidden
bits decides between them. These two strings are the new labels. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace AnyPredicate
open Pke Finset Pke.Keys Pke.LocalGenerators
variable {n m r ν : ℕ}

/-! ## Step 1: a slightly unpredictable bit

`XUnc s ρ v b` says that no circuit of size s that sees the view v has correlation above ρ with the bit b. -/

section Prediction
variable {Ω X : Type} [Finite Ω] [Nonempty Ω] [Bits X] {v : Ω → X} {b : Ω → F2} {s : ℕ}

/-- If every circuit errs with probability at least δ/2, then no correlation exceeds 1 − δ. The extra gate negates a
circuit, which bounds the correlation from below as well. -/
theorem unpredictable_of_frequent_errors {δ : ℝ}
    (errs : ∀ C : X → F2, HasCirc C (s + 1) → δ / 2 ≤ (unif Ω).pr fun ω => C (v ω) ≠ b ω) : XUnc s (1 - δ) v b := by
  intro C hC
  have itself := errs C (hC.mono s.le_succ)
  have negation : δ / 2 ≤ (unif Ω).pr fun ω => ¬C (v ω) ≠ b ω :=
    (errs (fun x => C x + 1) (hC.op (· + ·) ((IsProj.const 1).hasCirc (s := 0)))).trans
      (Law.pr_mono _ fun ω wrong alsoWrong => wrong (F2.add_one_eq_of_ne alsoWrong.symm))
  rw [Law.pr_not] at negation
  rw [Law.ex_sign_add, abs_le]
  constructor <;> linarith

/-- Conversely, a circuit guesses an unpredictable bit hardly more often than a coin does. -/
theorem pr_guess_le_of_unpredictable {ρ : ℝ} (h : XUnc s ρ v b) {C : X → F2} (hC : HasCirc C s) :
    ((unif Ω).pr fun ω => C (v ω) = b ω) ≤ 1 / 2 + ρ / 2 := by
  have correlation := (le_abs_self _).trans (h C hC)
  rw [Law.ex_sign_add, Law.pr_not] at correlation
  linarith

/-- If no circuit finds all n bits of z from the view v with probability above 3/4, then one of the bits is slightly
unpredictable. Otherwise each bit has a circuit that errs with probability below δ/2, and by the union bound these
circuits together find z too often. -/
theorem exists_unpredictable_hidden_bit {z : Ω → V n} {δ : ℝ} (hδ : n * δ < 1 / 2)
    (hidden : ∀ A : X → V n, HasCirc A (n * (s + 1)) → ((unif Ω).pr fun ω => A (v ω) = z ω) ≤ 3 / 4) :
    ∃ i, XUnc s (1 - δ) v fun ω => z ω i := by
  by_contra predictable
  have predictor (i : Fin n) : ∃ C : X → F2, HasCirc C (s + 1) ∧ ((unif Ω).pr fun ω => C (v ω) ≠ z ω i) ≤ δ / 2 := by
    by_contra none
    exact predictable ⟨i, unpredictable_of_frequent_errors fun C hC => le_of_not_ge fun rare => none ⟨C, hC, rare⟩⟩
  choose C hC rare using predictor
  have allRight := hidden (fun x i => C i x) ((HasCirc.pi_const hC).mono (by simp))
  have someWrong := calc
    1 - (unif Ω).pr (fun ω => (fun i => C i (v ω)) = z ω)
      = (unif Ω).pr fun ω => (fun i => C i (v ω)) ≠ z ω := (Law.pr_not ..).symm
    _ ≤ (unif Ω).pr fun ω => ∃ i, C i (v ω) ≠ z ω i := Law.pr_mono _ fun ω => Function.ne_iff.1
    _ ≤ n * (δ / 2) := by simpa only [Fintype.card_fin] using Law.pr_exists_le_card_mul_const _ rare
  linarith

/-! ## Step 2: many copies -/

/-- The size against which the planted distribution has to be hard is at most 2^K. It is that of n predictors, each of
the size that the XOR lemma asks for with M = 2^x and one gate more. -/
theorem xor_lemma_size_le {n x s K τ : ℕ} (hn : n ≤ 2 ^ τ) (hs : s + 1 ≤ 2 ^ (4 * x)) (hK : τ + 6 * x + 15 ≤ K) :
    n * ((2 ^ x) ^ 2 * (s + 1) + 16 * (2 * (2 ^ x) ^ 2 + 3) ^ 3 + 1) ≤ 2 ^ K := by
  have pos : 0 < (2 ^ x) ^ 2 := by positivity
  calc _ ≤ 2 ^ τ * ((2 ^ x) ^ 2 * 2 ^ (4 * x) + 16 * (5 * (2 ^ x) ^ 2) ^ 3 + 2 ^ (6 * x)) := by
        gcongr
        exacts [by omega, Nat.one_le_two_pow]
    _ = 2 ^ (τ + 6 * x) * 2002 := by ring
    _ ≤ 2 ^ (τ + 6 * x + 15) := mul_le_pow_add le_rfl (by norm_num)
    _ ≤ 2 ^ K := Nat.pow_le_pow_right two_pos hK

/-- The correlation θ^ν + ν/M that the XOR lemma leaves is below 2 · 2^-E, for θ = 1 − 1/Q, ν = Q(E + 1) copies and
M = 2^(E + 1 + y). -/
theorem xor_lemma_error_lt {Q E y : ℕ} (Q0 : 0 < Q) (hν : Q * (E + 1) ≤ 2 ^ y) :
    (1 - 1 / (Q : ℝ)) ^ (Q * (E + 1)) + ((Q * (E + 1) : ℕ) : ℝ) / ((2 ^ (E + 1 + y) : ℕ) : ℝ) < 2 * (1 / 2 ^ E) := by
  have nonneg : 0 ≤ 1 - 1 / (Q : ℝ) := by simpa using Q.cast_inv_le_one (α := ℝ)
  calc _ ≤ (1 / 2 : ℝ) ^ (E + 1) + ((2 ^ y : ℕ) : ℝ) / ((2 ^ (E + 1 + y) : ℕ) : ℝ) := by
        rw [pow_mul]
        gcongr ?_ ^ _ + Nat.cast ?_ / _
        exact CellTable.half_pow Q0
    _ = 1 / 2 ^ E := by
        rw [one_div_pow]
        push_cast
        field_simp
        ring
    _ < 2 * (1 / 2 ^ E) := lt_two_mul_self (by positivity)

/-- Steps 1 and 2 together. If circuits of size 2^K find z with probability at most 3/4, then the sum of some bit of z
over ν = 4(n + 1)(E + 1) independent copies has correlation below 2 · 2^-E with every circuit of size s. -/
theorem exists_unpredictable_sum_of_bits {z : Ω → V n} {E y τ K : ℕ}
    (copies : ν = 4 * (n + 1) * (E + 1)) (hν : ν ≤ 2 ^ y) (hn : n ≤ 2 ^ τ)
    (hs : s + 1 ≤ 2 ^ (4 * (E + 1 + y))) (hK : τ + 6 * (E + 1 + y) + 15 ≤ K)
    (hidden : ∀ A : X → V n, HasCirc A (2 ^ K) → ((unif Ω).pr fun ω => A (v ω) = z ω) ≤ 3 / 4) :
    ∃ (i : Fin n) (ρ : ℝ), ρ < 2 * (1 / 2 ^ E) ∧
      XUnc s ρ (fun (ω : Fin ν → Ω) p => v (ω p)) fun ω => ∑ p, z (ω p) i := by
  subst copies
  let δ : ℝ := 1 / (4 * (n + 1) : ℕ)
  have δ_nonneg : 0 ≤ δ := by positivity
  have δ_le_one : δ ≤ 1 := (one_div _).trans_le (Nat.cast_inv_le_one _)
  have δ_small : n * δ < 1 / 2 := by
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) two_pos]
    exact_mod_cast (by omega : n * 2 < 1 * (4 * (n + 1)))
  obtain ⟨i, slightly⟩ := exists_unpredictable_hidden_bit δ_small
    fun A hA => hidden A (hA.mono (xor_lemma_size_le hn hs hK))
  exact ⟨i, _, xor_lemma_error_lt (by omega) hν, x_sum (Nat.two_pow_pos _) (by linarith) (by linarith) slightly _⟩

end Prediction

/-! ## Step 3: labels for the sum

### The new problem -/

/-- The matrix Y of one copy. It has a label for each of the n hidden bits and each of its two values, and a label has
two halves of m bits. -/
abbrev HalvedMatrix (n m : ℕ) : Type := Fin n → F2 → Fin m ⊕ Fin m → F2

/-- The type of the map g of the hard planted distribution, which computes both halves of the n selected labels from a
parameter and the hidden bits. -/
abbrev HalvedLabelMap (r n m : ℕ) : Type := V r × V n → Fin n → Fin m ⊕ Fin m → F2

/-- The indices of the new hidden bits. Bit a of copy p has the index `some (p, a)`, and the sum has the index `none`,
which the paper writes as ∗. -/
abbrev IndexWithSum (ν n : ℕ) : Type := Option (Fin ν × Fin n)

/-- The number of new hidden bits. -/
theorem card_indexWithSum : Fintype.card (IndexWithSum ν n) = ν * n + 1 := by simp

/-- The new parameter. For each of the ν copies it holds the old parameter ρ of r bits and a correction ζ of m bits. -/
abbrev ParameterWithCorrections (ν r m : ℕ) : Type := Fin ν → V r × V m

/-- The new hidden bits: the hidden bits z of all copies, and the sum of their bits with the index i. -/
def hiddenBitsWithSum (i : Fin n) (z : Fin ν → V n) : IndexWithSum ν n → F2 :=
  fun o => o.elim (∑ p, z p i) fun q => z q.1 q.2

/-- The first stage of `labelsWithSumBit`: the old map f, applied to the parameter and the hidden bits of each copy. -/
def selectedLabelsOfCopies (f : HalvedLabelMap r n m) (y : ParameterWithCorrections ν r m × (IndexWithSum ν n → F2)) :
    Fin ν → Fin n → Fin m ⊕ Fin m → F2 := fun p => f ((y.1 p).1, fun a => y.2 (some (p, a)))

/-- The second stage of `labelsWithSumBit`, which is given the selected labels of all copies along with the parameter and
the hidden bits. An old bit keeps the first half of its label. The sum gets the sum of the second halves at bit i, each
with the correction ζ added if that bit is 1. -/
def combineSelectedLabels (i : Fin n)
    (y : (ParameterWithCorrections ν r m × (IndexWithSum ν n → F2)) × (Fin ν → Fin n → Fin m ⊕ Fin m → F2)) :
    IndexWithSum ν n → V m := fun o t =>
  o.elim (∑ p, (y.2 p i (.inr t) + y.1.2 (some (p, i)) * (y.1.1 p).2 t)) fun q => y.2 q.1 q.2 (.inl t)

/-- The map φ of Lemma 16.4, which computes the selected labels of the new problem. The old labels are computed by f,
and the new hidden bit stands for the sum of the bits with the index i. -/
def labelsWithSumBit (f : HalvedLabelMap r n m) (i : Fin n)
    (y : ParameterWithCorrections ν r m × (IndexWithSum ν n → F2)) : IndexWithSum ν n → V m :=
  combineSelectedLabels i (y, selectedLabelsOfCopies f y)

/-- The new labels take ν evaluations of f, and then at most 3ν gates for each of their bits. -/
theorem hasCirc_labelsWithSum {f : HalvedLabelMap r n m} {T : ℕ} (hf : HasCirc f T) (i : Fin n) :
    HasCirc (labelsWithSumBit (ν := ν) f i) (ν * T + (ν * n + 1) * (m * (ν * 3))) := by
  have first : HasCirc (selectedLabelsOfCopies (ν := ν) f) _ := .pi_const fun p => hf.comp_proj (by fun_prop)
  have second (o : IndexWithSum ν n) (t : Fin m) :
      HasCirc (fun y => combineSelectedLabels (r := r) i y o t) (ν * 3) := by
    rcases o with _ | ⟨p, a⟩ <;> simp only [combineSelectedLabels, Option.elim]
    · refine (HasCirc.sum (s := 0 + 1 + 1) univ fun p _ => ?_).mono (by simp)
      exact .op (· + ·) (IsProj.hasCirc (by fun_prop)) (IsProj.op (· * ·) (by fun_prop) (by fun_prop))
    · exact IsProj.hasCirc (by fun_prop)
  exact (first.share (.pi_const fun o => .pi_const (second o))).mono (by simp)

/-! ### The reduction -/

/-- The instances (ρ, Y) of the ν copies, for the parameters d and the hidden bits z. The labels that are not selected
come from U. -/
def instancesOfCopies (f : HalvedLabelMap r n m) (d : Fin ν → V r) (z : Fin ν → V n) (U : Fin ν → HalvedMatrix n m) :
    Fin ν → V r × HalvedMatrix n m :=
  fun p => (d p, plant₂ (f (d p, z p)) (z p) (U p))

/-- The parameter that the reduction makes from the instances w of the copies and its coins Δ. The correction ζ of a
copy is Δ plus the second halves of both labels of its bit i. -/
def combinedParameter (i : Fin n) (Δ : V m) (w : Fin ν → V r × HalvedMatrix n m) : ParameterWithCorrections ν r m :=
  fun p => ((w p).1, fun t => (w p).2 i 0 (.inr t) + (w p).2 i 1 (.inr t) + Δ t)

/-- The matrix that the reduction makes from the instances w of the copies and its coins Δ. The old bits keep the first
halves of their labels. The sum's label for 0 adds up the second halves of the labels for 0 at bit i, and its label for
1 differs from this by Δ. -/
def combinedMatrix (i : Fin n) (Δ : V m) (w : Fin ν → V r × HalvedMatrix n m) : IndexWithSum ν n → F2 → V m
  | some (p, a), b, t => (w p).2 a b (.inl t)
  | none, b, t => ∑ p, (w p).2 i 0 (.inr t) + b * Δ t

/-- The reduction R_Δ, which turns the instances of the copies into one instance of the new problem. -/
def combinedInstance (i : Fin n) (Δ : V m) (w : Fin ν → V r × HalvedMatrix n m) :
    ParameterWithCorrections ν r m × (IndexWithSum ν n → F2 → V m) :=
  (combinedParameter i Δ w, combinedMatrix i Δ w)

/-- The size of the reduction for fixed Δ: two gates for each bit of a correction, and at most ν + 1 for each bit of the
matrix. -/
theorem hasCirc_combinedInstance (i : Fin n) (Δ : V m) :
    HasCirc (combinedInstance (ν := ν) (r := r) i Δ) (ν * (m * 2) + (ν * n + 1) * (2 * (m * (ν + 1)))) := by
  have wire {f : (Fin ν → V r × HalvedMatrix n m) → F2} (hf : IsProj f) : HasCirc f 0 := hf.hasCirc
  have correction (p : Fin ν) (t : Fin m) : HasCirc (fun w => (combinedParameter (r := r) i Δ w p).2 t) (1 + 0 + 1) :=
    .op (· + ·) (IsProj.op (· + ·) (by fun_prop) (by fun_prop)) (wire (.const _))
  have parameter : HasCirc (combinedParameter (ν := ν) (r := r) i Δ) _ :=
    .pi_const fun p => .prodMk (IsProj.hasCirc (s := 0) (by fun_prop)) (.pi_const (correction p))
  have entry (o : IndexWithSum ν n) (b : F2) (t : Fin m) :
      HasCirc (fun w => combinedMatrix (r := r) i Δ w o b t) (ν + 1) := by
    rcases o with _ | ⟨p, a⟩ <;> simp only [combinedMatrix]
    · exact (HasCirc.op (· + ·) (.sum univ fun p _ => wire (by fun_prop)) (wire (.const _))).mono (by simp)
    · exact IsProj.hasCirc (by fun_prop)
  exact (parameter.prodMk (.pi_const fun o => .pi_const fun b => .pi_const (entry o b))).mono (by simp)

/-! ### The reduction outputs an instance -/

section Planted
variable (f : HalvedLabelMap r n m) (i : Fin n) (d : Fin ν → V r) (z : Fin ν → V n) (Δ : V m)
  (U : Fin ν → HalvedMatrix n m)

/-- **The heart of the construction.** Of the two labels that the reduction gives the sum, the one that the sum selects
is the value of `labelsWithSumBit`, and the other differs from it by Δ. -/
theorem combinedMatrix_at_sum (b : F2) :
    combinedMatrix i Δ (instancesOfCopies f d z U) none b =
      labelsWithSumBit f i (combinedParameter i Δ (instancesOfCopies f d z U), hiddenBitsWithSum i z) none +
        (b + ∑ p, z p i) • Δ := by
  funext t
  -- In each copy the half for 0 is the selected half, plus ζ + Δ if the hidden bit is 1.
  have half (p : Fin ν) : (instancesOfCopies f d z U p).2 i 0 (.inr t) =
      f (d p, z p) i (.inr t) + z p i * (combinedParameter i Δ (instancesOfCopies f d z U) p).2 t + z p i * Δ t := by
    simp only [instancesOfCopies, combinedParameter, plant₂]
    rcases F2.eq_zero_or_one (z p i) with h | h <;> simp only [h] <;> grind
  rw [combinedMatrix, sum_congr rfl fun p _ => half p, sum_add_distrib, ← sum_mul, add_assoc, ← add_mul, add_comm _ b]
  rfl

/-- The entries of the reduction's matrix that the new hidden bits select are the labels that `labelsWithSumBit`
computes. -/
theorem combinedMatrix_selected (o : IndexWithSum ν n) :
    combinedMatrix i Δ (instancesOfCopies f d z U) o (hiddenBitsWithSum i z o) =
      labelsWithSumBit f i (combinedParameter i Δ (instancesOfCopies f d z U), hiddenBitsWithSum i z) o := by
  rcases o with _ | ⟨p, a⟩
  · simp [combinedMatrix_at_sum, hiddenBitsWithSum, CharTwo.add_self_eq_zero]
  · exact funext fun t => congrFun (ite_eq_left rfl) _

/-- A change of Δ and of the copies' unselected labels that adds `u o` to the unselected label of each new hidden bit o,
and changes nothing else in the new instance. It adds the same string to Δ and to all second halves, so the corrections
stay as they are. -/
def shiftOfUnselected (u : IndexWithSum ν n → V m) : V m × (Fin ν → HalvedMatrix n m) :=
  (u none, fun p a _ j => j.elim (u (some (p, a))) (u none))

/-- The shift does not change the corrections. It moves Δ and one of the two halves, by the same string. -/
theorem combinedParameter_shift (u : IndexWithSum ν n → V m) :
    combinedParameter i (Δ + u none) (instancesOfCopies f d z (U + (shiftOfUnselected u).2)) =
      combinedParameter i Δ (instancesOfCopies f d z U) := by
  refine funext fun p => Prod.ext rfl (funext fun t => ?_)
  simp only [instancesOfCopies, combinedParameter, plant₂, shiftOfUnselected, ite_apply, Pi.add_apply, Sum.elim_inr]
  rcases F2.eq_zero_or_one (z p i) with h | h <;> simp only [h] <;> grind

/-- The shift adds u to the unselected labels and leaves the selected ones. -/
theorem combinedMatrix_shift (u : IndexWithSum ν n → V m) (o : IndexWithSum ν n) (b : F2) :
    combinedMatrix i (Δ + u none) (instancesOfCopies f d z (U + (shiftOfUnselected u).2)) o b =
      combinedMatrix i Δ (instancesOfCopies f d z U) o b + if b = hiddenBitsWithSum i z o then 0 else u o := by
  rcases o with _ | ⟨p, a⟩
  · rw [combinedMatrix_at_sum, combinedMatrix_at_sum, combinedParameter_shift, smul_add, add_assoc]
    by_cases selected : b = ∑ p, z p i
    · simp [hiddenBitsWithSum, selected, CharTwo.add_self_eq_zero]
    · simp [hiddenBitsWithSum, selected, F2.add_eq_one_iff.2 selected]
  · funext t
    by_cases selected : b = z p a <;>
      simp [combinedMatrix, instancesOfCopies, plant₂, shiftOfUnselected, hiddenBitsWithSum, selected]

/-- For fixed parameters and hidden bits of the copies, the reduction outputs an instance of `labelsWithSumBit` with a
random parameter. Its unselected labels are uniform and independent of the rest, because `shiftOfUnselected` moves them
by any amount and moves nothing else. -/
theorem combinedInstance_planted :
    (law fun k : V m × (Fin ν → HalvedMatrix n m) => combinedInstance i k.1 (instancesOfCopies f d z k.2)) =
      law fun q : (V m × (Fin ν → HalvedMatrix n m)) × (IndexWithSum ν n → F2 → V m) =>
        letI ρ := combinedParameter i q.1.1 (instancesOfCopies f d z q.1.2)
        (ρ, plant₂ (labelsWithSumBit f i (ρ, hiddenBitsWithSum i z)) (hiddenBitsWithSum i z) q.2) := by
  refine (law_plant₂_of_shift (x := hiddenBitsWithSum i z) shiftOfUnselected
    (fun k => combinedParameter_shift f i d z k.1 k.2) fun k => combinedMatrix_shift f i d z k.1 k.2).trans ?_
  simp only [combinedMatrix_selected]

end Planted

/-! ## The conclusion -/

/-- If no small circuit that sees the ν instances has correlation above ρ with the sum of their bits i, then the new
problem is not solved with an advantage above ρ/2. Otherwise the reduction followed by the solver, with the best Δ and
the best coins, would predict that sum. -/
theorem labelsWithSum_not_solved {Ω : Type} [Finite Ω] [Nonempty Ω] (f : HalvedLabelMap r n m) (i : Fin n)
    (c₀ : Ω → V r) (z : Ω → V n) {s Z : ℕ} {ρ η : ℝ}
    (h : XUnc s ρ
      (fun (x : Fin ν → Ω × HalvedMatrix n m) p =>
        ((c₀ (x p).1, plant₂ (f (c₀ (x p).1, z (x p).1)) (z (x p).1) (x p).2) : V r × HalvedMatrix n m))
      fun x => ∑ p, z (x p).1 i)
    (hs : Z + (ν * (0 + m * 2) + (ν * n + 1) * (2 * (m * (ν + 1)))) ≤ s) (lt : ρ < 2 * η) :
    ¬Solved (labelsWithSumBit (ν := ν) f i) none Z η := by
  rintro ⟨Coins, _, _, A, hA, solves⟩
  -- The solver with the coins ω finds the sum, when x draws the copies and k holds Δ and their unselected labels.
  let FindsSum (ω : Coins) (x : Fin ν → Ω) (k : V m × (Fin ν → HalvedMatrix n m)) : Prop :=
    A ω (combinedInstance i k.1 (instancesOfCopies f (c₀ ∘ x) (z ∘ x) k.2)) = ∑ p, z (x p) i
  -- For fixed copies the solver is given an instance, and so it has its advantage.
  have often (x : Fin ν → Ω) : 1 / 2 + η ≤ (unif Coins).ex fun ω => (unif _).pr (FindsSum ω x) := by
    have succeeds := solves_random_instance solves (b := ∑ p, z (x p) i)
      (fun k : V m × _ =>
        (combinedParameter i k.1 (instancesOfCopies f (c₀ ∘ x) (z ∘ x) k.2), hiddenBitsWithSum i (z ∘ x)))
      fun _ => rfl
    rwa [← combinedInstance_planted] at succeeds
  -- For fixed coins and Δ it is a small circuit that sees only the instances of the copies.
  have seldom (ω : Coins) (Δ : V m) :
      ((unif (Fin ν → Ω)).ex fun x => (unif _).pr fun U => FindsSum ω x (Δ, U)) ≤ 1 / 2 + ρ / 2 := by
    rw [← pr_unif_prod fun q => FindsSum ω q.1 (Δ, q.2), ← law_bijective (Equiv.arrowProdEquivProdArrow ..).bijective,
      pr_law]
    exact pr_guess_le_of_unpredictable h (((hA ω).comp (hasCirc_combinedInstance i Δ)).mono (by simpa using hs))
  have := calc 1 / 2 + η
    _ ≤ (unif _).ex fun x => (unif _).ex fun ω => (unif _).pr (FindsSum ω x) := Law.const_le_ex _ often
    _ = (unif _).ex fun ω => (unif _).ex fun Δ => (unif _).ex fun x => (unif _).pr fun U => FindsSum ω x (Δ, U) := by
        simp only [pr_unif_prod, Law.ex_comm (unif (Fin ν → Ω))]
    _ ≤ 1 / 2 + ρ / 2 := Law.ex_le_const _ fun ω => Law.ex_le_const _ (seldom ω)
  linarith

/-- The parameter of a hard planted distribution may be of any type that is written in bits. Numbering these bits makes
it a string. -/
theorem exists_planted_with_string_parameter {T s : ℕ} (h : Lock n (Fin m ⊕ Fin m) T s) :
    ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (r : ℕ) (ρ : Ω → V r) (z : Ω → V n) (f : HalvedLabelMap r n m),
      r ≤ T ∧ HasCirc f T ∧ ∀ A : V r × HalvedMatrix n m → V n, HasCirc A s →
        ((unif (Ω × _)).pr fun ω => A (ρ ω.1, plant₂ (f (ρ ω.1, z ω.1)) (z ω.1) ω.2) = z ω.1) ≤ 3 / 4 := by
  obtain ⟨Ω, D, _, _, _, _, ρ, z, f, short, hf, hidden⟩ := h
  obtain ⟨e⟩ : Nonempty (Idx D ≃ Fin (len D)) := ⟨Finite.equivFin _⟩
  let string (d : D) : V (len D) := fun t => bit (e.symm t) d
  have string_proj : IsProj string := .pi fun t => IsProj.id.bit (e.symm t)
  -- The circuit F for f acts on bits, so it can just as well read them from the string.
  obtain ⟨F, hF, computes⟩ := hf.exists_on_bits
  let input (y : V (len D) × V n) : Idx (D × V n) → F2 := Sum.elim (fun a => y.1 (e a)) fun p => y.2 p.1
  let output (y : Idx (Fin n → Fin m ⊕ Fin m → F2) → F2) (a : Fin n) (j : Fin m ⊕ Fin m) : F2 := y ⟨a, j, ()⟩
  have input_proj : IsProj input := .pi <| by
    rintro (a | p)
    exacts [(IsProj.apply (e a)).comp IsProj.id.fst, (IsProj.apply p.1).comp IsProj.id.snd]
  have output_proj : IsProj output := .pi fun a => .pi fun j => .apply _
  have same (d : D) (x : V n) : output (F (input (string d, x))) = f (d, x) := by
    have reads : input (string d, x) = bits (d, x) := by
      ext (a | p)
      exacts [congr(bit $(e.symm_apply_apply a) d), rfl]
    rw [reads, computes]
    rfl
  refine ⟨Ω, inferInstance, inferInstance, len D, fun ω => string (ρ ω), z, fun y => output (F (input y)), short,
    output_proj.comp_circ (hF.comp_proj input_proj), fun A hA => ?_⟩
  simp only [same]
  exact hidden (fun p => A (string p.1, p.2)) (hA.comp_proj (.prodMk (string_proj.comp IsProj.id.fst) IsProj.id.snd))

/-- A hard generalized hint problem stays hard when its hidden bits and the bits of its parameter are numbered. -/
theorem hard_of_not_solved_on_any_types {R I : Type} [Bits R] [AddCommGroup R] [LinearBits R] [Fintype I] {T E : ℕ}
    {φ : R × (I → F2) → I → V m} {v₀ : I} (hφ : HasCirc φ T) (hR : len R ≤ T) (hI : Fintype.card I ≤ T)
    (hard : ¬Solved φ v₀ (2 ^ E) (1 / 2 ^ E)) : Hard m T E := by
  obtain ⟨string, renames⟩ := exists_isRenaming R
  obtain ⟨index⟩ : Nonempty (Fin (Fintype.card I) ≃ I) := ⟨(Fintype.equivFin I).symm⟩
  obtain ⟨i₀, rfl⟩ := index.surjective v₀
  have input : IsProj fun y : V (len R) × V (Fintype.card I) => (string.symm y.1, fun o => y.2 (index.symm o)) :=
    .prodMk (renames.proj_symm.comp IsProj.id.fst) (by fun_prop)
  have output : IsProj fun (labels : I → V m) v => labels (index v) := by fun_prop
  exact ⟨_, _, _, i₀, hR, hI, output.comp_circ (hφ.comp_proj input),
    fun solved => hard (solved.of_rename renames.proj index (by simp))⟩

/-- A form of **Lemma 16.4.** Find a slightly unpredictable bit, add it up over many copies, and give the sum its
labels. -/
theorem labels_give_hard_bit : LabelsGiveHardBit := by
  refine ⟨50, fun n m T τ E K hn hm hE hT hK planted => ?_⟩
  obtain ⟨Ω, _, _, r, ρ, z, f, hr, hf, hidden⟩ := exists_planted_with_string_parameter planted
  obtain ⟨ν, copies⟩ : ∃ ν, ν = 4 * (n + 1) * (E + 1) := ⟨_, rfl⟩
  -- Every size below is a polynomial in N.
  obtain ⟨N, hN⟩ : ∃ N, N = 4 * 2 ^ τ := ⟨_, rfl⟩
  have pos := Nat.two_pow_pos τ
  obtain ⟨four_le, n_le, m_le, r_le, T_le⟩ : 4 ≤ N ∧ n ≤ N ∧ m ≤ N ∧ r ≤ N ∧ T ≤ N := by omega
  have ν_le : ν ≤ N ^ 2 := calc
    ν = (2 * (n + 1)) * (2 * (E + 1)) := by rw [copies]; ring
    _ ≤ N ^ 2 := sq N ▸ Nat.mul_le_mul (by omega) (by omega)
  -- The sum has to resist a solver of size 2^E that is run after the reduction.
  obtain ⟨i, correlation, small, unpredictable⟩ := exists_unpredictable_sum_of_bits (y := 2 * τ + 4)
    (s := 2 ^ E + (ν * (0 + m * 2) + (ν * n + 1) * (2 * (m * (ν + 1)))))
    copies (ν_le.trans_eq (by rw [hN]; ring)) hn
    (calc _ ≤ N ^ 8 * 2 ^ E := by monomial_bound four_le
      _ = 2 ^ (E + 8 * τ + 16) := by rw [hN]; ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega))
    (by omega) hidden
  have hard := labelsWithSum_not_solved f i ρ z unpredictable le_rfl small
  -- It remains to bound the size of the new map, the length of its parameter and the number of its hidden bits.
  have room : N ^ 25 ≤ 2 ^ (50 * τ + 50) := calc
    N ^ 25 = 2 ^ (25 * τ + 50) := by rw [hN]; ring
    _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
  refine hard_of_not_solved_on_any_types ((hasCirc_labelsWithSum hf i).mono ?_) ?_ ?_ hard <;> grw [← room]
  · monomial_bound four_le
  · simp only [len_fun, len_prod, len_F2, Fintype.card_fin]
    monomial_bound four_le
  · rw [card_indexWithSum]
    monomial_bound four_le

/-! Other papers use these short names. -/

@[reducible] alias XT := HalvedMatrix
@[reducible] alias XI := IndexWithSum
@[reducible] alias XR := ParameterWithCorrections
@[reducible] alias XF := HalvedLabelMap
@[reducible] alias xlPhi := labelsWithSumBit
alias xl_card := card_indexWithSum
alias xl_circPhi := hasCirc_labelsWithSum
alias xl_not := labelsWithSum_not_solved
alias xl_size := xor_lemma_size_le
alias xl_err := xor_lemma_error_lt
alias xorLockSt := labels_give_hard_bit

end AnyPredicate
