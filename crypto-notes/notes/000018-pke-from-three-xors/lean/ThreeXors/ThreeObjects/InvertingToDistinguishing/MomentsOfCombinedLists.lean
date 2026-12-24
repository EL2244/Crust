import ThreeXors.Background.Library
import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey
import Foundations.Circuit.OnBits
import Foundations.Prob.Pairwise

/-! # Two moments (Step 1 of Lemma 15.14)

Let F be a sign on c-tuples with mean at least ε; in the XOR lemma it tells whether the sum of c outputs is predicted
correctly. There are too few samples to estimate a mean of F from independent tuples. Instead, c lists of M samples are
combined in all M^c ways, with one summand i₀ and a set J of further summands held fixed (`combinedAverage`).

The combinations are far from independent, but every moment that we need is a sum of values N(K): the mean of
F(b') F(b'') over two random tuples that are equal on K and independent elsewhere (`overlapCorrelation`). If J maximizes
N(J)/M^|J|, then combinations that overlap in more summands are too rare to matter, and the second moment is small
(`two_moments_of_lists`).

A set of summands is given by its indicator `Fin c → F2`. The paper writes r for M. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace Prediction
open Pke Finset Classical

variable {X : Type} {c M : ℕ}

/-! ## Tuples made from the draws -/

/-- The tuple that agrees with `b` on the set `J` and with `b'` elsewhere. -/
def agreeingTuple (J : Fin c → F2) (b b' : Fin c → X) : Fin c → X := fun i => if J i = 1 then b i else b' i

/-- The tuple p(a, ι) of Section 15.4, with `j` for ι. It has `a` at `i₀`, the entries of `b` on the rest of `J`, and
entry `j i` of the list `y i` at every other i. This is `queryTuple` with its coins written out. -/
def combinedTuple (J : Fin c → F2) (i₀ : Fin c) (b : Fin c → X) (a : X) (y : Fin c → Fin M → X) (j : Fin c → Fin M) :
    Fin c → X :=
  fun i => if i = i₀ then a else if J i = 1 then b i else y i (j i)

/-- The paper's w(y, b, a): the average of `F` over all M^c combinations of the lists `y`. -/
def combinedAverage (F : (Fin c → X) → ℝ) (J : Fin c → F2) (i₀ : Fin c) (y : Fin c → Fin M → X) (b : Fin c → X)
    (a : X) : ℝ :=
  ((M : ℝ) ^ c)⁻¹ * ∑ j, F (combinedTuple J i₀ b a y j)

/-- The set of summands in which the combinations `j` and `j'` use the same draw: `i₀`, those in `J`, and those for
which both pick the same entry of the list. The paper calls it J'. -/
def sharedSummands (J : Fin c → F2) (i₀ : Fin c) (j j' : Fin c → Fin M) : Fin c → F2 :=
  fun i => if i = i₀ ∨ J i = 1 ∨ j i = j' i then 1 else 0

/-- A name for each independent draw in the moments. To see which draws two tuples share, we build the same tuples from
the names. -/
inductive DrawIndex (c M : ℕ)
  /-- Entry j of the list y_i. -/
  | listed (i : Fin c) (j : Fin M)
  /-- The fixed hyperedge b_i. -/
  | fixed (i : Fin c)
  /-- The hyperedge a, whose output is to be predicted. -/
  | target
  /-- An entry of a fresh tuple, over which a conditional mean is taken. -/
  | fresh (i : Fin c)
  /-- An entry of a second such tuple. -/
  | fresh' (i : Fin c)
  deriving Fintype

theorem comp_agreeingTuple {β : Type} (g : β → X) (J : Fin c → F2) (b b' : Fin c → β) :
    g ∘ agreeingTuple J b b' = agreeingTuple J (fun i => g (b i)) fun i => g (b' i) :=
  funext fun _ => apply_ite g ..

theorem comp_combinedTuple {β : Type} (g : β → X) (J : Fin c → F2) (i₀ : Fin c) (b : Fin c → β) (a : β)
    (y : Fin c → Fin M → β) (j : Fin c → Fin M) :
    g ∘ combinedTuple J i₀ b a y j = combinedTuple J i₀ (fun i => g (b i)) (g a) (fun i j => g (y i j)) j :=
  funext fun _ => by simp only [Function.comp, combinedTuple, apply_ite g]

/-- The values of all the draws, as one family. -/
def allDraws (y : Fin c → Fin M → X) (b : Fin c → X) (a : X) (b' b'' : Fin c → X) : DrawIndex c M → X
  | .listed i j => y i j
  | .fixed i => b i
  | .target => a
  | .fresh i => b' i
  | .fresh' i => b'' i

variable [Finite X] [Nonempty X]

/-- A uniform family of draws is the same as its five parts, drawn one after the other. -/
theorem ex_allDraws (φ : (DrawIndex c M → X) → ℝ) :
    (unif (DrawIndex c M → X)).ex φ =
      (unif (Fin c → Fin M → X)).ex fun y => (unif (Fin c → X)).ex fun b => (unif X).ex fun a =>
        (unif (Fin c → X)).ex fun b' => (unif (Fin c → X)).ex fun b'' => φ (allDraws y b a b' b'') := by
  let join : (Fin c → Fin M → X) × (Fin c → X) × X × (Fin c → X) × (Fin c → X) ≃ (DrawIndex c M → X) :=
    { toFun := fun (y, b, a, b', b'') => allDraws y b a b' b''
      invFun g := (fun i j => g (.listed i j), g ∘ .fixed, g .target, g ∘ .fresh, g ∘ .fresh')
      right_inv g := funext fun name => by cases name <;> rfl }
  rw [← law_bijective join.bijective]
  simp only [law, Law.ex_map, ex_unif_pair]
  rfl

/-! ## Every moment is a sum of values N(K) -/

variable (F : (Fin c → X) → ℝ)

/-- The paper's F_J(b): the mean of `F` over the tuples that agree with `b` on `J`. -/
def meanGiven (J : Fin c → F2) (b : Fin c → X) : ℝ := (unif (Fin c → X)).ex fun b' => F (agreeingTuple J b b')

/-- The paper's N(K): the mean of F(b') F(b'') for uniform tuples that are equal on `K` and independent outside it. -/
def overlapCorrelation (K : Fin c → F2) : ℝ :=
  (unif (Fin c ⊕ {i // K i ≠ 1} → X)).ex fun g =>
    F (fun i => g (.inl i)) * F fun i => if h : K i = 1 then g (.inl i) else g (.inr ⟨i, h⟩)

/-- Read two tuples from a family of independent uniform draws, at the names `e` and `e'`. If different summands never
use the same name, and `e i = e' i` exactly on `K`, then the product of the two values of `F` has mean N(K). -/
theorem ex_overlapping_tuples {β : Type} [Finite β] (K : Fin c → F2) (e e' : Fin c → β)
    (apart : ∀ i i', e i = e i' ∨ e i = e' i' ∨ e' i = e' i' → i = i') (shared : ∀ i, K i = 1 ↔ e i = e' i) :
    ((unif (β → X)).ex fun g => F (g ∘ e) * F (g ∘ e')) = overlapCorrelation F K := by
  -- The names of the first tuple, with those of the second outside K, are distinct, so their draws are independent.
  have distinct : Function.Injective (Sum.elim e fun i : {i // K i ≠ 1} => e' i) := by
    rintro (i | ⟨i, hi⟩) (i' | ⟨i', hi'⟩) <;> grind
  rw [overlapCorrelation, ← law_restrict distinct, law, Law.ex_map]
  congr 1 with g
  congr 2 with i
  grind

/-- The second moment of the conditional mean F_J is N(J), since its square averages over two tuples that share the
entries in `J`. -/
theorem ex_meanGiven_sq (J : Fin c → F2) :
    ((unif (Fin c → X)).ex fun b => meanGiven F J b ^ 2) = overlapCorrelation F J := by
  rw [← ex_overlapping_tuples (β := DrawIndex c 0) F J (agreeingTuple J .fixed .fresh) (agreeingTuple J .fixed .fresh')
    (by grind [agreeingTuple]) (by grind [agreeingTuple]), ex_allDraws]
  simp only [comp_agreeingTuple, allDraws, Law.ex_const, Law.ex_const_mul]
  congr 1 with b
  simp only [mul_comm (F _), Law.ex_const_mul, meanGiven, sq]

/-- A single combination agrees with b on `J` and is uniform elsewhere, so the product of its value with F_J(b) has mean
N(J). -/
theorem ex_meanGiven_mul_combined {J : Fin c → F2} {i₀ : Fin c} (outside : J i₀ ≠ 1) (j : Fin c → Fin M) :
    ((unif (Fin c → Fin M → X)).ex fun y => (unif (Fin c → X)).ex fun b => (unif X).ex fun a =>
      meanGiven F J b * F (combinedTuple J i₀ b a y j)) = overlapCorrelation F J := by
  rw [← ex_overlapping_tuples (β := DrawIndex c M) F J
    (combinedTuple J i₀ .fixed .target .listed j) (agreeingTuple J .fixed .fresh)
    (by grind [agreeingTuple, combinedTuple]) (by grind [agreeingTuple, combinedTuple]), ex_allDraws]
  simp only [comp_agreeingTuple, comp_combinedTuple, allDraws, Law.ex_const, Law.ex_const_mul, mul_comm (meanGiven ..)]
  rfl

/-- The correlation of two combinations depends only on the summands that they share. -/
theorem ex_combined_mul_combined (J : Fin c → F2) (i₀ : Fin c) (j j' : Fin c → Fin M) :
    ((unif (Fin c → Fin M → X)).ex fun y => (unif (Fin c → X)).ex fun b => (unif X).ex fun a =>
      F (combinedTuple J i₀ b a y j) * F (combinedTuple J i₀ b a y j')) =
      overlapCorrelation F (sharedSummands J i₀ j j') := by
  rw [← ex_overlapping_tuples (β := DrawIndex c M) F (sharedSummands J i₀ j j')
    (combinedTuple J i₀ .fixed .target .listed j) (combinedTuple J i₀ .fixed .target .listed j')
    (by grind [combinedTuple]) (by grind [sharedSummands, combinedTuple]), ex_allDraws]
  simp only [comp_combinedTuple, allDraws, Law.ex_const]

/-- Tuples that share nothing are independent, so N(∅) is the square of the mean of `F`. -/
theorem overlapCorrelation_empty : overlapCorrelation F 0 = (unif (Fin c → X)).ex F ^ 2 := by
  rw [← ex_meanGiven_sq]
  unfold meanGiven agreeingTuple
  simp

/-- **The first moment.** The product of F_J(b) with the average over the combinations has mean N(J). -/
theorem ex_meanGiven_mul_average (M_pos : 0 < M) {J : Fin c → F2} {i₀ : Fin c} (outside : J i₀ ≠ 1) :
    ((unif (Fin c → Fin M → X)).ex fun y => (unif (Fin c → X)).ex fun b => (unif X).ex fun a =>
      meanGiven F J b * combinedAverage F J i₀ y b a) = overlapCorrelation F J := by
  have expand (y : Fin c → Fin M → X) (b a) : meanGiven F J b * combinedAverage F J i₀ y b a =
      ((M : ℝ) ^ c)⁻¹ * ∑ j, meanGiven F J b * F (combinedTuple J i₀ b a y j) := by
    rw [combinedAverage, ← mul_sum, mul_left_comm]
  simp only [expand, Law.ex_const_mul _ ((M : ℝ) ^ c)⁻¹, Law.ex_sum, ex_meanGiven_mul_combined F outside]
  simp [M_pos.ne']

variable {F}

/-- Tuples that share everything are equal, so N is 1 on the set of all summands if `F` is a sign. -/
theorem overlapCorrelation_full (sign : ∀ p, F p * F p = 1) {J : Fin c → F2} (full : ∀ i, J i = 1) :
    overlapCorrelation F J = 1 := by
  rw [← ex_overlapping_tuples F J id id (by simp) (by simp [full])]
  simp only [sign, Law.ex_const]

theorem meanGiven_sq_le_one (sign : ∀ p, F p * F p = 1) (J : Fin c → F2) (b : Fin c → X) : meanGiven F J b ^ 2 ≤ 1 :=
  (Law.ex_sq_le ..).trans (Law.ex_le_const _ fun _ => by rw [sq, sign])

/-! ## Large overlaps are rare -/

/-- The weight r^|K| of a set `K` of summands, against which N(K) is measured. -/
def powerOfSize (r : ℝ) (K : Fin c → F2) : ℝ := ∏ i, if K i = 1 then r else 1

theorem one_le_powerOfSize {r : ℝ} (hr : 1 ≤ r) (K : Fin c → F2) : 1 ≤ powerOfSize r K := by
  rw [powerOfSize, ← prod_filter, prod_const]
  exact one_le_pow₀ hr

/-- Two combinations share at most the summands in `J`, one more, and those for which they pick the same entry. -/
theorem powerOfSize_sharedSummands_le {r : ℝ} (hr : 1 ≤ r) (J : Fin c → F2) (i₀ : Fin c) (j j' : Fin c → Fin M) :
    powerOfSize r (sharedSummands J i₀ j j') ≤ powerOfSize r J * r * ∏ i, if j i = j' i then r else 1 := by
  simp only [powerOfSize, ← prod_filter, prod_const, ← pow_succ, ← pow_add]
  refine pow_le_pow_right₀ hr ?_
  calc #{i | sharedSummands J i₀ j j' i = 1} =
          #(insert i₀ (univ.filter fun i => J i = 1) ∪ univ.filter fun i => j i = j' i) := by
        congr 1 with i
        grind [sharedSummands]
    _ ≤ _ := (card_union_le ..).trans (Nat.add_le_add_right (card_insert_le ..) _)

/-- Give a combination a factor M for each list in which it picks the same entry as `j`. These weights add up to at most
(2M)^c, since each list contributes M + (M - 1). -/
theorem sum_agreement_weights_le (j : Fin c → Fin M) :
    (∑ j' : Fin c → Fin M, ∏ i, if j i = j' i then (M : ℝ) else 1) ≤ (2 * M) ^ c :=
  calc _ = ∏ i, ∑ v, if j i = v then (M : ℝ) else 1 := (Fintype.prod_sum fun i v => if j i = v then (M : ℝ) else 1).symm
    _ ≤ ∏ i, ∑ v, (1 + if j i = v then (M : ℝ) else 0) := by
        gcongr with i _ v
        split_ifs <;> simp
    _ = (2 * M) ^ c := by simp [sum_add_distrib, two_mul]

/-- **The second moment.** Let N(K) be at most a multiple of M^|K| for all K, with equality for `J`. Then the average
over the combinations has second moment at most Λ N(J), where Λ = 2^c M. -/
theorem ex_combinedAverage_sq_le (M_pos : 0 < M) {J : Fin c → F2} (i₀ : Fin c) {ratio : ℝ} (ratio_nonneg : 0 ≤ ratio)
    (bounded : ∀ K, overlapCorrelation F K ≤ ratio * powerOfSize M K)
    (attained : overlapCorrelation F J = ratio * powerOfSize M J) :
    ((unif (Fin c → Fin M → X)).ex fun y => (unif (Fin c → X)).ex fun b => (unif X).ex fun a =>
      combinedAverage F J i₀ y b a ^ 2) ≤ 2 ^ c * M * overlapCorrelation F J := by
  have one_le_M : (1 : ℝ) ≤ M := Nat.one_le_cast.2 M_pos
  have weight := one_le_powerOfSize one_le_M J
  -- The correlations of one combination with all the others.
  have row (j : Fin c → Fin M) :
      ∑ j', overlapCorrelation F (sharedSummands J i₀ j j') ≤ ratio * (powerOfSize M J * M * (2 * M) ^ c) :=
    calc _ ≤ ∑ j' : Fin c → Fin M, ratio * (powerOfSize M J * M * ∏ i, if j i = j' i then (M : ℝ) else 1) := by
          gcongr with j'
          grw [bounded, powerOfSize_sharedSummands_le one_le_M]
      _ ≤ _ := by
          rw [← mul_sum, ← mul_sum]
          grw [sum_agreement_weights_le]
  have expand (y : Fin c → Fin M → X) (b a) : combinedAverage F J i₀ y b a ^ 2 =
      ((M : ℝ) ^ c)⁻¹ ^ 2 * ∑ j, ∑ j', F (combinedTuple J i₀ b a y j) * F (combinedTuple J i₀ b a y j') := by
    rw [combinedAverage, ← sum_mul_sum]
    ring
  calc _ = ((M : ℝ) ^ c)⁻¹ ^ 2 * ∑ j : Fin c → Fin M, ∑ j', overlapCorrelation F (sharedSummands J i₀ j j') := by
        simp only [expand, Law.ex_const_mul, Law.ex_sum, ex_combined_mul_combined]
    _ ≤ ((M : ℝ) ^ c)⁻¹ ^ 2 * ∑ _j : Fin c → Fin M, ratio * (powerOfSize M J * M * (2 * M) ^ c) := by
        gcongr _ * ∑ j, ?_ with j
        exact row j
    _ = 2 ^ c * M * overlapCorrelation F J := by
        simp [attained, mul_pow]
        field

/-- **Step 1 of Lemma 15.14.** For some set `J` and some summand `i₀`, the second moment γ = N(J) of the conditional
mean F_J is at least ε². The product of F_J with the average w over the combinations also has mean γ, and w has second
moment at most Λγ. -/
theorem two_moments_of_lists {ε : ℝ} (M_pos : 0 < M) (ε_pos : 0 < ε) (long : 1 < ε ^ 2 * M ^ c)
    (sign : ∀ p, F p * F p = 1) (mean : ε ≤ (unif (Fin c → X)).ex F) :
    ∃ J i₀, ε ^ 2 ≤ overlapCorrelation F J ∧
      ((unif (Fin c → Fin M → X)).ex fun y => (unif (Fin c → X)).ex fun b => (unif X).ex fun a =>
        meanGiven F J b * combinedAverage F J i₀ y b a) = overlapCorrelation F J ∧
      ((unif (Fin c → Fin M → X)).ex fun y => (unif (Fin c → X)).ex fun b => (unif X).ex fun a =>
        combinedAverage F J i₀ y b a ^ 2) ≤ 2 ^ c * M * overlapCorrelation F J := by
  have weight (K : Fin c → F2) : 1 ≤ powerOfSize M K := one_le_powerOfSize (Nat.one_le_cast.2 M_pos) K
  have weight_pos (K : Fin c → F2) : 0 < powerOfSize M K := one_pos.trans_le (weight K)
  -- Take J to maximize the ratio N(J)/M^|J|.
  obtain ⟨J, maximal⟩ := Finite.exists_max fun K => overlapCorrelation F K / powerOfSize M K
  set ratio := overlapCorrelation F J / powerOfSize M J
  have attained : overlapCorrelation F J = ratio * powerOfSize M J := (div_mul_cancel₀ _ (weight_pos J).ne').symm
  have bounded (K) : overlapCorrelation F K ≤ ratio * powerOfSize M K := (div_le_iff₀ (weight_pos K)).1 (maximal K)
  -- The empty set has ratio at least ε².
  have large : ε ^ 2 ≤ ratio :=
    calc ε ^ 2 ≤ (unif (Fin c → X)).ex F ^ 2 := by gcongr
      _ ≤ ratio := by simpa [overlapCorrelation_empty, powerOfSize] using bounded 0
  have ratio_nonneg : 0 ≤ ratio := (sq_nonneg ε).trans large
  -- The set of all summands has the smaller ratio 1/M^c, so some summand is outside J.
  obtain ⟨i₀, outside⟩ : ∃ i₀, J i₀ ≠ 1 := by
    by_contra! full
    have : 1 = ratio * M ^ c := by simpa [overlapCorrelation_full sign full, powerOfSize, full] using attained
    exact long.not_ge (by grw [large, this])
  exact ⟨J, i₀, large.trans (attained ▸ le_mul_of_one_le_right ratio_nonneg (weight J)),
    ex_meanGiven_mul_average F M_pos outside, ex_combinedAverage_sq_le M_pos i₀ ratio_nonneg bounded attained⟩

end Prediction
