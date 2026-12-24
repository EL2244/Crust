import DecodingToLWE.Definitions.Problems
import Shared.Probability.Basic

/-! # A random lattice has no short vectors (Corollary 12.2 (a) and (b))

There are at most (2 N + 1) ^ L integer vectors of squared length at most L in dimension N. A uniform matrix with `u` rows maps a
given non-zero vector to zero with probability at most 2⁻ᵘ. Both parts follow by a union bound. -/

noncomputable section
namespace DecodingToLWE.ShortVectors
open Classical Matrix Finset
open Fintype (card)
open Sum (inl inr)
variable {κ : Type} [Fintype κ] {q u : ℕ} {r : ℝ}

/-! ## Few vectors are short -/

/-- A vector whose entries have total size at most `L` is a sum of `L` vectors that are zero or signed unit vectors. -/
theorem exists_ball (κ : Type) [Fintype κ] (L : ℕ) :
    ∃ B : Finset (κ → ℤ), B.card ≤ (2 * card κ + 1) ^ L ∧ ∀ z : κ → ℤ, ∑ j, (z j).natAbs ≤ L → z ∈ B := by
  induction L with
  | zero => exact ⟨{0}, le_rfl, fun z h => mem_singleton.2 (funext (by simpa using h))⟩
  | succ L ih =>
    obtain ⟨B, few, all⟩ := ih
    let step (o : Option (Bool × κ)) : κ → ℤ := o.elim 0 fun p j => if j = p.2 then (if p.1 then 1 else -1) else 0
    refine ⟨(B ×ˢ univ).image fun p => p.1 + step p.2, card_image_le.trans ?_, fun z small => ?_⟩
    · rw [card_product, pow_succ]; exact Nat.mul_le_mul few (by simp)
    by_cases zero : z = 0
    · exact mem_image.2 ⟨(z, none), mem_product.2 ⟨all z (by simp [zero]), mem_univ _⟩, add_zero z⟩
    obtain ⟨j, (hj : z j ≠ 0)⟩ := Function.ne_iff.1 zero
    let o := some (decide (0 < z j), j)
    have smaller : ((z - step o) j).natAbs < (z j).natAbs := by
      simp only [step, o, Pi.sub_apply, Option.elim, ite_true, decide_eq_true_eq]; split <;> omega
    have closer : ∑ i, ((z - step o) i).natAbs < ∑ i, (z i).natAbs :=
      sum_lt_sum (fun i _ => if e : i = j then e ▸ smaller.le else by simp [step, o, e]) ⟨j, mem_univ _, smaller⟩
    exact mem_image.2 ⟨(z - step o, o), mem_product.2 ⟨all (z - step o) (by omega), mem_univ _⟩, sub_add_cancel _ _⟩

theorem length_eq (z : κ → ℤ) : length z = √(∑ j, (z j : ℝ) ^ 2) := by simp [length, EuclideanSpace.norm_eq]

theorem abs_le_length (z : κ → ℤ) (j : κ) : |(z j : ℝ)| ≤ length z := PiLp.norm_apply_le (.toLp 2 fun j => (z j : ℝ)) j

/-- The union bound over all vectors of length at most `r`. -/
theorem pr_exists_short {Ω : Type} (μ : Law Ω) {E : (κ → ℤ) → Ω → Prop} {p : ℝ} (nonneg : 0 ≤ p)
    (rare : ∀ z, length z ≤ r → μ.pr (E z) ≤ p) :
    (μ.pr fun ω => ∃ z, length z ≤ r ∧ E z ω) ≤ ((2 * card κ + 1) ^ ⌊r ^ 2⌋₊ : ℕ) * p := by
  obtain ⟨B, few, all⟩ := exists_ball κ ⌊r ^ 2⌋₊
  have inBall (z : κ → ℤ) (short : length z ≤ r) : z ∈ B := all z <| Nat.le_floor <| by
    rw [length_eq, Real.sqrt_le_iff] at short
    rw [Nat.cast_sum]
    exact (sum_le_sum fun j _ => by simpa using (Int.cast_le (R := ℝ)).2 (z j).natAbs_le_self_sq).trans short.2
  calc _ ≤ μ.pr fun ω => ∃ z ∈ B.filter (length · ≤ r), E z ω :=
        μ.pr_mono fun ω ⟨z, short, h⟩ => ⟨z, mem_filter.2 ⟨inBall z short, short⟩, h⟩
    _ ≤ _ := μ.pr_exists_mem_le_card_mul _ fun z m => rare z (mem_filter.1 m).2
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((card_filter_le _ _).trans few)) nonneg

/-! ## Each of them is rarely in the lattice -/

/-- Each row of a uniform matrix is orthogonal to a given non-zero vector with probability at most 1/2. -/
theorem pr_mulVec_eq_zero [NeZero q] {c : κ → ZMod q} (nonzero : c ≠ 0) :
    (unif (Matrix (Fin u) κ (ZMod q))).pr (· *ᵥ c = 0) ≤ 2⁻¹ ^ u := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 nonzero
  -- Adding 1 to entry `j` of a row that is orthogonal to `c` gives a row that is not.
  have row : (unif (κ → ZMod q)).pr (· ⬝ᵥ c = 0) ≤ 2⁻¹ := by
    have : (unif (κ → ZMod q)).pr (· ⬝ᵥ c = 0) ≤ (unif (κ → ZMod q)).pr fun a => ¬a ⬝ᵥ c = 0 := by
      rw [← pr_unif_equiv (Equiv.addRight (Pi.single j 1)) fun a : κ → ZMod q => ¬a ⬝ᵥ c = 0]
      exact Law.pr_mono _ fun a h => by simpa [add_dotProduct, h] using hj
    rw [Law.pr_not] at this
    linarith
  calc _ = (unif (Fin u → κ → ZMod q)).pr fun H => ∀ i, H i ⬝ᵥ c = 0 := Law.pr_congr _ fun _ => funext_iff
    _ ≤ _ := by
      rw [pr_unif_forall (· ⬝ᵥ c = 0), Fintype.card_fin]; exact pow_le_pow_left₀ (Law.pr_nonneg _ _) row u

/-- An integer vector with entries smaller than `q` is rarely a non-zero vector of the lattice. -/
theorem pr_in_lattice [NeZero q] {z : κ → ℤ} (small : ∀ j, |(z j : ℝ)| < q) :
    ((unif (Matrix (Fin u) κ (ZMod q))).pr fun H => z ≠ 0 ∧ H *ᵥ (fun j => (z j : ZMod q)) = 0) ≤ 2⁻¹ ^ u := by
  by_cases zero : z = 0
  · rw [Law.pr_eq_zero _ fun _ h => h.1 zero]; positivity
  refine (Law.pr_mono _ fun _ h => h.2).trans (pr_mulVec_eq_zero fun e => zero (funext fun j => ?_))
  exact Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun e j)) (mod_cast small j)

theorem withColumn_mulVec {ι R : Type} [CommRing R] (H : Matrix ι κ R) (y : ι → R) (z : κ ⊕ Unit → R) :
    withColumn H y *ᵥ z = H *ᵥ (fun j => z (inl j)) + z (inr ()) • y :=
  funext fun i => by simp [mulVec, dotProduct, mul_comm]

/-! ## The lattice of a uniform matrix -/

/-- The probability that the lattice of a uniform (H | y) has a non-zero vector of length at most `r`. -/
def prShort (q : ℕ) [NeZero q] (u : ℕ) (κ : Type) [Fintype κ] (r : ℝ) : ℝ :=
  ((unif (Matrix (Fin u) κ (ZMod q))).prod (unif (Fin u → ZMod q))).pr fun p => ∃ z ∈ shortVectors (withColumn p.1 p.2) r, z ≠ 0

/-- The number of short vectors, times the probability that one of them lies in the lattice. -/
def unionBound (κ : Type) [Fintype κ] (u : ℕ) (r : ℝ) : ℝ := ((2 * card (κ ⊕ Unit) + 1) ^ ⌊r ^ 2⌋₊ : ℕ) * 2⁻¹ ^ u

theorem prShort_le [NeZero q] (small : r < q) : prShort q u κ r ≤ unionBound κ u r := by
  let join : Matrix (Fin u) κ (ZMod q) × (Fin u → ZMod q) ≃ Matrix (Fin u) (κ ⊕ Unit) (ZMod q) :=
    ⟨fun p => withColumn p.1 p.2, fun M => (M.toCols₁, M.col (inr ())), fun _ => rfl, fromCols_toCols⟩
  have rare := pr_exists_short (r := r) (unif (Matrix (Fin u) (κ ⊕ Unit) (ZMod q))) (by positivity)
    fun (z : κ ⊕ Unit → ℤ) short => pr_in_lattice fun j => ((abs_le_length z j).trans short).trans_lt small
  rw [← pr_unif_equiv join] at rare
  rw [prShort, unif_prod_unif]
  exact le_trans (Law.pr_mono _ fun p ⟨z, ⟨member, short⟩, nonzero⟩ => ⟨z, short, nonzero, member⟩) rare

theorem shortVectors_eq_zero {H : Matrix (Fin u) κ (ZMod q)} (nonneg : 0 ≤ r) (h : ∀ z ∈ shortVectors H r, z = 0) :
    shortVectors H r = {0} :=
  Set.ext fun z => ⟨h z, by rintro rfl; exact ⟨by ext; simp [mulVec, dotProduct], by simpa [length_eq]⟩⟩

/-- **Part (a).** The lattices of a uniform (H | y), and so of H, have no non-zero vector of length at most `r`. -/
theorem no_short_vector [NeZero q] (nonneg : 0 ≤ r) (small : r < q) :
    1 - unionBound κ u r ≤ ((unif (Matrix (Fin u) κ (ZMod q))).prod (unif (Fin u → ZMod q))).pr fun p =>
      shortVectors (withColumn p.1 p.2) r = {0} ∧ shortVectors p.1 r = {0} := by
  rw [sub_le_comm, ← Law.pr_not]
  refine le_trans (Law.pr_mono _ fun p fails => by_contra fun empty => fails ?_) (prShort_le small)
  have zero (z) (h : z ∈ shortVectors (withColumn p.1 p.2) r) : z = 0 := by_contra fun nonzero => empty ⟨z, h, nonzero⟩
  refine ⟨shortVectors_eq_zero nonneg zero, shortVectors_eq_zero nonneg fun z h => funext fun j => ?_⟩
  refine congrFun (zero (Sum.elim z 0) ⟨?_, ?_⟩) (inl j)
  · rw [withColumn_mulVec]; simpa using h.1
  · simpa [length_eq] using h.2

/-! ## The lattice with a planted vector -/

/-- A vector (z₁, z₀) lies in the lattice of (H | H x) exactly if z₁ + z₀ x lies in that of H. -/
theorem planted_mulVec (H : Matrix (Fin u) κ (ZMod q)) (x : κ → ℤ) (z : κ ⊕ Unit → ℤ) :
    withColumn H (H *ᵥ fun j => (x j : ZMod q)) *ᵥ (fun j => (z j : ZMod q))
      = H *ᵥ fun j => ((z (inl j) + z (inr ()) * x j : ℤ) : ZMod q) := by
  rw [withColumn_mulVec, ← mulVec_smul, ← mulVec_add]
  exact congrArg _ (funext fun j => by simp)

theorem planted_in_lattice (H : Matrix (Fin u) κ (ZMod q)) (x : κ → ℤ) :
    withColumn H (H *ᵥ fun j => (x j : ZMod q)) *ᵥ (fun j => ((Sum.elim x (-1) j : ℤ) : ZMod q)) = 0 := by
  rw [planted_mulVec]; ext; simp [mulVec, dotProduct]

theorem length_planted {n : ℕ} (T : Finset (Fin n)) :
    length (Sum.elim (fun j => if j ∈ T then 1 else 0) (-1 : Unit → ℤ)) = √(T.card + 1) := by
  simp [length_eq]

/-- If y is the sum of a few columns of H, then the lattice of (H | y) has a short vector. -/
theorem short_of_solution {n : ℕ} (H : Matrix (Fin u) (Fin n) (ZMod q)) (T : Finset (Fin n)) (few : √(T.card + 1) ≤ r) :
    ∃ z ∈ shortVectors (withColumn H (H *ᵥ fun j => if j ∈ T then 1 else 0)) r, z ≠ 0 := by
  refine ⟨_, ⟨?_, (length_planted T).trans_le few⟩, fun zero => absurd (congrFun zero (inr ())) (by decide : (-1 : ℤ) ≠ 0)⟩
  simpa only [apply_ite Int.cast, Int.cast_one, Int.cast_zero] using planted_in_lattice H fun j => if j ∈ T then 1 else 0

/-- **Part (b).** The vectors of length at most `r` in the lattice of (H | H x) are multiples of (x, -1). -/
theorem only_planted [NeZero q] {x : κ → ℤ} (binary : ∀ j, x j = 0 ∨ x j = 1) (small : 2 * r < q) :
    1 - unionBound κ u r ≤ (unif (Matrix (Fin u) κ (ZMod q))).pr fun H =>
      ∀ z ∈ shortVectors (withColumn H (H *ᵥ fun j => (x j : ZMod q))) r, ∃ k : ℤ, z = k • Sum.elim x (-1) := by
  have entries (z : κ ⊕ Unit → ℤ) (short : length z ≤ r) (j : κ) : |((z (inl j) + z (inr ()) * x j : ℤ) : ℝ)| < q := by
    have a := abs_le.1 ((abs_le_length z (inr ())).trans short)
    have b := abs_le.1 ((abs_le_length z (inl j)).trans short)
    rcases binary j with e | e <;> rw [e, abs_lt] <;> push_cast <;> constructor <;> linarith [a.1, a.2, b.1, b.2]
  have rare := pr_exists_short (r := r) (unif (Matrix (Fin u) κ (ZMod q))) (by positivity)
    fun z short => pr_in_lattice (entries z short)
  rw [sub_le_comm, ← Law.pr_not]
  refine le_trans (Law.pr_mono _ fun H fails => by_contra fun empty => fails fun z h => ⟨-z (inr ()), funext ?_⟩) rare
  have zero : (fun j => z (inl j) + z (inr ()) * x j) = 0 :=
    by_contra fun nonzero => empty ⟨z, h.2, nonzero, (planted_mulVec H x z).symm.trans h.1⟩
  rintro (j | ⟨⟨⟩⟩)
  · simpa using eq_neg_of_add_eq_zero_left (congrFun zero j)
  · simp

end DecodingToLWE.ShortVectors
