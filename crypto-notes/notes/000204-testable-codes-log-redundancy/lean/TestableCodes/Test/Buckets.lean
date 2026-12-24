import Shared.Probability.Basic
import TestableCodes.Statements
import TestableCodes.Words

/-!
# A random bucket (Section 7)

Everything that the remaining theorems need from the construction is in Theorem 7.1: a random hash counts errors. Here
are its first consequences. A few errors land in different buckets, so the code has large distance. And a random bucket
is a parity check that reads a fraction `2 ^ -K` of the positions, and is violated almost as often as that allows.
-/

noncomputable section

namespace TestableCodes
open Finset Matrix

/-! ## Codes given by their checks -/

section
variable {ι : Type} [Fintype ι] {𝒞 : LinearCode F₂ ι}

theorem redundancy_dual (V : LinearCode F₂ ι) : redundancy V.dual = V.dim := by rw [redundancy, V.dual_dual]

theorem lt_minDist_iff {d : ℕ} : d < 𝒞.minDist ↔ ∀ x ∈ 𝒞, hammingNorm x ≤ d → x = 0 := by
  rw [← LinearCode.distanceAtLeast_succ_iff, ← Nat.cast_succ, ← LinearCode.le_minDist_iff, Nat.cast_succ,
    ENat.add_one_le_iff (ENat.natCast_ne_top d)]

theorem distanceTo_pos_iff {x : ι → F₂} : 0 < distanceTo 𝒞 x ↔ x ∉ 𝒞 := by
  rw [← not_le, distanceTo_le_iff]
  simp

end

variable {K n d : ℕ} {γ : ℝ} {V : LinearCode F₂ (Position n)} {Φ : Law (Hash K n)} {c x : Word n}

theorem dotProduct_translate (t : Position n) (c x : Word n) : c ⬝ᵥ translate t x = translate (-t) c ⬝ᵥ x :=
  Fintype.sum_equiv (Equiv.subRight t) _ _ fun z => by
    simp only [translate_apply, Equiv.subRight_apply, sub_neg_eq_add, sub_add_cancel]

theorem TranslationInvariant.dual (hV : TranslationInvariant V) : TranslationInvariant V.dual := fun t x hx c hc =>
  (dotProduct_translate t c x).trans (hx _ (hV (-t) c hc))

/-! ## Buckets -/

theorem bucket_dotProduct (φ : Hash K n) (y : Fin K → F₂) (x : Word n) : bucket φ y ⬝ᵥ x = push φ.mulVec x y :=
  (push_apply _ _ _).symm

/-- The buckets of a surjective hash have equal sizes. -/
theorem hammingNorm_bucket {φ : Hash K n} (onto : Function.Surjective (φ *ᵥ ·)) (y : Fin K → F₂) :
    (hammingNorm (bucket φ y) : ℝ) = 2 ^ n / 2 ^ K := by
  have uniform : ((unif (Position n)).pr fun z => φ *ᵥ z = y) = 1 / Fintype.card (Fin K → F₂) :=
    pr_eq_of_unif (law_of_surjective φ.mulVecLin.toAddMonoidHom onto) y
  rw [pr_unif, div_eq_iff (Nat.cast_ne_zero.2 Fintype.card_ne_zero)] at uniform
  simpa [hammingNorm, bucket, div_eq_inv_mul] using uniform

theorem mem_bucketCode {J : Type} {φ : J → Hash K n} : x ∈ bucketCode φ ↔ ∀ j y, bucket (φ j) y ⬝ᵥ x = 0 := by
  rw [bucketCode, LinearCode.mem_ofParityCheck, funext_iff, Prod.forall]
  rfl

theorem mem_support_randomBucket : c ∈ (randomBucket Φ).support ↔ ∃ φ ∈ Φ.support, ∃ y, bucket φ y = c := by
  simp [randomBucket]

/-- The mean number of odd buckets, which the paper writes `𝔼 |φ⁎ w|` or `u (w)`. -/
def meanOddBuckets (Φ : Law (Hash K n)) (x : Word n) : ℝ := Φ.ex fun φ => oddBuckets φ x

/-- A single error makes exactly one bucket odd. -/
theorem meanOddBuckets_single (Φ : Law (Hash K n)) (z : Position n) : meanOddBuckets Φ (Pi.single z 1) = 1 := by
  simp [meanOddBuckets, oddBuckets, bucket, filter_eq]

/-- A word violates a random bucket in proportion to the number of its odd buckets. -/
theorem pr_randomBucket_violated (Φ : Law (Hash K n)) (x : Word n) :
    ((randomBucket Φ).pr fun c => c ⬝ᵥ x = 1) = meanOddBuckets Φ x / 2 ^ K := by
  simp only [meanOddBuckets, oddBuckets, F₂.ne_zero_iff]
  simp [randomBucket, pr_unif, Law.ex_div_const]

/-- A random bucket reads every position with the same probability. -/
theorem pr_randomBucket_reads (Φ : Law (Hash K n)) (z : Position n) :
    ((randomBucket Φ).pr fun c => c z = 1) = 1 / 2 ^ K := by
  simpa [meanOddBuckets_single] using pr_randomBucket_violated Φ (Pi.single z 1)

/-! ## Consequences of Theorem 7.1 -/

/-- Theorem 7.1 without the running time. -/
theorem ManyOddBuckets.exists_countsErrors (h : ManyOddBuckets) (hd : 1 ≤ d) (hγ : 0 < γ) (K₀ : ℕ) :
    ∃ K ≥ K₀, ∃ C : ℕ, ∀ n₀ ≥ 1, ∃ n ∈ Icc n₀ (C * n₀), ∃ (V : LinearCode F₂ (Position n)) (Φ : Law (Hash K n)),
      V.dim ≤ C * n ∧ CountsErrors V Φ d γ := by
  obtain ⟨K, large, C, algorithm, -, correct⟩ := ((Filter.eventually_ge_atTop K₀).and (h d hd γ hγ)).exists
  refine ⟨K, large, C, fun n₀ pos => ?_⟩
  obtain ⟨length, V, dimension, counts⟩ := correct n₀ pos
  exact ⟨_, length, V, _, dimension, counts⟩

namespace CountsErrors
variable (h : CountsErrors V Φ d γ)
include h

/-- Every union of buckets is a parity check. This is the form in which the paper states Theorem 7.1 (a). -/
theorem comp_mem {φ : Hash K n} (hφ : φ ∈ Φ.support) (p : (Fin K → F₂) → F₂) : (fun z => p (φ *ᵥ z)) ∈ V := by
  rw [show (fun z => p (φ *ᵥ z)) = ∑ y, p y • bucket φ y by ext z; simp [bucket]]
  exact V.sum_mem fun y _ => V.smul_mem _ (h.bucket_mem φ hφ y)

/-- A random bucket is a parity check. -/
theorem mem_of_mem_support (hc : c ∈ (randomBucket Φ).support) : c ∈ V := by
  obtain ⟨φ, hφ, y, rfl⟩ := mem_support_randomBucket.1 hc
  exact h.bucket_mem φ hφ y

/-- A random bucket has `N / 2 ^ K` positions. -/
theorem hammingNorm_of_mem_support (hc : c ∈ (randomBucket Φ).support) : (hammingNorm c : ℝ) = 2 ^ n / 2 ^ K := by
  obtain ⟨φ, hφ, y, rfl⟩ := mem_support_randomBucket.1 hc
  exact hammingNorm_bucket (h.surjective φ hφ) y

/-- **Equation (7.1).** The farther a word is from the code, up to distance `d`, the more often it violates a random
bucket. -/
theorem le_pr_violated (x : Word n) :
    (1 - γ) * (min (distanceTo V.dual x) d : ℕ) / 2 ^ K ≤ (randomBucket Φ).pr fun c => c ⬝ᵥ x = 1 := by
  rw [pr_randomBucket_violated]
  exact div_le_div_of_nonneg_right (h.many_odd x) (by positivity)

/-- A few errors rarely leave all the buckets even. -/
theorem pr_push_eq_zero_le (nonzero : x ≠ 0) (few : hammingNorm x ≤ 100 * d) :
    (Φ.pr fun φ => push φ.mulVec x = 0) ≤ γ := by
  obtain ⟨z, error⟩ := Function.ne_iff.1 nonzero
  -- If the errors land in different buckets, then the bucket of z is odd.
  have odd : 1 - γ ≤ Φ.pr fun φ => ¬push φ.mulVec x = 0 := by
    refine (h.separates {z | x z ≠ 0} few).trans (Φ.pr_mono fun φ apart => Function.ne_iff.2 ⟨φ *ᵥ z, ?_⟩)
    exact (push_ne_zero_iff (apart.mono fun z hz => by simpa using hz)).2 ⟨z, error, rfl⟩
  rwa [Law.pr_not, sub_le_sub_iff_left] at odd

/-- **The minimum distance exceeds `100 d`,** because a codeword always leaves all the buckets even. -/
theorem lt_minDist (hγ : γ < 1) {k : ℕ} (hk : k ≤ 100 * d) : k < V.dual.minDist := by
  refine lt_minDist_iff.2 fun x codeword few => ?_
  have even : (Φ.pr fun φ => push φ.mulVec x = 0) = 1 := Law.pr_eq_one_iff.2 fun φ hφ => funext fun y =>
    (bucket_dotProduct φ y x).symm.trans (codeword _ (h.bucket_mem φ hφ y))
  by_contra nonzero
  linarith [h.pr_push_eq_zero_le nonzero (few.trans hk)]

/-- A word that is not a codeword has an odd bucket. -/
theorem exists_odd_bucket (hd : 1 ≤ d) (hγ : γ < 1) (hx : x ∉ V.dual) :
    ∃ φ ∈ Φ.support, ∃ y, bucket φ y ⬝ᵥ x = 1 := by
  have errors : (0 : ℝ) < (min (distanceTo V.dual x) d : ℕ) := Nat.cast_pos.2 (lt_min (distanceTo_pos_iff.2 hx) hd)
  have sometimes : 0 < (randomBucket Φ).pr fun c => c ⬝ᵥ x = 1 :=
    (div_pos (mul_pos (sub_pos.2 hγ) errors) (by positivity)).trans_le (h.le_pr_violated x)
  obtain ⟨c, hc, odd⟩ := Law.pr_pos_iff.1 sometimes
  obtain ⟨φ, hφ, y, rfl⟩ := mem_support_randomBucket.1 hc
  exact ⟨φ, hφ, y, odd⟩

omit h in
/-- **The buckets define the code.** -/
theorem bucketCode_eq {J : Type} [Finite J] [Nonempty J] {φ : J → Hash K n} (h : CountsErrors V (law φ) d γ)
    (hd : 1 ≤ d) (hγ : γ < 1) : bucketCode φ = V.dual := by
  ext x
  rw [mem_bucketCode]
  refine ⟨fun even => ?_, fun codeword j y => codeword _ (h.bucket_mem _ (mem_support_law.2 ⟨j, rfl⟩) y)⟩
  by_contra hx
  obtain ⟨_, listed, y, odd⟩ := h.exists_odd_bucket hd hγ hx
  obtain ⟨j, rfl⟩ := mem_support_law.1 listed
  exact F₂.ne_zero_iff.2 odd (even j y)

end CountsErrors

end TestableCodes
