import ShannonKEM.DecryptionFailures.RandomCoding.FourEvents
import ShannonKEM.GeneralForm.Failures
/-! From three classes of keys to the failure bounds. Every key that passes the overlap test obeys
the bound of the outer class. Most keys also pass the test with tighter limits and fail much less
often, so the mean over keys is close to the bound of the innermost class. The theorem `errs8` adds
this up, and allows for the bias of the sampler. -/
noncomputable section
namespace ShannonKEM.Slots
open Classical Counting Sum Scheme ReedSolomon Basic Tables
variable {k ta t lm y y' y'' : ℕ} {δ δ' δ'' ε ε' s m a b e : ℚ} {K K' K'' : OverlapBounds} {C : MessageCode}
/-- For every key that passes the overlap test with the bounds `K`, every decoding table and every
message, the message is not decodable with probability at most `δ`. Here the sender's vectors are
exactly uniform. -/
def MessageCode.ClassFailure (C : MessageCode) (k ta t lm : ℕ) (K : OverlapBounds) (δ : ℚ) : Prop :=
  ∀ e : Fin C.l → OfWeight (Fin k ⊕ Fin k) ta, (PassesOverlapTest K fun i => (e i).1) → ∀ T (μ : Fin lm → Bit),
    (avg fun f : Fin (C.n * C.G) → OfWeight (Fin k ⊕ Fin k) t => Pr fun g : C.Masks =>
      ¬ C.Decodable (C.read g) T (C.received (C.read g) T (fun i => (e i).1) (fun j => (f j).1) μ) μ) ≤ δ
set_option exponentiation.threshold 2000
attribute [local irreducible] avg MessageCode.Decodable MessageCode.received MessageCode.read Scheme.firstPassing Scheme.vectorOfRanks ind sampleVectors sampleKey
/-- Keys that pass the overlap test with the bounds `K`, `K'` and `K''` have failure probability at
most `δ`, `δ'` and `δ''`, respectively. For uniform secret vectors, the probability that every
position has multiplicity at most 5 and yet the overlap test fails is at most `ε` for the bounds
`K'`, and at most `ε'` for the bounds `K''`. -/
theorem errs8 (Z : C.ClassFailure k ta t lm K δ) (Z' : C.ClassFailure k ta t lm K' δ') (Z'' : C.ClassFailure k ta t lm K'' δ'')
    (lo : ClassBound (k + k) C.l ta K' ε) (lo' : ClassBound (k + k) C.l ta K'' ε') (dr : RejectionBound (k + k) C.l ta K s) (h8 : 8 ≤ ta ∧ 8 ≤ t)
    (ok : (ta ≤ k + k ∧ t ≤ k + k) ∧ (C.l * ta * (k + k) * 268435457 ≤ 2 ^ 64 ∧ s ≤ 1 / 21) ∧ C.n * C.G * t * (k + k) * 268435457 ≤ 2 ^ 64 ∧ (0 ≤ δ'' ∧ 0 ≤ δ' - δ'' ∧ 0 ≤ δ - δ') ∧
      268435457 / 268435456 * (δ'' + (δ' - δ'') * (135 / 128 * ε') + (δ - δ') * (135 / 128 * ε) + 1 / 2 ^ 384) ≤ m ∧ 268435457 / 268435456 * δ ≤ a ∧
      268435457 / 268435456 * δ' ≤ b ∧ 135 / 128 * ε + 1 / 2 ^ 384 ≤ e) : C.FailureBounds k ta t lm K m a b e := by
  obtain ⟨⟨ha, ht⟩, o1, o2, ⟨p0, p1, p2⟩, d1, d2, d3, d4⟩ := ok
  have sz : Nat.card (Fin k ⊕ Fin k) = k + k := by rw [Nat.card_sum, Nat.card_fin]
  have := word_ne (κ := Fin k ⊕ Fin k) (t := t) (by rw [sz]; exact ht)
  have c0 : (0 : ℚ) ≤ 268435457 / 268435456 := by decide +kernel
  obtain ⟨W, ek, dom, bad⟩ := keyed (s := 1 / 21) (c := 135 / 128) (fun κ _ e => Rat.le_trans (dr κ e) o1.2) h8.1 ⟨ha, o1.1, Rat.le_refl⟩ (by decide +kernel)
  let out (K) (e : Fin C.l → OfWeight (Fin k ⊕ Fin k) ta) := (∀ x, onesAt (fun i => (e i).1) x ≤ 5) ∧ ¬ PassesOverlapTest K fun i => (e i).1
  have few {K ε} (lo : ClassBound (k + k) C.l ta K ε) : (Pr fun x => out K (W x)) ≤ 135 / 128 * ε := Rat.le_trans (dom (fun e => ind (out K e)) fun _ => ind_nonneg _) (mul_le_mul_of_nonneg_left (lo _ sz) (by decide +kernel))
  refine ⟨fun x => 268435457 / 268435456 * (δ'' + (δ' - δ'') * ind (out K'' (W x)) + (δ - δ') * ind (out K' (W x)) + ind (¬ PassesOverlapTest K fun i => (W x i).1)), fun x T μ => ?_, Rat.le_trans ?_ d1,
    fun x q => Rat.le_trans (mul_le_mul_of_nonneg_left ?_ c0) d2, Rat.le_trans ?_ d4, Rat.le_trans (le_of_eq (avg_congr fun x => congrArg (fun e => ind (¬ PassesOverlapTest K e)) (ek x))) bad⟩
  · rw [ek, MessageCode.failureProb]
    refine Rat.le_trans (le_of_eq (avg_comm fun (g : C.Masks) y => ind (¬ C.Decodable (C.read g) T (C.received (C.read g) T (fun i => (W x i).1) (sampleVectors k _ t y) μ) μ))) (Rat.le_trans (vecs8_dom28 h8.2 ht o2
      (fun f => Pr fun g : C.Masks => ¬ C.Decodable (C.read g) T (C.received (C.read g) T (fun i => (W x i).1) (fun j => (f j).1) μ) μ) fun _ => avg_nonneg fun _ => ind_nonneg _) (mul_le_mul_of_nonneg_left ?_ c0))
    have z {K δ} (Z : C.ClassFailure k ta t lm K δ) (q) := Z (W x) q T μ
    have u := Rat.mul_nonneg p1 (ind_nonneg (out K'' (W x)))
    have u' := Rat.mul_nonneg p2 (ind_nonneg (out K' (W x)))
    by_cases q : PassesOverlapTest K fun i => (W x i).1
    · rw [ind_neg (not_not_intro q), Rat.add_zero]
      by_cases q'' : PassesOverlapTest K'' fun i => (W x i).1
      · exact Rat.le_trans (z Z'' q'') (by generalize (δ - δ') * _ = v at u' ⊢; generalize (δ' - δ'') * _ = v at u ⊢; keep u u'; lin)
      · rw [ind_pos (p := out K'' (W x)) ⟨q.1, q''⟩]
        by_cases q' : PassesOverlapTest K' fun i => (W x i).1
        · exact Rat.le_trans (z Z' q') (by generalize (δ - δ') * _ = v at u' ⊢; keep u'; lin)
        · exact Rat.le_trans (z Z q) (by rw [ind_pos (p := out K' (W x)) ⟨q.1, q'⟩]; keep; lin)
    · exact Rat.le_trans (avg_le_const fun _ => avg_le_const fun _ => ind_le_one _) (by rw [ind_pos q]; generalize (δ - δ') * _ = v at u' ⊢; generalize (δ' - δ'') * _ = v at u ⊢; keep u u' p0; lin)
  · rw [avg_mul, avg_add, avg_add, avg_add, avg_const, avg_mul, avg_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (Rat.add_le_add_left.2 (mul_le_mul_of_nonneg_left (few lo') p1)) (mul_le_mul_of_nonneg_left (few lo) p2)) bad) c0
  · have u := mul_le_mul_of_nonneg_left (ind_le_one (out K'' (W x))) p1
    have u' := mul_le_mul_of_nonneg_left (ind_le_one (out K' (W x))) p2
    rw [ek] at q
    rw [ind_neg (not_not_intro q)]; generalize (δ - δ') * ind _ = v at u' ⊢; generalize (δ' - δ'') * ind _ = v at u ⊢; keep u u'; lin
  · refine Rat.le_trans (avg_le fun x => ind_le Rat.not_le.2) (pr_or (q := fun x => ¬ out K' (W x)) (fun x q' q => Rat.le_trans (mul_le_mul_of_nonneg_left ?_ c0) d3) (Rat.le_trans (avg_le fun _ => ind_le Classical.not_not.1) (few lo)) bad)
    have u := mul_le_mul_of_nonneg_left (ind_le_one (out K'' (W x))) p1
    rw [ind_neg (not_not_intro q), ind_neg q']; generalize (δ' - δ'') * ind _ = v at u ⊢; keep u; lin
end ShannonKEM.Slots
