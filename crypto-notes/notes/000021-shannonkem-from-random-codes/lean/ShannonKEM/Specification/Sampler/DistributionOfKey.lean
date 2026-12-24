import ShannonKEM.Specification.Sampler.NearlyUniformVectors
import ShannonKEM.DecryptionFailures.Steps.Rejection
import ShannonKEM.Specification.Fields.Linearity
import ShannonKEM.Background.Circuits.Elimination
/-! This file bounds the distribution of the secret vectors that key generation samples in at most
100 draws. The main result, `keyed`, shows that, given a bound on how often the overlap test rejects
and some numerical conditions, the vectors have weight `t`, their distribution is at most `c` times
the uniform one, and they fail the test with probability at most 2^-384. The file also bounds the
mean of the largest value of a quantity over several independent samples. -/
noncomputable section
namespace ShannonKEM.Slots
open Classical Counting Scheme
variable {l : ℕ}
attribute [local irreducible] avg MessageCode.Decodable MessageCode.received Scheme.firstPassing Scheme.vectorOfRanks
set_option exponentiation.threshold 2000
open Basic in
/-- Suppose that one sample has a distribution at most `ρ` times the uniform one and fails the test
`ok` with probability at most `β`. Then taking the first of `r + 1` independent samples that passes
gives a result whose distribution is at most `c` times the uniform one, and which fails the test
with probability at most `β ^ (r + 1)`. -/
theorem tries {X Y : Type} {ρ β c : ℚ} [Finite Y] [Nonempty Y] {φ : Y → X} (ok : X → Prop) (d : NearlyUniform ρ φ) (bad : (Pr fun y => ¬ ok (φ y)) ≤ β) (β0 : 0 ≤ β) (o : ρ ≤ c ∧ ρ + β * c ≤ c) :
    ∀ r, NearlyUniform c (fun Z : Fin (r + 1) → Y => Scheme.firstPassing ok fun i => φ (Z i)) ∧ (Pr fun Z : Fin (r + 1) → Y => ¬ ok (Scheme.firstPassing ok fun i => φ (Z i))) ≤ β ^ (r + 1)
  | 0 => ⟨fun f q => by rw [first_one]; exact Rat.le_trans (d f q) (Rat.mul_le_mul_of_nonneg_right o.1 (avg_nonneg q)),
    by rw [Pr, first_one φ _ fun e => ind (¬ ok e), pow_succ, pow_zero, Rat.one_mul]; exact bad⟩
  | r + 1 => by
    have ih := tries ok d bad β0 o r
    refine ⟨fun f q => ?_, Rat.le_trans (first_le φ _ (fun e => ind (¬ ok e)) (fun _ => ind_nonneg _) bad (x := 0) (avg_le_const fun y => le_of_eq (by rw [← ind_and]; exact ind_neg fun z => z.2 z.1))) ?_⟩
    · have x1 := mul_le_mul_of_nonneg_left (ih.1 f q) β0
      have x2 := mul_le_mul_of_nonneg_left o.2 (avg_nonneg q)
      refine Rat.le_trans (first_le φ _ f q bad (Rat.le_trans (avg_le fun y => Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (ind_le_one _) (q _)) (le_of_eq (Rat.one_mul _))) (d f q))) ?_
      generalize avg f = x at *; generalize avg _ = y at x1 ⊢; keep x1 x2; lin
    · rw [Rat.add_zero, pow_succ, Rat.mul_comm _ β]; exact mul_le_mul_of_nonneg_left ih.2 β0
/-- This bounds the mean of the largest of the values `f (x u) i` over `U` independent samples
`x u`, where each value is at most `d (x u)` and at most 1. -/
theorem worst {X ι : Type} [Finite X] [Nonempty X] {f : X → ι → ℚ} {d : X → ℚ} {ok : X → Prop} {δ δ' δ'' ε β : ℚ} (f1 : ∀ x i, f x i ≤ 1 ∧ f x i ≤ d x) (d0 : ∀ x, 0 ≤ d x) (m : avg d ≤ δ)
    (e : ∀ x, ok x → d x ≤ δ') (p : (Pr fun x => δ'' < d x) ≤ ε) (bad : (Pr fun x => ¬ ok x) ≤ β) (p0 : 0 ≤ δ' ∧ 0 ≤ δ'') (U : ℕ) :
    ∃ D : (Fin U → X) → ℚ, (∀ x, 0 ≤ D x) ∧ (∀ x u i, f (x u) i ≤ D x) ∧ avg D ≤ min (U * δ) (min (δ'' + U * (ε * δ' + β)) (δ' + U * β)) := by
  have z {c η w : ℚ} {g : X → ℚ} (c0 : 0 ≤ c) (g0 : ∀ x, 0 ≤ g x) (q : ∀ x i, f x i ≤ c + g x) (m : avg g ≤ η) (o : c + U * η ≤ w) : ∃ D : (Fin U → X) → ℚ, (∀ x, 0 ≤ D x) ∧ (∀ x u i, f (x u) i ≤ D x) ∧ avg D ≤ w := by
    refine ⟨fun x => c + ∑ u, g (x u), fun x => Rat.add_nonneg c0 (Finset.sum_nonneg fun _ _ => g0 _), fun x u i => Rat.le_trans (q _ i) (Rat.add_le_add_left.2 (Finset.single_le_sum (fun u _ => g0 (x u)) (Finset.mem_univ u))), Rat.le_trans ?_ o⟩
    have each (u : Fin U) : (avg fun x : Fin U → X => g (x u)) = avg g := by
      rw [avg_set u]; simp only [Function.update_self, avg_const]
    rw [avg_add, avg_const, avg_sum]
    simpa [each] using mul_le_mul_of_nonneg_left m U.cast_nonneg
  rw [Rat.min_def]
  split
  · exact z Rat.le_refl d0 (fun x i => by rw [Rat.zero_add]; exact (f1 x i).2) m (le_of_eq (Rat.zero_add _))
  rw [Rat.min_def]
  split
  · refine z (g := fun x => ind (δ'' < d x) * δ' + ind (¬ ok x)) p0.2 (fun x => Rat.add_nonneg (Rat.mul_nonneg (ind_nonneg _) p0.1) (ind_nonneg _)) (fun x i => ?_) ?_ Rat.le_refl
    · obtain ⟨a, b⟩ := f1 x i
      obtain ⟨c, c'⟩ := p0
      by_cases q : ok x <;> by_cases q' : δ'' < d x
      · have := e x q; rw [ind_pos q', ind_neg (not_not_intro q)]; keep this b c'; lin
      · have := Rat.not_lt.1 q'; rw [ind_neg q', ind_neg (not_not_intro q)]; keep this b; lin
      · rw [ind_pos q', ind_pos q]; keep a c c'; lin
      · rw [ind_neg q', ind_pos q]; keep a c'; lin
    · rw [avg_add, avg_mul']
      exact add_le_add (Rat.mul_le_mul_of_nonneg_right p p0.1) bad
  · refine z (g := fun x => ind (¬ ok x)) p0.1 (fun x => ind_nonneg _) (fun x i => ?_) bad Rat.le_refl
    obtain ⟨a, b⟩ := f1 x i
    have c := p0.1
    by_cases q : ok x
    · have := e x q; rw [ind_neg (not_not_intro q)]; keep this b; lin
    · rw [ind_pos q]; keep a c; lin
attribute [local irreducible] In PassesOverlapTest sampleVectors
/-- The secret vectors of the key have weight `t`. Their distribution is at most `c` times the
uniform one, and they fail the overlap test with probability at most 2^-384. -/
theorem keyed {k t : ℕ} {K : OverlapBounds} {s c : ℚ} (dr : RejectionBound (k + k) l t K s) (h8 : 8 ≤ t) (ok : t ≤ k + k ∧ l * t * (k + k) * 268435457 ≤ 2 ^ 64 ∧ s ≤ 1 / 21)
    (hc : 0 ≤ s ∧ 268435457 / 268435456 ≤ c ∧ 268435457 / 268435456 + 268435457 / 268435456 * s * c ≤ c) :
    ∃ W : Samples l t → Fin l → OfWeight (Fin k ⊕ Fin k) t, (∀ x, sampleKey k K x = fun i => (W x i).1) ∧ NearlyUniform c W ∧ (Pr fun x => ¬ PassesOverlapTest K fun i => (W x i).1) ≤ 1 / 2 ^ 384 :=
  have v := vecs8_dom28 h8 ok.1 ok.2.1
  have b := Rat.le_trans (v (fun e => ind (¬ PassesOverlapTest K fun i => (e i).1)) fun _ => ind_nonneg _) (mul_le_mul_of_nonneg_left (dr _ (by rw [Nat.card_sum, Nat.card_fin])) (by decide +kernel))
  ⟨fun x => Scheme.firstPassing (r := 99) (fun e => PassesOverlapTest K fun i => (e i).1) fun i => words8 ok.1 (x i), fun x => first_map (r := 99) (fun (e : Fin l → OfWeight (Fin k ⊕ Fin k) t) i => (e i).1) (PassesOverlapTest K) fun i => words8 ok.1 (x i),
    (tries (fun e => PassesOverlapTest K fun i => (e i).1) v b (Rat.mul_nonneg (by decide +kernel) hc.1) hc.2 99).1, Rat.le_trans (tries (β := 1 / 20) (c := 2) (fun e => PassesOverlapTest K fun i => (e i).1) v
      (Rat.le_trans b (Rat.le_trans (mul_le_mul_of_nonneg_left ok.2.2 (by decide +kernel)) (by decide +kernel))) (by decide +kernel) (by decide +kernel) 99).2 (by decide +kernel)⟩
end ShannonKEM.Slots
