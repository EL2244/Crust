import ShannonKEM.Background.TermOfSum
import ShannonKEM.Specification.Sampler.FirstPassingDraw
/-! This file proves two counting lemmas about `n` indices, which stand for the inner blocks. By
`aside`, any `d ≤ n` of them can be set aside so that none has a greater value than a block that is
kept, by choosing those of least value. The lemma `grouped` bounds a sum over candidates by grouping
them according to the number of blocks in which they differ. -/
noncomputable section
namespace ShannonKEM.Tables
open Classical Counting
variable {C : Type} {n : ℕ}
theorem some_of {p : Fin n → Prop} (h : 0 < cn p) : ∃ i, p i :=
  nonempty_subtype.1 (Nat.card_pos_iff.1 h).1
/-- For every `d ≤ n`, one can set aside `d` inner blocks with the least values of `f` and keep the
others. -/
theorem aside (f : Fin n → ℕ) : ∀ d, d ≤ n → ∃ kept : Fin n → Prop, (cn fun i => ¬ kept i) = d ∧ ∀ i j, ¬ kept i → kept j → f i ≤ f j
  | 0, _ => ⟨fun _ => True, by rw [cn_not, cn_true, Nat.card_fin, Nat.sub_self], fun _ _ q => absurd trivial q⟩
  | d + 1, h => by
    obtain ⟨k, e, o⟩ := aside f d (by omega)
    obtain ⟨i, hi⟩ := some_of (p := k) (by rw [cn_not, Nat.card_fin] at e; omega)
    obtain ⟨r, r1, r2⟩ : ∃ r, k r ∧ ∀ j, k j → f r ≤ f j :=
      Set.exists_min_image {j | k j} f (Set.toFinite _) ⟨i, hi⟩
    refine ⟨fun i => k i ∧ i ≠ r, ?_, fun i j p q => ?_⟩
    · have one : (cn fun i => i = r) = 1 := Nat.card_unique
      rw [cn_split _ k, cn_congr (q := fun i => i = r) fun i => ⟨fun w => byContradiction fun z => w.2 ⟨w.1, z⟩, fun w => ⟨w ▸ r1, fun z => z.2 w⟩⟩,
        cn_congr (p := fun i => ¬ k i ∧ ¬ (k i ∧ i ≠ r)) (q := fun i => ¬ k i) fun i => ⟨(·.1), fun w => ⟨w, fun z => w z.1⟩⟩, one, e, Nat.add_comm]
    · by_cases w : k i
      · rw [show i = r from byContradiction fun z => p ⟨w, z⟩]; exact r2 j q.1
      · exact o i j w q.1
/-- A sum over the candidates `c` in `S` is bounded by grouping them according to the number of
inner blocks in which they differ, where `W c` is the set of these blocks. -/
theorem grouped [Fintype C] (S : C → Prop) (W : C → Fin n → Prop) (cf : ℕ → ℕ) {Z : ℕ → ℚ} (Z0 : ∀ w, 0 ≤ Z w) (h : ∀ V : Fin n → Prop, (cn fun c => S c ∧ ∀ i, W c i ↔ V i) ≤ cf (cn V)) :
    (∑ c, ind (S c) * Z (cn (W c))) ≤ ∑ w ∈ Finset.range (n + 1), (Nat.choose n w * cf w : ℕ) * Z w := by
  have size (V : Finset (Fin n)) : cn (· ∈ V) = V.card := Nat.card_eq_finsetCard V
  calc _ = ∑ c, ∑ V : Finset (Fin n), ind (S c ∧ ∀ i, W c i ↔ i ∈ V) * Z V.card := by
        refine Fintype.sum_congr _ _ fun c => ?_
        rw [Fintype.sum_eq_single (Finset.univ.filter (W c)), ← size]
        · simp
        · intro V ne
          rw [ind_neg fun q => ne (by ext i; simp [q.2]), zero_mul]
    _ ≤ ∑ V : Finset (Fin n), cf V.card * Z V.card := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun V _ => ?_
        rw [← Finset.sum_mul, ← cn_eq, ← size]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (h (· ∈ V))) (Z0 _)
    _ = _ := by
        rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card fun w => cf w * Z w]
        simp [mul_assoc]
end ShannonKEM.Tables
