import QuantumEvenMansour.BadKeys.Rule
import QuantumEvenMansour.BadKeys.Growth
import QuantumEvenMansour.BadKeys.Stash
import QuantumEvenMansour.BadKeys.Sparse

/-! # A key is bad if one of its chains does not fit (Definition 11.8)

The two requirements on the bad keys are two properties of the stash. What is outside it fits, so at most `L` other keys
have a long chain at one point. It only grows, and its size is the overflow, so a random new entry makes few keys bad. -/

noncomputable section
namespace QuantumEvenMansour.BadKeys
open Finset Blocks
open Function (Injective)
open Fintype (card)
variable {ρ X Key : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Key] [DecidableEq Key]
  {w L n t m : ℕ} {k : Key → ℕ → X}

/-- The keys that have an item in the stash. -/
def badKeys (w L : ℕ) (k : Key → ℕ → X) (I : ℕ → Table X) : Finset Key :=
  (stash endpoints L (items w k I) (closed w I)).image Prod.fst

theorem badKeys_empty (hw : 3 ≤ w) (K : Key) : K ∉ badKeys w L k fun _ => ∅ := fun bad => by
  obtain ⟨a, mem, -⟩ := mem_image.1 bad
  obtain ⟨z, chain⟩ := mem_items.1 (stash_subset _ _ _ _ mem)
  simpa using chain.1 1 one_pos hw

theorem badKeys_mono {I J : ℕ → Table X} (sub : ∀ i, J i ⊆ I i) : badKeys w L k J ⊆ badKeys w L k I :=
  image_subset_image (stash_mono _ _ (items_mono fun i _ _ => sub i) (closed_mono sub))

/-- Each new bad key raises the overflow. -/
theorem card_new_badKeys_le {I J : ℕ → Table X} (sub : ∀ i, J i ⊆ I i) :
    (#(badKeys w L k I \ badKeys w L k J) : ℤ) ≤ nullity w L k I - nullity w L k J := by
  rw [nullity, nullity, ← card_stash, ← card_stash,
    ← card_sdiff_add_card_eq_card (stash_mono endpoints L (items_mono fun i _ _ => sub i) (closed_mono sub)),
    Nat.cast_add, add_sub_cancel_right, Nat.cast_le]
  refine (card_le_card fun K mem => ?_).trans (card_image_le (f := Prod.fst))
  obtain ⟨a, stashed, rfl⟩ := mem_image.1 (mem_sdiff.1 mem).1
  exact mem_image_of_mem _ (mem_sdiff.2 ⟨stashed, fun old => (mem_sdiff.1 mem).2 (mem_image_of_mem _ old)⟩)

variable [Nonempty Key]

/-- Part (a) of Proposition 11.3: a key with a long chain at `x` is bad, or uses one of the `L` places in the bucket `x`. -/
theorem pr_long_le (hw : 2 ≤ w) (I : ℕ → Table X) (x : Point ℕ X) :
    ((unif Key).pr fun K => K ∉ badKeys w L k I ∧ Long w I (k K) x) ≤ L / card Key := by
  have one : #(insert x.2 (closed w I) \ closed w I) ≤ 1 :=
    (card_le_card fun b mem => mem_singleton.2 ((mem_insert.1 (mem_sdiff.1 mem).1).resolve_right (mem_sdiff.1 mem).2)).trans
      (card_singleton x.2).le
  have stored := (card_image_le (f := Prod.fst)).trans <|
    (card_confined_le endpoints L (items w k I) (closed w I) _).trans ((Nat.mul_le_mul_left L one).trans (mul_one L).le)
  refine le_trans ?_ (div_le_div_of_nonneg_right (Nat.cast_le.2 stored) (Nat.cast_nonneg _))
  rw [← pr_unif_mem]
  refine Law.pr_mono _ fun K ⟨good, long⟩ => ?_
  obtain ⟨a, mem, rfl, confined⟩ := exists_item_of_long hw long
  exact mem_image_of_mem _ (mem_filter.2 ⟨mem_sdiff.2 ⟨mem, fun h => good (mem_image_of_mem _ h)⟩, confined⟩)

variable [Fintype ρ] [DecidableEq ρ] {round : ℕ → ρ}

omit [Fintype X] [AddCommGroup X] [Fintype ρ] in
theorem exists_adds (distinct : ∀ i < w, ∀ j < w, round i = round j → i = j) (x : Point ρ X) (J : Database ρ X) :
    ∃ j, ∀ y, Adds w j (entry x.2 y) (fun i => J (round i)) fun i => extend x J y (round i) := by
  obtain ⟨j, place⟩ : ∃ j, ∀ i < w, (i = j ↔ round i = x.1) := by
    by_cases inside : ∃ j < w, round j = x.1
    · obtain ⟨j, hj, here⟩ := inside
      exact ⟨j, fun i hi => ⟨fun h => h ▸ here, fun h => distinct i hi j hj (h.trans here.symm)⟩⟩
    · exact ⟨w, fun i hi => iff_of_false hi.ne fun h => inside ⟨i, hi, h⟩⟩
  refine ⟨j, fun y i hi e => ?_⟩
  by_cases here : round i = x.1 <;> simp [place i hi, extend, here, or_comm]

/-- If at most `m` buckets are full, a random new entry makes `L + 2 t m / N` keys bad on average. -/
theorem new_badKeys_le (hw : 4 ≤ w) (distinct : ∀ i < w, ∀ j < w, round i = round j → i = j)
    (injective : ∀ i, 0 < i → i < w → Injective (k · i)) (few : Few X t) (le : t ≤ m) {x : Point ρ X} {J : Database ρ X}
    (base : IsBase x J) (bounded : Bounded t J) {full : Finset (Bool × X)} (size : #full ≤ m)
    (room : HasRoom endpoints L (items w k fun i => J (round i)) (closed w fun i => J (round i)) full) :
    overAnswers x J (fun I => (unif Key).pr fun K =>
      K ∈ (badKeys w L k fun i => I (round i)) ∧ K ∉ badKeys w L k fun i => J (round i)) ≤
      (L + 2 * t * m / card X) / card Key := by
  obtain ⟨j, adds⟩ := exists_adds distinct x J
  obtain ⟨G, total, growth⟩ :=
    nullity_growth hw injective (I := fun i => J (round i)) (fun i => bounded _) room size le j x.2 (free x.2 (J x.1))
  refine (overAnswers_le few bounded (c := L / card Key) (S := t * m / card Key) (fun y => G y / card Key) (by positivity)
    (fun y hy => ?_) ?_).trans (le_of_eq (by ring))
  · have new := card_new_badKeys_le (w := w) (L := L) (k := k) fun i => le_extend x J y (round i)
    have grows := growth y _ (fun i => (bounded_extend bounded base hy _).1) (adds y)
    rw [Law.pr_congr _ fun K => mem_sdiff.symm, pr_unif_mem, ← add_div, ← Nat.cast_add]
    exact div_le_div_of_nonneg_right (Nat.cast_le.2 (by omega)) (Nat.cast_nonneg _)
  · rw [← sum_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast total) (Nat.cast_nonneg _)

/-- Proposition 11.3 for one interval, given that a sparse database fills at most `m` buckets. -/
theorem isBadRule_cuckoo (hw : 4 ≤ w) (size : card X = 2 ^ n) (hn : 1 ≤ n) (few : Few X t)
    (distinct : ∀ i < w, ∀ j < w, round i = round j → i = j) (injective : ∀ i, 0 < i → i < w → Injective (k · i))
    (room : ∀ I, Tame w n t k I → ∃ full, #full ≤ m ∧ HasRoom endpoints L (items w k I) (closed w I) full) (le : t ≤ m) :
    IsBadRule w round k t ((L + 2 * t * m / card X + 16 * w) / card Key)
      fun I K => K ∈ badKeys w L k fun i => I (round i) := by
  refine ⟨badKeys_empty (by omega), fun le bad => badKeys_mono (fun i => le _) bad, fun I _ x => ?_, ?_⟩
  · refine (pr_long_le (by omega) _ x).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    rw [add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  -- If some inner round is not sparse, we allow all the keys to turn bad.
  let inner := {i ∈ range w | 0 < i ∧ i + 1 < w}
  have usual : (0 : ℝ) ≤ (L + 2 * t * m / card X) / card Key := by positivity
  refine ⟨fun I => (L + 2 * t * m / card X) / card Key + ∑ i ∈ inner, dense n (k · i) (k · (i + 1)) (I (round i)),
    fun I => add_nonneg usual (sum_nonneg fun _ _ => dense_nonneg _),
    fun I J le => add_le_add le_rfl (sum_le_sum fun _ _ => dense_mono (le _)), fun x J base bounded => ?_,
    fun ι _ h reach => ?_⟩
  · by_cases sparse : ∀ i ∈ inner, Sparse n (k · i) (k · (i + 1)) (J (round i))
    · obtain ⟨full, few_full, has_room⟩ := room (fun i => J (round i)) ⟨injective, fun i => bounded _,
        fun i h0 h1 => sparse i (mem_filter.2 ⟨mem_range.2 (by omega), h0, h1⟩), hn,
        size ▸ le_trans (by nlinarith) few⟩
      exact le_add_of_le_of_nonneg (new_badKeys_le hw distinct injective few le base bounded few_full has_room)
        (sum_nonneg fun _ _ => dense_nonneg _)
    simp only [not_forall] at sparse
    obtain ⟨i, mem, not_sparse⟩ := sparse
    refine le_add_of_nonneg_of_le usual (le_trans ?_ (single_le_sum (fun _ _ => dense_nonneg _) mem))
    exact (overAnswers_le few bounded (c := 1) (S := 0) (fun _ => 0) le_rfl (fun _ _ => by simpa using Law.pr_le_one _ _)
      (by simp)).trans (by simp [dense, not_sparse])
  have keys : (card Key : ℝ) ≤ card X := Nat.cast_le.2 (Fintype.card_le_of_injective _ (injective 1 one_pos (by omega)))
  have rare : ∀ i ∈ inner, ∑ I, dense n (k · i) (k · (i + 1)) (I (round i)) * sqLen (h I) ≤ 16 / card Key := fun i mem =>
    have ⟨h0, h1⟩ := (mem_filter.1 mem).2
    (weight_dense_le size (injective i h0 (by omega)) (injective (i + 1) (by omega) h1) few reach _).trans
      (div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.2 Fintype.card_pos) keys)
  simp only [add_mul _ _ (sqLen _), sum_add_distrib, sum_mul]
  rw [← mul_sum, sum_comm, add_div _ (16 * (w : ℝ))]
  refine add_le_add (mul_le_of_le_one_right usual reach.sum_sqLen_le) ((sum_le_sum rare).trans ?_)
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]
  ring

end QuantumEvenMansour.BadKeys
