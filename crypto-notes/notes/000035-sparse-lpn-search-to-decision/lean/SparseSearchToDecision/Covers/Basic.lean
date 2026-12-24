import SparseSearchToDecision.Samples

/-!
# Covers and closed families (Section 4.2)

In a cover, every position is marked an even number of times. All estimates on covers use only a weaker property, that
no position is marked exactly once. This property passes to a part of a cover, once the positions of the rest are
exempted.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Finset Function

variable {ι κ : Type} {n k t w w' : ℕ} {A A' : ι → Tuple n k} {I : Finset ι}

/-! ## Positions and marks -/

/-- The positions that occur in the tuples `A i` with `i ∈ I`. -/
def positions (A : ι → Tuple n k) (I : Finset ι) : Finset (Fin n) := I.biUnion fun i => univ.image (A i)

theorem mem_positions {v : Fin n} : v ∈ positions A I ↔ ∃ i ∈ I, ∃ e, A i e = v := by simp [positions]

theorem card_positions_le (A : ι → Tuple n k) (I : Finset ι) : #(positions A I) ≤ k * #I :=
  (card_biUnion_le_card_mul _ _ k fun _ _ => card_image_le.trans_eq (card_fin k)).trans_eq (mul_comm _ _)

/-- The number of marked entries that hold the position `v`. -/
def timesMarked (A : ι → Tuple n k) (I : Finset ι) (marked : ι → Finset (Fin k)) (v : Fin n) : ℕ :=
  ∑ i ∈ I, #{e ∈ marked i | A i e = v}

/-- The sum of the key over the marked entries, collected by position. -/
theorem sum_marked (A : ι → Tuple n k) (I : Finset ι) (marked : ι → Finset (Fin k)) (x : Str n) :
    ∑ i ∈ I, ∑ e ∈ marked i, x (A i e) = ∑ v, timesMarked A I marked v * x v := by
  simp only [timesMarked, Nat.cast_sum, sum_mul]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_fiberwise' (marked i) (A i) x]
  simp only [sum_const, nsmul_eq_mul]

/-- A position is not marked exactly once if and only if each of its marks has a partner. -/
theorem timesMarked_ne_one_iff {marked : ι → Finset (Fin k)} {v : Fin n} : timesMarked A I marked v ≠ 1 ↔
    ∀ i ∈ I, ∀ e ∈ marked i, A i e = v → ∃ i' ∈ I, ∃ e' ∈ marked i', A i' e' = v ∧ (i', e') ≠ (i, e) := by
  obtain ⟨marks, count, mem⟩ : ∃ marks : Finset (ι × Fin k), timesMarked A I marked v = #marks ∧
      ∀ i e, (i, e) ∈ marks ↔ i ∈ I ∧ e ∈ marked i ∧ A i e = v := by
    refine ⟨{p ∈ I ×ˢ (univ : Finset (Fin k)) | p.2 ∈ marked p.1 ∧ A p.1 p.2 = v}, ?_, by simp⟩
    rw [card_filter, sum_product]
    refine sum_congr rfl fun i _ => Eq.trans ?_ (card_filter _ _)
    exact congrArg card (by ext; simp)
  rw [count]
  constructor
  · intro not_once i hi e he holds
    have own := (mem i e).2 ⟨hi, he, holds⟩
    obtain ⟨⟨i', e'⟩, partner, other⟩ := exists_mem_ne (lt_of_le_of_ne (card_pos.2 ⟨_, own⟩) not_once.symm) (i, e)
    obtain ⟨hi', he', holds'⟩ := (mem i' e').1 partner
    exact ⟨i', hi', e', he', holds', other⟩
  · intro partners once
    obtain ⟨⟨i, e⟩, rfl⟩ := card_eq_one.1 once
    obtain ⟨hi, he, holds⟩ := (mem i e).1 (mem_singleton_self _)
    obtain ⟨i', hi', e', he', holds', other⟩ := partners i hi e he holds
    exact other (mem_singleton.1 ((mem i' e').2 ⟨hi', he', holds'⟩))

/-! ## Covers and girth -/

theorem isCover_congr (same : ∀ i ∈ I, A i = A' i) : IsCover t A I ↔ IsCover t A' I := by
  have count (marked : ι → Finset (Fin k)) (v : Fin n) :
      ∑ i ∈ I, #{e ∈ marked i | A i e = v} = ∑ i ∈ I, #{e ∈ marked i | A' i e = v} :=
    sum_congr rfl fun i hi => by rw [same i hi]
  simp only [IsCover, count]

theorem isCover_map (f : κ ↪ ι) {J : Finset κ} : IsCover t A (J.map f) ↔ IsCover t (A ∘ f) J := by
  simp only [IsCover, map_nonempty, forall_mem_map, sum_map]
  refine and_congr_right fun _ => ⟨fun ⟨marked, h⟩ => ⟨marked ∘ f, h⟩, fun ⟨marked, h⟩ => ?_⟩
  obtain ⟨extended, rfl⟩ := f.injective.surjective_comp_right marked
  exact ⟨extended, h⟩

/-- A `k`-cover marks all entries, so it can be recognized by counting. -/
theorem isCover_iff_even : IsCover k A I ↔ I.Nonempty ∧ ∀ v, Even (∑ i ∈ I, #{e | A i e = v}) := by
  refine and_congr_right fun _ => ⟨fun ⟨marked, all, even⟩ v => ?_, fun even => ⟨fun _ => univ, by simp, even⟩⟩
  have full (i : ι) (mem : i ∈ I) : marked i = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by simpa using all i mem)
  exact (sum_congr rfl fun i mem => by rw [full i mem] : ∑ i ∈ I, #{e ∈ marked i | A i e = v} =
    ∑ i ∈ I, #{e | A i e = v}) ▸ even v

/-- A `k`-cover is a nonempty family of parities whose sum is zero. -/
theorem isCover_iff_sum_eq_zero : IsCover k A I ↔ I.Nonempty ∧ ∀ x : Str n, ∑ i ∈ I, ∑ e, x (A i e) = 0 := by
  refine isCover_iff_even.trans (and_congr_right fun _ => ⟨fun even x => ?_, fun zero v => ?_⟩)
  · have cancel (v : Fin n) : (timesMarked A I (fun _ => univ) v : F2) = 0 := ZMod.natCast_eq_zero_iff_even.2 (even v)
    exact (sum_marked A I (fun _ => univ) x).trans (by simp only [cancel, zero_mul, sum_const_zero])
  · have unit_vector := (sum_marked A I (fun _ => univ) fun u => if u = v then 1 else 0).symm.trans
      (zero fun u => if u = v then 1 else 0)
    exact (ZMod.natCast_eq_zero_iff_even (n := timesMarked A I (fun _ => univ) v)).1 (by simpa using unit_vector)

theorem GirthAbove.mono (h : GirthAbove t w A) (le : w' ≤ w) : GirthAbove t w' A :=
  fun I cover => le.trans_lt (h I cover)

theorem GirthAbove.comp (h : GirthAbove t w A) {f : κ → ι} (inj : Injective f) : GirthAbove t w (A ∘ f) :=
  fun J cover => (h (J.map ⟨f, inj⟩) ((isCover_map _).2 cover)).trans_eq (card_map _)

/-! ## Closed families -/

/-- **Definition 4.2.** The tuples `A i` with `i ∈ I` are `V`-closed: one can mark at least `t` entries of each, so that
no position outside `V` is marked exactly once. -/
def ClosedOver (t : ℕ) (V : Finset (Fin n)) (A : ι → Tuple n k) (I : Finset ι) : Prop :=
  ∃ marked : ι → Finset (Fin k), (∀ i ∈ I, t ≤ #(marked i)) ∧ ∀ v ∉ V, timesMarked A I marked v ≠ 1

end SparseSearchToDecision
