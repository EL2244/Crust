import LargestThresholdRows
/-! The converse half of Lemma 1(a), Lemma 12, and the first level of the wallet proof as an instance: the number of bad challenges lies between 156453 and 2^52. -/
open Finset Polynomial Classical
namespace CorrAgreeCount
variable {F ι : Type} [Field F] [Fintype ι]

theorem set_of_bad [Fintype F] {w f g : ι → F} {D A : ℕ} {z : F} {p : F[X]} (h : Bad w f g D A z p) :
    LeafProofGame.Bad (RS w D) A f g z := by
  obtain ⟨d, a, n⟩ := h
  refine ⟨_, a, mem_agree.2 ⟨p, d, fun i hi => by simpa using hi⟩, fun ⟨h0, h1⟩ => n ?_⟩
  obtain ⟨p0, d0, e0⟩ := mem_agree.1 h0
  obtain ⟨p1, d1, e1⟩ := mem_agree.1 h1
  exact ⟨p0, p1, d0, d1, fun i hi => ⟨e0 i (by simpa using hi), e1 i (by simpa using hi)⟩⟩

/-- Lemma 12: each spoiled position makes one challenge bad. -/
theorem spoiled {w : ι → F} (hw : Function.Injective w) {D A : ℕ} (hA : D + 2 ≤ A) (U : Finset ι)
    (hU : #U + A = Fintype.card ι + 1) (ζ : ι → F) {i : ι} (hi : i ∈ U) :
    Bad w (fun j => if j ∈ U then -ζ j else 0) (fun j => if j ∈ U then 1 else 0) D A (ζ i) 0 := by
  have c : #(univ \ U) + 1 = A := by rw [card_univ_diff]; have := card_le_univ U; omega
  refine ⟨by simp, ?_, fun ⟨p0, p1, _, d1, h⟩ => ?_⟩
  · rw [← c, ← card_insert_of_notMem (show i ∉ univ \ U by simp [hi])]
    refine card_le_card fun j hj => ?_
    rcases mem_insert.1 hj with rfl | hj
    · simp [hi]
    · simp [(mem_sdiff.1 hj).2]
  · have z : p1 = 0 := by
      apply eq_of_natDegree_lt_card_of_eval_eq' _ _ ((univ \ U).image w)
      · intro x hx
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
        have := (h j (by simp [(mem_sdiff.1 hj).2])).2
        simpa [(mem_sdiff.1 hj).2] using this
      · rw [card_image_of_injective _ hw]; simp only [natDegree_zero]; omega
    have := (h i (by simp [hi])).2
    simp [z, hi] at this

theorem lower_bound [Fintype F] {w : ι → F} (hw : Function.Injective w) {D A : ℕ} (hA : D + 2 ≤ A) (hn : A ≤ Fintype.card ι) :
    ∃ f g : ι → F, Fintype.card ι - A + 1 ≤ #{z | LeafProofGame.Bad (RS w D) A f g z} := by
  obtain ⟨U, -, c⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := Fintype.card ι - A + 1) (by rw [card_univ]; omega)
  refine ⟨fun j => if j ∈ U then -w j else 0, fun j => if j ∈ U then 1 else 0, ?_⟩
  rw [← c, ← card_image_of_injective U hw]
  refine card_le_card fun z hz => ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
  exact mem_filter.2 ⟨mem_univ _, set_of_bad (spoiled hw hA U (by omega) w hi)⟩

/-- The first level at P1 over a field of 2^192 elements, any number of rows. -/
theorem first_level : ∃ (F : Type) (_ : Field F) (_ : Fintype F) (w : Fin 196608 → F), Fintype.card F = 2 ^ 192 ∧ Function.Injective w ∧
    (∀ (s : ℕ) (f g : Fin s → Fin 196608 → F), #{z | LeafProofGame.BadI (RS w 8191) 40156 f g z} * 2 ^ 140 ≤ Fintype.card F) ∧
    ∃ f g, 156453 ≤ #{z | LeafProofGame.Bad (RS w 8191) 40156 f g z} := by
  have := Fintype.ofFinite (GaloisField 2 192)
  have q : Fintype.card (GaloisField 2 192) = 2 ^ 192 := by rw [← Nat.card_eq_fintype_card, GaloisField.card 2 192 (by norm_num)]
  obtain ⟨w⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 196608) (β := GaloisField 2 192) (by rw [q, Fintype.card_fin]; norm_num)
  refine ⟨_, _, _, w, q, w.injective, fun s f g => ?_, by simpa using lower_bound w.injective (D := 8191) (A := 40156) (by norm_num) (by simp)⟩
  have := interleaved_count 2 w.injective (D := 8191) (A := 40156) (m := 933) (B := 4573) (H := 2739233) (by norm_num) (by simp)
    (by rw [Fintype.card_fin]; exact big1.1) (by rw [Fintype.card_fin, q]; decide +kernel) f g
  rw [Fintype.card_fin] at this
  rw [q]; exact (Nat.mul_le_mul_right _ this).trans (by decide +kernel)

/-- Without the counting inequality the bound is false. -/
example : ¬ ∀ (w f g : Fin 3 → ZMod 3) (_ : Function.Injective w) (Z : Finset (ZMod 3)), (∀ z ∈ Z, ∃ q, Bad w f g 0 2 z q) →
    #Z ≤ (0 * c1 3 0 2 0 + 0 * c2 3 0 2) / (2 - 0) := fun h => by
  have := h (fun i => (i : ℕ)) _ _ (by decide) {0} fun z hz => ⟨0, by
    rw [mem_singleton.1 hz]; exact spoiled (w := fun i : Fin 3 => ((i : ℕ) : ZMod 3)) (by decide) (D := 0) (A := 2) le_rfl {0, 1} (by decide) (fun _ => 0) (i := 0) (by decide)⟩
  simp at this
#print axioms set_of_bad
#print axioms lower_bound
#print axioms first_level
end CorrAgreeCount
