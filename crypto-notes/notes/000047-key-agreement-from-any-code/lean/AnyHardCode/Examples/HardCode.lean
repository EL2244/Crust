import AnyHardCode.Definitions
import Shared.Algebra.Codes.Basic
import Shared.Cryptography.Efficient

/-! # Hardness is not impossible

Nobody can prove that a code is very hard. But a long code can be `T`-hard for a dull reason: a circuit with `T` gates
cannot even read all the rows of a copy. Our code is spanned by a matrix with a single 1. -/

noncomputable section
namespace AnyHardCode.Examples
open Complexity Cryptography LinearCode Finset
open Matrix (single)

/-- A circuit with `s` gates reads at most `2 s` input bits, and one more for each output bit. -/
theorem reads_few_bits {X Y : Type} [Bits X] [Bits Y] [Faithful Y] {f : X → Y} {s : ℕ} (circuit : HasCirc f s) :
    ∃ D : Finset (Idx X), #D ≤ 2 * s + len Y ∧ ∀ x y, (∀ i ∈ D, bit i x = bit i y) → f x = f y := by
  classical
  obtain ⟨t, le, S, gates, outputs⟩ := circuit
  obtain ⟨D, few, wires⟩ : ∃ D : Finset (Idx X), #D ≤ 2 * t ∧
      ∀ w ∈ S, ∃ E : Finset (Idx X), #E ≤ 1 ∧ ∀ x y, (∀ i ∈ D ∪ E, bit i x = bit i y) → w x = w y := by
    clear le outputs
    induction gates with
    | start => exact ⟨∅, le_rfl, by rintro _ (⟨i, rfl⟩ | ⟨c, rfl⟩); exacts [⟨{i}, by simp⟩, ⟨∅, by simp⟩]⟩
    | gate op _ ha hb ih =>
      obtain ⟨D, few, wires⟩ := ih
      obtain ⟨⟨E, one, first⟩, E', one', second⟩ := And.intro (wires _ ha) (wires _ hb)
      refine ⟨D ∪ E ∪ E', by grw [card_union_le, card_union_le]; omega, ?_⟩
      rintro w (rfl | old)
      · exact ⟨∅, Nat.zero_le _, fun x y same => congrArg₂ op (first x y (by grind)) (second x y (by grind))⟩
      · exact (wires w old).imp fun _ h => ⟨h.1, fun x y same => h.2 x y (by grind)⟩
  choose E one depends using fun j => wires _ (outputs j)
  refine ⟨D ∪ univ.biUnion E, ?_, fun x y same => Faithful.inj <| funext fun j => depends j x y (by grind)⟩
  grw [card_union_le, card_biUnion_le_card_mul _ _ 1 fun j _ => one j, few, le, card_univ, card_idx, mul_one]

variable {F : Type} [Field F] {n : ℕ}

/-- So for most rows, one entry of the output does not notice where in that row a single 1 stands. -/
theorem reads_few_rows [Bits F] [Faithful F] {f : Mat F n → Law (Mat F n)} {s : ℕ} (small : HasRandomCirc f s) (i k : Fin n) :
    ∃ rows : Finset (Fin n), #rows ≤ 2 * s + len F ∧
      ∀ r ∉ rows, ∀ j j', (f (single r j 1)).pr (· i k = 0) + (f (single r j' 1)).pr (· i k ≠ 0) = 1 := by
  obtain ⟨coins, -, g, circuit, eq⟩ := small
  obtain ⟨D, few, depends⟩ := reads_few_bits (f := fun p => g p i k)
    (((IsProj.apply (δ := fun _ => F) k).comp (.apply (δ := fun _ => Fin _ → F) i)).comp_circ circuit)
  refine ⟨D.toLeft.image (·.1), card_image_le.trans (card_toLeft_le.trans few), fun r unread j j' => ?_⟩
  have same (ρ) : g (single r j 1, ρ) i k = g (single r j' 1, ρ) i k := depends _ _ <| by
    rintro (⟨i, k, b⟩ | _) read
    · have : r ≠ i := fun h => unread (mem_image.2 ⟨_, mem_toLeft.2 read, h.symm⟩)
      exact congrArg (bit b) (show single r j (1 : F) i k = single r j' 1 i k by simp [this])
    · rfl
  simp [eq, same, Law.pr_not]

/-- Under a mask, the matrix with a single 1 in column `j` spans the same code as row `j` of the mask. -/
theorem ofGenerator_single_mul (r j : Fin n) (h : Mat F n) : ofGenerator (single r j (1 : F) * h) = F ∙ h j := by
  rw [Matrix.single_mul_eq_updateRow_zero, one_smul]
  refine (ofGenerator_le.2 fun i => ?_).antisymm (Submodule.span_mono (Set.singleton_subset_iff.2 ⟨r, Matrix.updateRow_self⟩))
  obtain rfl | other := eq_or_ne i r
  · simp [Matrix.row]
  · rw [Matrix.updateRow_ne other]
    exact zero_mem _

theorem ofGenerator_single (r j : Fin n) : ofGenerator (single r j (1 : F)) = F ∙ (1 : Mat F n) j := by
  rw [← ofGenerator_single_mul r, mul_one]

theorem ne_zero_iff_of_span_eq {v w : Fin n → F} (same : F ∙ v = F ∙ w) (k : Fin n) : v k ≠ 0 ↔ w k ≠ 0 := by
  obtain ⟨c, rfl⟩ := Submodule.span_singleton_eq_span_singleton.1 same
  exact (smul_ne_zero_iff_ne c).symm

/-- All these matrices are copies of one code. -/
theorem single_is_copy (o r j : Fin n) : ∃ h, Unmasks (single o o (1 : F)) (single r j 1) h := by
  refine ⟨(1 : Mat F n).submatrix (Equiv.swap o j) id, ⟨Equiv.swap o j, by simp [Matrix.one_apply, eq_comm]⟩, ?_⟩
  rw [ofGenerator_single_mul, ofGenerator_single]
  exact congr(F ∙ (1 : Mat F n) $(Equiv.swap_apply_left o j))

/-- The mask shows the column of the copy. -/
theorem column_of_unmasks {o r j : Fin n} {h : Mat F n} (unmasks : Unmasks (single o o 1) (single r j 1) h) :
    h o o ≠ 0 ↔ j = o := by
  rw [Unmasks, ofGenerator_single_mul, ofGenerator_single] at unmasks
  simpa [Matrix.one_apply] using ne_zero_iff_of_span_eq unmasks.2 o

/-- For each `T` and each field, some code is `T`-hard. -/
theorem exists_hard [Bits F] [Faithful F] (T : ℕ) : ∃ (n : ℕ) (x : Mat F n), Hard x T := by
  refine ⟨2 * T + len F + 2, single 0 0 1, fun f S circuit solves => Nat.cast_lt.2 <| not_le.1 fun small => ?_⟩
  -- The corner of the mask does not depend on some row `r` of the copy.
  obtain ⟨rows, few, blind⟩ := reads_few_rows circuit 0 0
  obtain ⟨r, -, unread⟩ := exists_mem_notMem_of_card_lt_card (s := rows) (t := univ) (by rw [card_fin]; omega)
  -- But it has to tell whether the 1 in that row is in column 0 or 1.
  have zero := (solves _ (single_is_copy 0 r 0)).trans (Law.pr_mono _ fun _ unmasks => (column_of_unmasks unmasks).2 rfl)
  have one : 2 / 3 ≤ (f (single r 1 1)).pr (· 0 0 = 0) :=
    (solves _ (single_is_copy 0 r 1)).trans (Law.pr_mono _ fun _ unmasks => by simpa using column_of_unmasks unmasks)
  linarith [blind r unread 1 0]

end AnyHardCode.Examples
