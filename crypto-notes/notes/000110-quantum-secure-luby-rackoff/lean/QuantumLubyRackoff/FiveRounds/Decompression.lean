import Shared.Quantum.Compressed.Transition
import Shared.Quantum.Permutation.Databases
import QuantumLubyRackoff.Method.IdealWorld
import QuantumLubyRackoff.FiveRounds.Spread

/-! # Decompression in the ideal world (Section 10.2)

An ideal state is ψ₀ + ψ₁, where the databases of ψ₁ hold an answer to the query and those of ψ₀ do not. Decompression leaves
ψ₁ alone, and gives each database of ψ₀ a new entry with a uniform answer. -/

noncomputable section
namespace QuantumLubyRackoff.Five
open Matrix Finset Shared.Quantum IdealOracle
open scoped Function
variable {Φ X Y E : Type} [Fintype E] [DecidableEq E] {O : IdealOracle Φ X Y E} {z : X} {t : ℕ} {I J : Finset E}
  {φ ψ : Ket (Finset E)}

/-- The operator E_x, which adds an entry at `z` in uniform superposition over the possible answers. -/
def fill (O : IdealOracle Φ X Y E) (z : X) : Op (Finset E) := spread (extensions (O.forget z))

/-- Like ψ₀, the vector is supported on databases that have at most `t` entries and none at `z`. -/
def Absent (O : IdealOracle Φ X Y E) (z : X) (t : ℕ) (φ : Ket (Finset E)) : Prop :=
  ∀ J, φ J ≠ 0 → O.IsDatabase J ∧ ¬O.Defined z J ∧ #J ≤ t

theorem absent_of_ideal (h : IdealState O z t ψ) : Absent O z t (proj (¬O.Defined z ·) *ᵥ ψ) := fun _ ne =>
  have ⟨new, ne⟩ := of_proj_mulVec_ne_zero ne
  ⟨h.isDatabase ne, new, h.card_le ne⟩

theorem Absent.restrict (h : Absent O z t φ) (P : Finset E → Prop) : Absent O z t (proj P *ᵥ φ) :=
  fun J ne => h J (of_proj_mulVec_ne_zero ne).2

theorem disjoint_extensions : Pairwise (Disjoint on extensions (O.forget z)) := fun _ _ ne =>
  disjoint_left.2 fun _ h h' => ne ((mem_extensions.1 h).1.symm.trans (mem_extensions.1 h').1)

theorem fill_apply (h : I ∈ extensions (O.forget z) J) (φ : Ket (Finset E)) :
    (fill O z *ᵥ φ) I = φ J / (√(#(extensions (O.forget z) J)) : ℝ) := spread_mulVec_of_mem disjoint_extensions h φ

/-- If only the databases in `Q` have extensions in `P`, then the others may be left out. -/
theorem proj_fill_proj {P Q : Finset E → Prop} (h : ∀ J, ∀ I ∈ extensions (O.forget z) J, P I → Q J) (φ : Ket (Finset E)) :
    proj P *ᵥ fill O z *ᵥ proj Q *ᵥ φ = proj P *ᵥ fill O z *ᵥ φ := by
  classical
  ext I
  rw [proj_mulVec, proj_mulVec]
  refine ite_congr rfl (fun hP => sum_congr rfl fun J _ => ?_) fun _ => rfl
  by_cases zero : fill O z I J = 0
  · simp [zero]
  · rw [proj_mulVec, ite_eq_left (h J I (mem_of_spread_ne_zero zero) hP)]

variable [Fintype Y]

theorem exists_answer (h : I ∈ extensions (O.forget z) J) : ¬O.Defined z J ∧ ∃ y, I = insert (O.entry z y) J := by
  have new := (extensions_forget_nonempty.1 ⟨I, h⟩).2
  rw [extensions_forget new, mem_image] at h
  exact ⟨new, h.imp fun _ hy => hy.2.symm⟩

theorem Absent.normSq_fill (h : Absent O z t φ) : normSq (fill O z *ᵥ φ) = normSq φ := by
  rw [fill, normSq_spread disjoint_extensions, ← outcomeProb_true]
  exact outcomeProb_congr φ fun J ne => iff_true_intro (extensions_forget_nonempty.2 ⟨(h J ne).1, (h J ne).2.1⟩)

/-- pC_x ψ = E_x ψ₀ + ψ₁. -/
theorem compress_ideal (h : IdealState O z t ψ) :
    O.compress z *ᵥ ψ = fill O z *ᵥ proj (¬O.Defined z ·) *ᵥ ψ + proj (O.Defined z) *ᵥ ψ := by
  classical
  ext I
  rw [Pi.add_apply]
  by_cases extension : ∃ J, I ∈ extensions (O.forget z) J
  · obtain ⟨J, hI⟩ := extension
    obtain ⟨new, y, rfl⟩ := exists_answer hI
    rw [IdealOracle.compress, h.valid.compress_extension (O.forget_forget z) hI, fill_apply hI, proj_mulVec, proj_mulVec,
      ite_eq_left new, ite_eq_left defined_insert, extensionAmp, Complex.ofReal_inv]
    ring
  · rw [fill, spread_mulVec_of_notMem (not_exists.1 extension), zero_add, proj_mulVec]
    by_cases database : O.IsDatabase I
    · have new : ¬O.Defined z I := fun old => extension ⟨_, mem_extensions_self (forget_ne_iff.2 ⟨database, old⟩)⟩
      rw [compress_mulVec_of_not_defined h.valid database new, ite_eq_right new]
    · rw [compress_mulVec_of_not_isDatabase ψ database, not_not.1 (mt h.isDatabase database), ite_self]

/-- Like ψ₁, the vector is supported on databases that have at most `t` entries, one of them at `z`, and the amplitudes of
the different answers sum to zero (10.2). -/
structure Present (O : IdealOracle Φ X Y E) (z : X) (t : ℕ) (φ : Ket (Finset E)) : Prop where
  defined : ∀ {I}, φ I ≠ 0 → O.Defined z I
  card_le : ∀ {I}, φ I ≠ 0 → #I ≤ t
  sum_eq_zero : ∀ {J}, ¬O.Defined z J → ∑ y, φ (insert (O.entry z y) J) = 0

theorem present_of_ideal (h : IdealState O z t ψ) : Present O z t (proj (O.Defined z) *ᵥ ψ) := by
  classical
  refine ⟨fun ne => (of_proj_mulVec_ne_zero ne).1, fun ne => h.card_le (of_proj_mulVec_ne_zero ne).2, fun {J} new => ?_⟩
  simp only [proj_mulVec, defined_insert, ite_true]
  rw [← validAlong_forget.1 h.valid J new]
  exact (sum_subset (subset_univ _) fun y _ out => not_not.1 fun ne => out (mem_answers.2 (h.isDatabase ne))).symm

theorem sum_normSq_answers_le [DecidablePred fun J => ¬O.Defined z J] (φ : Ket (Finset E)) :
    ∑ J with ¬O.Defined z J, normSq (fun y => φ (insert (O.entry z y) J)) ≤ normSq φ := by
  refine le_of_eq_of_le ((sum_product' _ _ _).symm.trans (sum_image (f := fun I => ‖φ I‖ ^ 2)
    (g := fun p : Finset E × Y => insert (O.entry z p.2) p.1) ?_).symm)
    (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)
  rintro ⟨J, y⟩ hJ ⟨J', y'⟩ hJ' (same : insert (O.entry z y) J = insert (O.entry z y') J')
  have new : ∀ y, O.entry z y ∉ J := not_exists.1 (mem_filter.1 (mem_product.1 hJ).1).2
  have new' : ∀ y, O.entry z y ∉ J' := not_exists.1 (mem_filter.1 (mem_product.1 hJ').1).2
  obtain rfl : y = y' := O.entry_injective z ((mem_insert.1 (same ▸ mem_insert_self _ J)).resolve_right (new' y))
  rw [← erase_insert (new y), same, erase_insert (new' y)]

/-- **Lemma 11.7**, for any property `P` that passes to subsets. Decompression changes the norm of the part outside `P` only
through the new entries that lead out of `P`. -/
theorem norm_outside_compress (h : IdealState O z t ψ) {P : Finset E → Prop} (hereditary : ∀ {I J}, P I → J ⊆ I → P J) :
    |‖proj (¬P ·) *ᵥ O.compress z *ᵥ ψ‖₂ - ‖proj (¬P ·) *ᵥ ψ‖₂| ≤
      ‖proj (¬P ·) *ᵥ fill O z *ᵥ proj P *ᵥ proj (¬O.Defined z ·) *ᵥ ψ‖₂ := by
  classical
  have stays {I J} (hI : I ∈ extensions (O.forget z) J) (outside : ¬P J) : ¬P I ∧ O.Defined z I := by
    obtain ⟨-, y, rfl⟩ := exists_answer hI
    exact ⟨fun inside => outside (hereditary inside (subset_insert _ _)), defined_insert⟩
  have kept (φ : Ket (Finset E)) : proj (¬P ·) *ᵥ fill O z *ᵥ proj (¬P ·) *ᵥ φ = fill O z *ᵥ proj (¬P ·) *ᵥ φ := by
    ext I
    rw [proj_mulVec, ite_eq_left_iff, eq_comm, not_imp_comm]
    intro ne
    obtain ⟨J, hI, hJ⟩ := exists_of_spread_mulVec_ne_zero ne
    exact (stays hI (of_proj_mulVec_ne_zero hJ).1).1
  -- A database outside `P` has all its extensions outside, so their amplitudes still sum to zero.
  have orthogonal (φ : Ket (Finset E)) :
      braket (fill O z *ᵥ proj (¬P ·) *ᵥ φ) (proj (¬P ·) *ᵥ proj (O.Defined z) *ᵥ ψ) = 0 := by
    rw [braket_mulVec_left]
    refine sum_eq_zero fun J _ => mul_eq_zero.2 (or_iff_not_imp_left.2 fun ne => ?_)
    have outside := (of_proj_mulVec_ne_zero (star_ne_zero.1 ne)).1
    rw [← mul_zero ((√(#(extensions (O.forget z) J)) : ℝ) : ℂ)⁻¹, ← h.valid J, mul_sum,
      ← univ_inter (extensions (O.forget z) J), ← sum_ite_mem, univ_inter]
    refine sum_congr rfl fun I _ => ?_
    rw [proj_mulVec, proj_mulVec]
    by_cases hI : I ∈ extensions (O.forget z) J
    · simp [-mem_extensions, fill, spread, hI, stays hI outside]
    · simp [-mem_extensions, fill, spread, hI]
  have same : ‖fill O z *ᵥ proj (¬P ·) *ᵥ proj (¬O.Defined z ·) *ᵥ ψ + proj (¬P ·) *ᵥ proj (O.Defined z) *ᵥ ψ‖₂ =
      ‖proj (¬P ·) *ᵥ ψ‖₂ := by
    rw [norm₂_eq_sqrt, norm₂_eq_sqrt, normSq_add, orthogonal, ((absent_of_ideal h).restrict _).normSq_fill, Complex.zero_re,
      mul_zero, add_zero, normSq, normSq, ← sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun I _ => ?_)
    simp only [proj_mulVec]
    by_cases old : O.Defined z I <;> simp [old]
  rw [← same]
  refine (abs_norm₂_sub_le _ _).trans_eq (congrArg _ ?_)
  rw [compress_ideal h, mulVec_add, add_sub_add_right_eq_sub, sub_eq_iff_eq_add, ← kept, ← mulVec_add, ← mulVec_add,
    proj_mulVec_add_not]

end QuantumLubyRackoff.Five
