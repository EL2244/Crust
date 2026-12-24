import Shared.Quantum.Compressed.Oracle
import QuantumLubyRackoff.Method.Rms

/-! # Databases for a random function

A random function from `C` to `G` has one cell for each input. Zhandry's operator `compression` exchanges the uniform
superposition in a cell with the symbol ⊥, which is `none` here. In a Feistel network the cell that is read next depends on
the values in other cells, so we let an *address* choose it (Section 10.3). -/

noncomputable section
namespace QuantumLubyRackoff
open Matrix Finset Function Shared.Quantum
variable {C V G : Type} [DecidableEq C]

/-! ## One cell -/

section Cell
variable [Fintype G] [DecidableEq G]

/-- The amplitude 1/√N of each value in a uniform superposition. -/
def amplitude (G : Type) [Fintype G] : ℂ := ((√(Fintype.card G))⁻¹ : ℝ)

omit [DecidableEq G] in
theorem norm_amplitude_sq : ‖amplitude G‖ ^ 2 = (Fintype.card G : ℝ)⁻¹ := by simp [amplitude]

theorem compression_apply_none (φ : Ket (Option G)) : (compression G *ᵥ φ) none = amplitude G * ∑ v, φ (some v) := by
  simp [compression, sub_mulVec, ketbra_mulVec, braket_def, Fintype.sum_option, uniformCell, uniformKet, ket_apply,
    amplitude, mul_sum]

theorem compression_apply_some (φ : Ket (Option G)) (v : G) :
    (compression G *ᵥ φ) (some v) = φ (some v) + amplitude G * (φ none - amplitude G * ∑ v, φ (some v)) := by
  simp [compression, sub_mulVec, ketbra_mulVec, braket_def, Fintype.sum_option, uniformCell, uniformKet, ket_apply,
    amplitude, ← mul_sum]
  ring

variable [Nonempty G]

/-- Compressing a cell that holds a value moves only its uniform component. -/
theorem normSq_compression_sub {φ : Ket (Option G)} (h : φ none = 0) :
    normSq (compression G *ᵥ φ - φ) = 2 / Fintype.card G * ‖∑ v, φ (some v)‖ ^ 2 := by
  have : (Fintype.card G : ℝ) ≠ 0 := by simp
  simp only [normSq, Fintype.sum_option, Pi.sub_apply, compression_apply_none, compression_apply_some, h, add_sub_cancel_left,
    sub_zero, zero_sub, norm_mul, norm_neg, mul_pow, norm_amplitude_sq, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

end Cell

/-! ## An operator on the addressed cell -/

variable (C V) in
/-- Chooses a cell of a table, or none, without looking at the contents of that cell. -/
structure Address where
  find : (C → V) → Option C
  stable : ∀ {D c} (v), find D = some c → find (update D c v) = some c

namespace Address

@[simps] def fixed (c : C) : Address C V := ⟨fun _ => some c, fun _ h => h⟩

variable [Fintype C] [Fintype V] [DecidableEq V] (α : Address C V) {c : C}

/-- Applies `U` to the addressed cell, and does nothing if there is none. -/
def act (U : Op V) : Op (C → V) := of fun D => (α.find D).elim (ket D) fun c D' => ∑ v, U (D c) v * ket (update D c v) D'

variable {α}

theorem act_of_none {D : C → V} (h : α.find D = none) (U : Op V) (χ : Ket (C → V)) : (α.act U *ᵥ χ) D = χ D := by
  simp [act, mulVec, dotProduct, h, ket_apply]

theorem act_of_some {D : C → V} (h : α.find D = some c) (U : Op V) (χ : Ket (C → V)) :
    (α.act U *ᵥ χ) D = (U *ᵥ fun v => χ (update D c v)) (D c) := by
  simp only [act, mulVec, dotProduct, of_apply, h, Option.elim, sum_mul]
  rw [sum_comm]
  simp [ket_apply]

theorem act_update {D : C → V} (h : α.find D = some c) (U : Op V) (χ : Ket (C → V)) (v : V) :
    (α.act U *ᵥ χ) (update D c v) = (U *ᵥ fun v => χ (update D c v)) v := by
  simp [act_of_some (α.stable v h)]

variable (α)

/-- The tables fall into blocks, within which only the addressed cell varies. -/
theorem sum_blocks {R : Type} [AddCommMonoid R] (blank : V) (f : (C → V) → R) :
    ∑ D, f D = (∑ D with α.find D = none, f D) + ∑ c, ∑ D with α.find D = some c ∧ D c = blank, ∑ v, f (update D c v) := by
  rw [← sum_fiberwise univ α.find f, Fintype.sum_option]
  refine congrArg _ (sum_congr rfl fun c _ => ?_)
  rw [← sum_product']
  refine sum_nbij' (fun D => (update D c blank, D c)) (fun p => update p.1 c p.2) ?_ ?_ (by simp) ?_ (by simp)
  · exact fun D h => by simp [α.stable _ (mem_filter.1 h).2]
  · exact fun p h => by simp [α.stable _ (mem_filter.1 (mem_product.1 h).1).2.1]
  · exact fun p h => by simp [← (mem_filter.1 (mem_product.1 h).1).2.2]

theorem isUnitary_act [Nonempty V] {U : Op V} (h : IsUnitary U) : IsUnitary (α.act U) := isIsometry_of_normSq fun χ => by
  obtain ⟨blank⟩ := ‹Nonempty V›
  rw [normSq, normSq, α.sum_blocks blank, α.sum_blocks blank fun D => ‖χ D‖ ^ 2]
  congr 1
  · exact sum_congr rfl fun D hD => by rw [act_of_none (mem_filter.1 hD).2]
  · refine sum_congr rfl fun c _ => sum_congr rfl fun D hD => ?_
    simp only [act_update (mem_filter.1 hD).2.1]
    exact h.normSq_mulVec _

end Address

/-! ## Compressing the addressed cell -/

namespace Address
variable [Fintype C] [Fintype G] [DecidableEq G] {α : Address C (Option G)} {χ : Ket (Database C G)} {D : Database C G} {c : C}

/-- Compresses or decompresses the addressed cell. -/
def compress (α : Address C (Option G)) : Op (Database C G) := α.act (compression G)

/-- Decompressing an empty cell puts it in uniform superposition. -/
theorem compress_of_empty (h : α.find D = some c) (empty : ∀ v, χ (update D c (some v)) = 0) :
    (α.compress *ᵥ χ) D = if D c = none then 0 else amplitude G * χ (update D c none) := by
  rw [compress, act_of_some h]
  cases D c <;> simp [compression_apply_none, compression_apply_some, empty]

/-- Compression changes no other cell. -/
theorem exists_of_compress_ne_zero (h : (α.compress *ᵥ χ) D ≠ 0) :
    α.find D = none ∧ χ D ≠ 0 ∨ ∃ c v, α.find D = some c ∧ χ (update D c v) ≠ 0 := by
  rcases found : α.find D with _ | c
  · exact .inl ⟨rfl, by rwa [compress, act_of_none found] at h⟩
  · rw [compress, act_of_some found] at h
    obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero h
    exact .inr ⟨c, v, rfl, right_ne_zero_of_mul hv⟩

/-- In every database of `χ`, the addressed cell holds a value. -/
def Filled (α : Address C (Option G)) (χ : Ket (Database C G)) : Prop := ∀ D c, α.find D = some c → D c = none → χ D = 0

variable [Nonempty G]

theorem isUnitary_compress (α : Address C (Option G)) : IsUnitary α.compress := α.isUnitary_act isUnitary_compression

/-- **Lemma 10.2.** A filled cell is disturbed only as far as it is uniform. -/
theorem Filled.disturbance_eq (h : α.Filled χ) : normSq (α.compress *ᵥ χ - χ) =
    2 / Fintype.card G * ∑ c, ∑ D with α.find D = some c ∧ D c = none, ‖∑ v, χ (update D c (some v))‖ ^ 2 := by
  rw [normSq, α.sum_blocks none, sum_eq_zero fun D hD => by simp [compress, act_of_none (mem_filter.1 hD).2], zero_add]
  simp only [mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun D hD => ?_
  have found := (mem_filter.1 hD).2.1
  simp only [Pi.sub_apply, compress, act_update found]
  exact normSq_compression_sub (φ := fun v => χ (update D c v)) (h _ c (α.stable _ found) (update_self ..))

/-- **Lemma 10.2.** It is hardly disturbed if the other cells leave only `k` possibilities for its value. -/
theorem Filled.disturbance_le (h : α.Filled χ) {k : ℕ}
    (few : ∀ D c, α.find D = some c → D c = none → #{v | χ (update D c (some v)) ≠ 0} ≤ k) :
    normSq (α.compress *ᵥ χ - χ) ≤ 2 * k / Fintype.card G * normSq χ := by
  rw [h.disturbance_eq, mul_div_right_comm, mul_assoc, normSq, α.sum_blocks none fun D => ‖χ D‖ ^ 2, mul_add]
  refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (by positivity) ?_) (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun c _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun D hD => ?_
  rw [← sum_filter_ne_zero, Fintype.sum_option]
  refine (norm_sum_sq_le _ _).trans (mul_le_mul (mod_cast few D c (mem_filter.1 hD).2.1 (mem_filter.1 hD).2.2) ?_
    (by positivity) (by positivity))
  exact le_add_of_nonneg_of_le (by positivity) (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity)

end Address

/-! ## Decompressing the cells of a fixed function, one after another -/

variable [Fintype C] [Fintype G] [DecidableEq G] {f : C → G} {S : Finset C}

/-- The table of `f`, with the cells outside `S` compressed. -/
def compressedOutside (f : C → G) (S : Finset C) : Ket (Database C G) :=
  fun D => ∏ c, (if c ∈ S then ket (some (f c)) else compression G *ᵥ ket (some (f c))) (D c)

theorem compressTable_mulVec_ket (f : C → G) : compressTable C G *ᵥ ket f = compressedOutside f ∅ := by
  ext D
  simp [compressTable, compressValue, tensorPi_apply, compressedOutside, mul_basisMap]

theorem eq_of_compressedOutside_ne_zero {D : Database C G} (h : compressedOutside f S D ≠ 0) : ∀ c ∈ S, D c = some (f c) := by
  intro c hc
  by_contra ne
  exact h (prod_eq_zero (mem_univ c) (by rw [ite_eq_left hc, ket_of_ne ne]))

/-- If the cells in `S` determine the address, then one more cell is decompressed. -/
theorem Address.compress_compressedOutside [Nonempty G] (α : Address C (Option G)) {c : C} (new : c ∉ S)
    (determined : ∀ D : Database C G, (∀ c ∈ S, D c = some (f c)) → α.find D = some c) :
    α.compress *ᵥ compressedOutside f S = compressedOutside f (insert c S) := by
  ext D
  by_cases found : α.find D = some c
  · have factor : (fun v => compressedOutside f S (update D c v)) =
        (∏ e ∈ univ.erase c, (if e ∈ insert c S then ket (some (f e)) else compression G *ᵥ ket (some (f e))) (D e)) •
          compression G *ᵥ ket (some (f c)) := by
      ext v
      rw [compressedOutside, ← prod_erase_mul _ _ (mem_univ c), ite_eq_right new, update_self]
      exact congrArg (· * _) (prod_congr rfl fun e he => by simp [ne_of_mem_erase he])
    rw [compress, act_of_some found, factor, mulVec_smul, mulVec_mulVec, compression_mul_self, one_mulVec, compressedOutside,
      ← prod_erase_mul _ _ (mem_univ c), ite_eq_left (mem_insert_self c S)]
    rfl
  · rw [not_not.1 fun h => found (determined D fun e he => eq_of_compressedOutside_ne_zero h e (mem_insert_of_mem he))]
    by_contra ne
    rcases exists_of_compress_ne_zero ne with ⟨-, h⟩ | ⟨e, v, he, h⟩
    · exact found (determined D (eq_of_compressedOutside_ne_zero h))
    · exact found (by rw [he, ← α.stable v he, determined _ (eq_of_compressedOutside_ne_zero h)])

end QuantumLubyRackoff
