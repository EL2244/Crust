import QuantumIdealCipher.Oracles.Soundness.Blocks
import Shared.Quantum.Vectors

/-! # The length of a state of the compressed oracle

The amplitudes have been rescaled, so the length is a weighted sum of squares. We only ever measure the part of a state
on small sets. Compression keeps the length of such a part, provided that the part consists of whole blocks
(`mass_compress`). -/

noncomputable section
namespace QuantumIdealCipher.Compressed
open Finset Shared.Quantum

section Block
variable {A : Type} [Fintype A] (x : Option A → ℂ)

/-- The squared length of one block. -/
def blockMass : ℝ := ‖x none‖ ^ 2 + (∑ a, ‖x (some a)‖ ^ 2) / Fintype.card A

theorem blockMass_reflect [Nonempty A] : blockMass (reflect x) = blockMass x := by
  have balanced : ∑ a, (x (some a) - average x) = 0 := Fintype.sum_balance fun a => x (some a)
  have pythagoras (b : ℂ) :
      ∑ a, ‖x (some a) - average x + b‖ ^ 2 = ∑ a, ‖x (some a) - average x‖ ^ 2 + Fintype.card A * ‖b‖ ^ 2 := by
    have expand := normSq_add (fun a => x (some a) - average x) fun _ => b
    rw [re_braket_comm, braket_def, ← mul_sum, balanced] at expand
    simpa [normSq] using expand
  have before := pythagoras (average x)
  simp only [sub_add_cancel] at before
  have ne : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [blockMass, reflect, pythagoras, before]
  field_simp
  ring

end Block

open Classical
variable {σ : Shape} {V R : Type} [Fintype V] {s m : ℕ} {z : Point σ V} {I J : Finset (Entry σ V)}
  {Z Z' : Finset (Entry σ V) → Prop}

/-! ## The oracle alone -/

/-- The factor that makes up for the rescaling. -/
def weight (I : Finset (Entry σ V)) : ℝ := (Fintype.card (σ.Block V) : ℝ)⁻¹ ^ I.card

/-- The squared length of the part of `φ` on the sets in `Z`. -/
def mass (Z : Finset (Entry σ V) → Prop) (φ : Finset (Entry σ V) → ℂ) : ℝ :=
  ∑ I, if Z I then weight I * ‖φ I‖ ^ 2 else 0

/-- The smallest members of the blocks. -/
def bases (s : ℕ) (z : Point σ V) : Finset (Finset (Entry σ V)) := univ.filter fun J => Unmatched z J ∧ J.card < s

theorem mem_bases : J ∈ bases s z ↔ Unmatched z J ∧ J.card < s := by simp [bases]

theorem weight_nonneg (I : Finset (Entry σ V)) : 0 ≤ weight I := pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _

theorem weight_insert {e : Entry σ V} (h : e ∉ J) : weight (insert e J) = weight J / Fintype.card (σ.Block V) := by
  rw [weight, card_insert_of_notMem h, pow_succ, div_eq_mul_inv, weight]

theorem mass_mono (h : ∀ I, Z I → Z' I) (φ : Finset (Entry σ V) → ℂ) : mass Z φ ≤ mass Z' φ := by
  refine sum_le_sum fun I _ => ?_
  have nonneg := weight_nonneg I
  by_cases inside : Z I
  · rw [ite_eq_left inside, ite_eq_left (h I inside)]
  · rw [ite_eq_right inside]
    split_ifs <;> positivity

theorem mass_nonneg (φ : Finset (Entry σ V) → ℂ) : 0 ≤ mass Z φ := by
  refine sum_nonneg fun I _ => ?_
  have nonneg := weight_nonneg I
  split_ifs <;> positivity

theorem mass_inBlock (φ : Finset (Entry σ V) → ℂ) :
    mass (InBlock s z) φ = ∑ J ∈ bases s z, weight J * blockMass fun c => φ (extended z J c) := by
  have blocks : univ.filter (InBlock s z) = (bases s z ×ˢ univ).image fun p => extended z p.1 p.2 := by
    ext I
    simp only [mem_filter, mem_univ, true_and, InBlock, mem_image, mem_product, mem_bases, and_true, Prod.exists,
      and_assoc, eq_comm]
  rw [mass, ← sum_filter, blocks, sum_image, sum_product]
  · refine sum_congr rfl fun J hJ => ?_
    simp only [Fintype.sum_option, extended, weight_insert ((mem_bases.1 hJ).1.notMem _), blockMass, ← mul_sum]
    ring
  · intro p hp q hq same
    obtain ⟨hp, -⟩ := mem_bases.1 (mem_product.1 hp).1
    obtain ⟨hq, -⟩ := mem_bases.1 (mem_product.1 hq).1
    exact Prod.ext_iff.2 (extended_injective hp hq same)

/-- The sets with at most `m` entries, together with the rest of their blocks. -/
def Near (m : ℕ) (z : Point σ V) (I : Finset (Entry σ V)) : Prop := I.card ≤ m ∨ InBlock (m + 1) z I

omit [Fintype V] in
theorem Near.card_le (h : Near m z I) : I.card ≤ m + 1 := by
  rcases h with small | ⟨J, c, -, small, rfl⟩
  · omega
  · exact (card_extended z J c).2.trans small

theorem mass_near (fits : m < s) (φ : Finset (Entry σ V) → ℂ) :
    mass (Near m z) φ = (∑ J ∈ bases (m + 1) z, weight J * blockMass fun c => φ (extended z J c)) +
      mass (fun I => I.card ≤ m ∧ ¬ InBlock s z I) φ := by
  rw [← mass_inBlock, mass, mass, mass, ← sum_add_distrib]
  refine sum_congr rfl fun I _ => ?_
  have up : InBlock (m + 1) z I → InBlock s z I := fun ⟨J, c, hJ, _, eq⟩ => ⟨J, c, hJ, by omega, eq⟩
  have down (small : I.card ≤ m) : InBlock s z I → InBlock (m + 1) z I := by
    rintro ⟨J, c, hJ, -, rfl⟩
    exact ⟨J, c, hJ, Nat.lt_succ_of_le ((card_extended z J c).1.trans small), rfl⟩
  by_cases block : InBlock (m + 1) z I
  · simp [Near, block, up block]
  by_cases small : I.card ≤ m
  · simp [Near, block, small, mt (down small) block]
  · simp [Near, block, small]

theorem mass_compress [Nonempty V] (fits : m < s) (φ : Finset (Entry σ V) → ℂ) :
    mass (Near m z) (compress s z φ) = mass (Near m z) φ := by
  rw [mass_near fits, mass_near fits]
  refine congrArg₂ _ (sum_congr rfl fun J hJ => ?_) (sum_congr rfl fun I _ => ?_)
  · obtain ⟨hJ, small⟩ := mem_bases.1 hJ
    simp only [compress_extended hJ (small.trans_le fits), blockMass_reflect]
  · split_ifs with outside
    · rw [compress_outside outside.2]
    · rfl

/-! ## The oracle together with a register -/

variable [Fintype R]

/-- The length of the part on `Z` of a joint state of the oracle and a register `R`. -/
def length (Z : Finset (Entry σ V) → Prop) (φ : R → Finset (Entry σ V) → ℂ) : ℝ := √(∑ r, mass Z (φ r))

theorem length_nonneg (φ : R → Finset (Entry σ V) → ℂ) : 0 ≤ length Z φ := Real.sqrt_nonneg _

theorem length_sq (φ : R → Finset (Entry σ V) → ℂ) : length Z φ ^ 2 = ∑ r, mass Z (φ r) :=
  Real.sq_sqrt (sum_nonneg fun _ _ => mass_nonneg _)

theorem length_mono (h : ∀ I, Z I → Z' I) (φ : R → Finset (Entry σ V) → ℂ) : length Z φ ≤ length Z' φ :=
  Real.sqrt_le_sqrt (sum_le_sum fun _ _ => mass_mono h _)

/-- The length depends only on the length that the state has at each set. -/
theorem length_congr {φ χ : R → Finset (Entry σ V) → ℂ} (h : ∀ I, normSq (φ · I) = normSq (χ · I)) :
    length Z φ = length Z χ := by
  simp only [length, mass]
  rw [sum_comm, sum_comm (s := (univ : Finset R))]
  refine congrArg _ (sum_congr rfl fun I _ => ?_)
  split_ifs
  · rw [← mul_sum, ← mul_sum]
    exact congrArg _ (h I)
  · rfl

/-- The length of a state in which the oracle is empty. -/
theorem length_eq_of_empty {φ : R → Finset (Entry σ V) → ℂ} (empty : ∀ r I, I.card ≤ m → I ≠ ∅ → φ r I = 0) :
    length (·.card ≤ m) φ = ‖(φ · ∅)‖₂ := by
  rw [norm₂_eq_sqrt]
  refine congrArg _ (sum_congr rfl fun r _ => (Fintype.sum_eq_single ∅ fun I ne => ?_).trans ?_)
  · simp +contextual [empty r I _ ne]
  · simp [weight]

theorem length_sub_comm (φ χ : R → Finset (Entry σ V) → ℂ) : length Z (φ - χ) = length Z (χ - φ) :=
  length_congr fun _ => sum_congr rfl fun _ _ => congrArg (· ^ 2) (norm_sub_rev _ _)

theorem length_add_le (φ χ : R → Finset (Entry σ V) → ℂ) : length Z (φ + χ) ≤ length Z φ + length Z χ := by
  let scaled (φ : R → Finset (Entry σ V) → ℂ) : Ket (R × Finset (Entry σ V)) :=
    fun p => ((if Z p.2 then √(weight p.2) else 0 : ℝ) : ℂ) * φ p.1 p.2
  have euclidean (φ) : length Z φ = ‖scaled φ‖₂ := by
    rw [norm₂_eq_sqrt, normSq, Fintype.sum_prod_type]
    refine congrArg _ (sum_congr rfl fun r _ => sum_congr rfl fun I _ => ?_)
    by_cases inside : Z I <;> simp [scaled, inside, mul_pow, Real.sq_sqrt (weight_nonneg I)]
  have additive : scaled (φ + χ) = scaled φ + scaled χ := funext fun _ => mul_add _ _ _
  rw [euclidean, euclidean, euclidean, additive]
  exact norm₂_add_le _ _

theorem length_triangle (φ χ ω : R → Finset (Entry σ V) → ℂ) :
    length Z (φ - ω) ≤ length Z (φ - χ) + length Z (χ - ω) := by
  simpa using length_add_le (Z := Z) (φ - χ) (χ - ω)

theorem length_le_add (φ χ : R → Finset (Entry σ V) → ℂ) : length Z φ ≤ length Z (φ - χ) + length Z χ := by
  simpa using length_add_le (Z := Z) (φ - χ) χ

end QuantumIdealCipher.Compressed
