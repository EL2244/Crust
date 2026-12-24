import QuantumIdealCipher.Oracles.Soundness.Decompression

/-! # One query: the embedding almost commutes with it

Decompressing the embedded state at `z` gives, up to a small error, a state in which the answer at `z` is conditioned
on. On that state the true query and the compressed one agree exactly (`conditionAll_query`). So the error of a query
is that of two decompressions, one before it and one after it. This takes the place of Lemma 9.4 (d). -/

noncomputable section
namespace QuantumIdealCipher.Compressed
open Finset Shared.Quantum Classical
variable {σ : Shape} {V : Type} [Fintype V] [AddCommGroup V] {s m : ℕ} {z : Point σ V} {δ : ℝ}
  (ψ : Oracle σ V → Ket (σ.Block V)) (φ χ : σ.Block V → Finset (Entry σ V) → ℂ)

local notation "M" => (Fintype.card (σ.Block V) : ℝ)

/-- The embedding of a state of a register `R` that depends on the oracle. -/
def embedAll {R : Type} (ψ : Oracle σ V → Ket R) : R → Finset (Entry σ V) → ℂ := fun r => embed fun O => ψ O r

/-! ## The three factors of a query -/

variable (s z) in
/-- The compression operator, on a joint state of the response register and the oracle. -/
def compressAll : σ.Block V → Finset (Entry σ V) → ℂ := fun y => compress s z (φ y)

variable (s z) in
/-- Adds the stored answer to the response. -/
def addAnswer : σ.Block V → Finset (Entry σ V) → ℂ := fun y I => φ (y + lookup s z I) I

omit [Fintype V] in
theorem addAnswer_sub : addAnswer s z (φ - χ) = addAnswer s z φ - addAnswer s z χ := rfl

theorem respond_eq : respond s z φ = compressAll s z (addAnswer s z (compressAll s z φ)) := rfl

theorem length_compressAll (fits : m < s) : length (Near m z) (compressAll s z φ) = length (Near m z) φ := by
  simp only [length, compressAll, mass_compress fits]

theorem length_compressAll_sub (fits : m < s) :
    length (Near m z) (compressAll s z φ - compressAll s z χ) = length (Near m z) (φ - χ) := by
  rw [← length_compressAll (φ - χ) fits]
  exact congrArg _ (funext fun y => (compress_sub (φ y) (χ y)).symm)

theorem length_addAnswer : length (Near m z) (addAnswer s z φ) = length (Near m z) φ :=
  length_congr fun I => normSq_comp_equiv (φ · I) (Equiv.addRight (lookup s z I))

theorem length_respond (fits : m < s) : length (Near m z) (respond s z φ) = length (Near m z) φ := by
  rw [respond_eq, length_compressAll _ fits, length_addAnswer, length_compressAll _ fits]

/-- A query removes at most one entry. -/
theorem length_respond_le (fits : m < s) : length (·.card ≤ m) (respond s z φ) ≤ length (·.card ≤ m + 1) φ :=
  calc _ ≤ length (Near m z) (respond s z φ) := length_mono (fun _ => .inl) _
    _ = length (Near m z) φ := length_respond φ fits
    _ ≤ _ := length_mono (fun _ => Near.card_le) _

/-! ## The error -/

variable (s z) in
/-- The embedded state, conditioned on the answer at `z`. -/
def conditionAll : σ.Block V → Finset (Entry σ V) → ℂ := fun y => blockwise s z (conditioned (ψ · y) z) 0

variable (z) in
/-- The state after a query at `z` to the true oracle. -/
abbrev queried : Oracle σ V → Ket (σ.Block V) := fun O y => ψ O (y + O.answer z)

/-- Once the answer at `z` is conditioned on, the true query just adds the stored answer. -/
theorem conditionAll_query : conditionAll s z (queried z ψ) = addAnswer s z (conditionAll s z ψ) := by
  funext y I
  by_cases block : InBlock s z I
  swap
  · simp only [conditionAll, addAnswer, blockwise_outside block]
  obtain ⟨J, c, hJ, small, rfl⟩ := block
  simp only [conditionAll, addAnswer, lookup, blockwise_extended hJ small]
  obtain _ | a := c
  · rfl
  simp only [conditioned]
  refine if_congr Iff.rfl ?_ rfl
  refine delta_congr fun J' _ => expect_congr rfl fun O hO => ?_
  simp only [queried, (mem_containing_insert.1 hO).2, Option.getD_some]

theorem length_error_le (nonneg : 0 ≤ δ) (large : 3 * s / M ≤ δ ^ 2) (fits : m < s) :
    length (Near m z) (compressAll s z (embedAll ψ) - conditionAll s z ψ) ≤ δ * length (Near m z) (embedAll ψ) := by
  rw [← Real.sqrt_sq nonneg, length, length, ← Real.sqrt_mul (sq_nonneg δ), mul_sum]
  refine Real.sqrt_le_sqrt (sum_le_sum fun y _ => (mass_error_le _ fits).trans ?_)
  exact mul_le_mul_of_nonneg_right (le_trans (by gcongr) large) (mass_nonneg _)

/-- A query adds two errors of decompression to the distance between the embedded state and the compressed one. -/
theorem length_sub_respond_le (nonneg : 0 ≤ δ) (large : 3 * s / M ≤ δ ^ 2) (fits : m < s) :
    length (Near m z) (embedAll (queried z ψ) - respond s z φ) ≤
      δ * length (Near m z) (embedAll (queried z ψ)) +
        (δ * length (Near m z) (embedAll ψ) + length (Near m z) (embedAll ψ - φ)) := by
  have undone : compressAll s z (respond s z φ) = addAnswer s z (compressAll s z φ) :=
    funext fun _ => compress_compress _
  rw [← length_compressAll_sub _ _ fits, undone]
  refine (length_triangle _ (conditionAll s z (queried z ψ)) _).trans
    (add_le_add (length_error_le _ nonneg large fits) ?_)
  rw [conditionAll_query, ← addAnswer_sub, length_addAnswer]
  refine (length_triangle _ (compressAll s z (embedAll ψ)) _).trans ?_
  rw [length_sub_comm, length_compressAll_sub _ _ fits]
  exact add_le_add (length_error_le ψ nonneg large fits) le_rfl

/-- The lengths `a` and `a'` of the embedded states are not known, but they are within the errors `e` and `e'` of the
length `ν` of the compressed state. -/
theorem error_le_of_lengths {e e' a a' ν : ℝ} (nonneg : 0 ≤ δ) (half : δ ≤ 1 / 2) (pos : 0 ≤ e + ν)
    (before : a ≤ e + ν) (after : a' ≤ e' + ν) (step : e' ≤ δ * a' + (δ * a + e)) :
    e' ≤ (1 + 4 * δ) * e + 4 * δ * ν := by
  refine le_of_mul_le_mul_left ?_ (show 0 < 1 - δ by linarith)
  have slack := mul_nonneg (mul_nonneg nonneg (show 0 ≤ 1 - 2 * δ by linarith)) pos
  linarith [mul_le_mul_of_nonneg_left before nonneg, mul_le_mul_of_nonneg_left after nonneg]

/-- If the state `φ` of the compressed oracle is close to the embedding of the true state `ψ` on the sets with at most
`m + 1` entries, then after a query it is still close on the sets with at most `m` entries. -/
theorem error_respond_le (nonneg : 0 ≤ δ) (half : δ ≤ 1 / 2) (large : 3 * s / M ≤ δ ^ 2) (fits : m < s) :
    length (·.card ≤ m) (embedAll (queried z ψ) - respond s z φ) ≤
      (1 + 4 * δ) * length (·.card ≤ m + 1) (embedAll ψ - φ) + 4 * δ * length (·.card ≤ m + 1) φ := by
  have after := length_le_add (Z := Near m z) (embedAll (queried z ψ)) (respond s z φ)
  rw [length_respond φ fits] at after
  calc _ ≤ length (Near m z) (embedAll (queried z ψ) - respond s z φ) := length_mono (fun _ => .inl) _
    _ ≤ (1 + 4 * δ) * length (Near m z) (embedAll ψ - φ) + 4 * δ * length (Near m z) φ :=
        error_le_of_lengths nonneg half (add_nonneg (length_nonneg _) (length_nonneg _)) (length_le_add _ _) after
          (length_sub_respond_le ψ φ nonneg large fits)
    _ ≤ _ := by gcongr <;> exact length_mono (fun _ => Near.card_le) _

end QuantumIdealCipher.Compressed
