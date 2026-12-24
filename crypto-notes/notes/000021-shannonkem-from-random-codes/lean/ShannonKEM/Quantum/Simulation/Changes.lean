import ShannonKEM.Quantum.Simulation.Freezing
import ShannonKEM.Quantum.Simulation.RowChanges
import ShannonKEM.Quantum.Games.Hybrids
/-!
# The changes are linear in the input of a test

Once the stream and the masks of a challenge are fixed, a slot step adds to each row a constant and a
fixed sum of the vectors of its input. This is why runs with recombined inputs have almost the same rows.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function Params
variable {P : Params} {seed : Seed} {q : Bits P.HashInput} {Δ : Changes P}

/-- Bit `p` of a row, or 0 beyond its end. -/
def rowBit (v : Bits (Fin P.k ⊕ Fin P.ℓA)) (p : ℕ) : Bit :=
  if p < P.k then bitAt (v ∘ inl) p else bitAt (v ∘ inr) (p - P.k)

variable (P) in
theorem rowBit_cases (p : ℕ) : (P.k + P.ℓA ≤ p ∧ ∀ v, rowBit (P := P) v p = 0) ∨
    ∃ r : Fin P.k ⊕ Fin P.ℓA, (finSumFinEquiv r).1 = p ∧ ∀ v, rowBit v p = v r := by
  by_cases first : p < P.k
  · exact .inr ⟨inl ⟨_, first⟩, rfl, fun _ => (ite_eq_left first).trans (bitAt_of_lt _ first)⟩
  by_cases second : p - P.k < P.ℓA
  · exact .inr ⟨inr ⟨_, second⟩, show P.k + (p - P.k) = p by omega,
      fun _ => (ite_eq_right first).trans (bitAt_of_lt _ second)⟩
  · exact .inl ⟨by omega, fun _ => (ite_eq_right first).trans (dite_eq_right second)⟩

/-- The number of the row for which an input asks. -/
abbrev rowNumber (q : Bits P.HashInput) : ℕ := blockOf q % 2 ^ 32

/-- The number of the block of that row. -/
abbrev blockNumber (q : Bits P.HashInput) : ℕ := blockOf q / 2 ^ 32

/-- Only the matrix and the slot strings change. -/
def Confined (Δ : Changes P) : Prop := ∀ i, P.k + P.slots ≤ i → Δ i = 0

theorem IsRowInput.change (row : IsRowInput seed q) (Δ : Changes P) (o : Fin 1088) :
    addToRows 0 seed Δ q o = rowBit (Δ (rowNumber q)) (1088 * blockNumber q + o) := by
  rw [addToRows, ite_eq_left row.1, Pi.zero_apply, zero_add]
  rfl

theorem Confined.no_change (h : Confined Δ) (other : ¬ IsRowInput seed q) : addToRows 0 seed Δ q = 0 := by
  funext o
  obtain zero | ⟨fields, block, r, bit⟩ := addToRows_bit seed q o
  · exact zero Δ
  · exact (bit Δ).trans (congrFun (h _ (Nat.le_of_not_lt fun row => other ⟨fields, row, block⟩)) r)

theorem confined_matrixChanges (H : P.Hash) (seed A) : Confined (matrixChanges H seed A) :=
  fun _ _ => dite_eq_right (by omega)

theorem confined_plantChanges (H : P.Hash) (seed A y x v) : Confined (plantChanges H seed A y x v) := by
  intro i hi
  rw [plantChanges, Pi.add_apply, confined_matrixChanges H seed A i hi, zero_add, slotChanges,
    dite_eq_right fun h => by have := h.2.1; omega]

/-- The changes of a key step, as a function of its input. -/
def keyStepChanges (H : P.Hash) (seed : Seed) (data : Bits P.KeyData) : Changes P :=
  matrixChanges H seed fun c r => data (inl (c, r))

/-- The changes of a slot step, for the challenge with the point `x`. -/
def slotStepChanges (H : P.Hash) (seed : Seed) (x : P.Point) (data : Bits P.SlotData) : Changes P :=
  plantChanges H seed (fun c r => data (inl (inl r, c))) (fun p => data (inl (inr p.1, p.2))) x
    fun s r => data (inr (s, r))

/-- Where the input of a slot step has bit `r` of one of its vectors. -/
def slotPosition (r : Fin P.k ⊕ Fin P.ℓA) : Fin P.k ⊕ Fin P.slots → P.SlotData :=
  Sum.map (fun c => (r, c)) fun s => (s, r)

/-- A remainder depends on the matrix and the public key only through the sender's syndrome. -/
theorem remainder_linear (size : P.k + P.ℓA ≤ 2 ^ 24 ∧ P.k + P.slots ≤ 2 ^ 32) (H : P.Hash) (seed)
    (x : P.Point) (s : Fin P.slots) : ∃ (c : Bits _) (z : Bits (Fin P.k)), ∀ A y r,
    remainder (withMatrix H seed A) seed (encrypt (withMatrix H seed A) (seed ⧺ y) x) s r =
      c r + ∑ j, z j * r.elim (A j) fun i => y (i, j) := by
  obtain ⟨stream, same⟩ : ∃ stream, ∀ A, coins (withMatrix H seed A) seed x = stream :=
    ⟨coins H seed x, fun A => by
      rw [withMatrix, coins_congr (agree_addToRows H seed _ 5) (agree_addToRows H seed _ 6)]⟩
  have masked (A) : Agree 2 (withMatrix H seed A) H := agree_addToRows H seed _ 2
  have strings (A) {s : ℕ} (hs : s < P.slots) :
      row (withMatrix H seed A) seed (P.k + s) = row H seed (P.k + s) := by
    rw [withMatrix, row_addToRows _ _ _ size.1 (by omega), dite_eq_right (by omega), add_zero]
  have parts (H : P.Hash) (pk) (j : Fin P.ℓB) : component (encryptWith H pk x stream) j =
      let slot := P.code.selectedSlot (masks H (slice stream 320)) (x ∘ inr) j
      syndrome (extendedMatrix H pk) (P.sample stream 2176 j) +
        (row H (pk ∘ inl) (P.k + slot) + mask H (slice stream 320) slot) := rfl
  have tag (H : P.Hash) (pk) : tagOf (encryptWith H pk x stream) = slice stream 320 := rfl
  have selected (W) (j : Fin P.ℓB) : P.code.selectedSlot W (x ∘ inr) j < P.slots := by
    rw [Slots.MessageCode.selectedSlot, Slots.MessageCode.slotNumber, Nat.div_add_mod']
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (toNumber_lt _ _) _) (Nat.mul_le_mul_left _ j.2)
  unfold remainder
  generalize (⟨s / 2 ^ P.code.b, _⟩ : Fin P.ℓB) = j
  simp only [encrypt, Sum.elim_comp_inl, same, parts, tag, masks_congr (masked _), mask_congr (masked _),
    strings _ s.2, strings _ (selected _ j), extendedMatrix, matrix_withMatrix _ _ size.1, add_assoc]
  generalize P.sample stream 2176 j = e, row H seed _ + (mask H _ _ + _) = rest
  refine ⟨(e ∘ inl ⧺ 0) + rest, e ∘ inr, fun A y r => ?_⟩
  simp only [syndrome, Pi.add_apply, Matrix.mulVec, dotProduct]
  rw [add_right_comm]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => by cases r <;> exact mul_comm ..)

/-- **Each row changes by a constant and a sum of input vectors**, which is cut off after `k` bits in the
rows of the matrix. -/
theorem slotStepChanges_linear (size : P.k + P.ℓA ≤ 2 ^ 24 ∧ P.k + P.slots ≤ 2 ^ 32) (H : P.Hash) (seed)
    (x : P.Point) (i : ℕ) : ∃ (c : Bits _) (z : Bits (Fin P.k ⊕ Fin P.slots)), ∀ data r,
    slotStepChanges H seed x data i r = c r +
      if (finSumFinEquiv r).1 < P.k ∨ P.k ≤ i then ∑ v, z v * data (slotPosition r v) else 0 := by
  obtain ⟨W, same⟩ : ∃ W, ∀ A y,
      masks (withMatrix H seed A) (tagOf (encrypt (withMatrix H seed A) (seed ⧺ y) x)) = W :=
    ⟨masks H (slice (coins H seed x) 320), fun A y => by
      have tag (H : P.Hash) (pk stream) : tagOf (encryptWith H pk x stream) = slice stream 320 := rfl
      rw [encrypt, tag, Sum.elim_comp_inl, withMatrix, masks_congr (agree_addToRows H seed _ 2),
        coins_congr (agree_addToRows H seed _ 5) (agree_addToRows H seed _ 6)]⟩
  simp only [slotStepChanges, plantChanges, Pi.add_apply, matrixChanges, slotChanges]
  by_cases planted : P.k ≤ i ∧ i - P.k < P.slots ∧
      i - P.k ≠ P.code.selectedSlot W (x ∘ inr) ((i - P.k) / 2 ^ P.code.b)
  · obtain ⟨c, z, linear⟩ := remainder_linear size H seed x ⟨i - P.k, planted.2.1⟩
    refine ⟨c, z ⧺ fun s => if s = ⟨i - P.k, planted.2.1⟩ then 1 else 0, fun data r => ?_⟩
    rw [dite_eq_right (Nat.not_lt.2 planted.1), dite_eq_left (by rwa [same]), Pi.add_apply, linear,
      ite_eq_left (.inr planted.1), Fintype.sum_sum_type]
    cases r <;> simp [slotPosition, add_assoc]
  by_cases first : i < P.k
  · refine ⟨matrix H seed ⟨i, first⟩ ⧺ 0, fun v => if v = inl ⟨i, first⟩ then 1 else 0, fun data r => ?_⟩
    rw [dite_eq_left first, dite_eq_right (by rwa [same])]
    cases r <;> simp [slotPosition, Nat.not_le.2 first]
  · refine ⟨0, 0, fun data r => ?_⟩
    rw [dite_eq_right first, dite_eq_right (by rwa [same])]
    simp

end ShannonKEM.KEM.Simulation
