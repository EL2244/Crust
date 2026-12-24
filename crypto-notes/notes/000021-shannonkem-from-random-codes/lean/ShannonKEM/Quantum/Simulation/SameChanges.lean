import ShannonKEM.Quantum.Simulation.RowChanges
import ShannonKEM.Quantum.Simulation.Telescoping
/-!
# The changes to the rows depend only on the stored values

A test computes its changes from the rows, and from the stream and the masks of one point. It never
needs the end of the tag.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function Params
variable {P : Params} {seed : Seed} {x : P.Point} {H H' H'' : P.Hash}

/-- The stored blocks cover all that an encryption reads. -/
structure Storable (P : Params) : Prop where
  chain : 0 < P.κ ∧ P.κ ≤ 2 ^ 13
  rows : P.k + P.slots ≤ 2 ^ 32 ∧ P.k + P.ℓA ≤ 2 ^ 24
  stream : P.ℓB * P.t ≤ 2 ^ 16
  masks : P.slots + P.code.n ≤ 2 ^ 16

theorem storable {L : QuantumLevel} (hL : L.IsSpecified) : Storable L.params := by
  rcases hL with rfl | rfl | rfl <;> constructor <;> decide

theorem coins_apply (H : P.Hash) (seed x) (p : ℕ) :
    coins H seed x p = bitAt (H (coinsInput seed H x (p / 1088))) (p % 1088) := by
  rw [coins, stream, coinsInput]

theorem coins_block (H : P.Hash) (seed x) (block : ℕ) (o : Fin 1088) :
    coins H seed x (1088 * block + o) = H (coinsInput seed H x block) o := by
  rw [coins_apply, show (1088 * block + o.1) / 1088 = block by omega,
    show (1088 * block + o.1) % 1088 = o.1 by omega, bitAt_val]

theorem preKey_apply (H : P.Hash) (seed y x) (i : Fin 320) :
    preKey H (seed ⧺ y) x i = H (coinsInput seed H x 0) ⟨i, by omega⟩ := by
  rw [← coins_block H, preKey, slice, Sum.elim_comp_inl]

/-- The two functions have the same rows, and give the point `x` the same stream and masks. -/
structure Alike (seed : Seed) (x : P.Point) (H H' : P.Hash) : Prop where
  rows : ∀ q, IsRowInput seed q → H q = H' q
  stream : ∀ block < 2 ^ 16, block ≠ 1 → H (coinsInput seed H x block) = H' (coinsInput seed H' x block)
  masks : ∀ block < 2 ^ 16,
    H (masksInput P (tagStart seed H x) block) = H' (masksInput P (tagStart seed H' x) block)

theorem addToRows_coinsInput (H : P.Hash) (Δ block) :
    addToRows H seed Δ (coinsInput seed (addToRows H seed Δ) x block) = H (coinsInput seed H x block) := by
  rw [coinsInput, addToRows_of_use _ _ _ (by simp),
    chainSum_congr (H' := H) fun _ _ => addToRows_of_use _ _ _ (by omega), coinsInput]

theorem Alike.addToRows (h : Alike seed x H H') (Δ) :
    Alike seed x (addToRows H seed Δ) (addToRows H' seed Δ) := by
  refine ⟨fun q hq => ?_, fun b hb other => ?_, fun b hb => ?_⟩
  · rw [addToRows_eq H, addToRows_eq H', h.rows q hq]
  · rw [addToRows_coinsInput, addToRows_coinsInput, h.stream b hb other]
  · have same (H : P.Hash) : Params.addToRows H seed Δ
        (masksInput P (tagStart seed (Params.addToRows H seed Δ) x) b) =
        H (masksInput P (tagStart seed H x) b) := by
      rw [addToRows_of_use _ _ _ (by simp [masksInput]), tagStart, addToRows_coinsInput, tagStart]
    rw [same, same, h.masks b hb]

variable (size : Storable P)
include size

theorem row_eq_of_rows (rows : ∀ q, IsRowInput seed q → H q = H' q) {i : ℕ} (hi : i < P.k + P.slots) :
    row H seed i = row H' seed i := by
  have := size.rows
  have block (p : ℕ) (hp : p < P.k + P.ℓA) := rows (hashInput 1 (i + 2 ^ 32 * (p / 1088)) seed 0 0)
    ⟨⟨useOf_hashInput, rfl, rfl, rfl⟩, by rw [blockOf_hashInput (by decide) (by omega)]; omega⟩
  funext r
  rcases r with r | r <;> simp only [row, Sum.elim_inl, Sum.elim_inr, slice] <;> rw [block _ (by omega)]

theorem matrix_eq_of_rows (rows : ∀ q, IsRowInput seed q → H q = H' q) :
    matrix H seed = matrix H' seed :=
  congrArg Matrix.of (funext fun i => by rw [row_eq_of_rows size rows (by omega)])

theorem matrixChanges_congr (rows : ∀ q, IsRowInput seed q → H q = H' q) :
    matrixChanges H seed = matrixChanges H' seed := by
  unfold matrixChanges
  rw [matrix_eq_of_rows size rows]

theorem Alike.masks_eq (h : Alike seed x H H') :
    Params.masks H (slice (coins H seed x) 320) = Params.masks H' (slice (coins H' seed x) 320) := by
  have read (H : P.Hash) (p : ℕ) :
      stream640 H 2 (slice (bitAt (slice (coins H seed x) 320 : Bits (Fin 1856))) 0) p =
        bitAt (H (masksInput P (tagStart seed H x) (p / 1088))) (p % 1088) := by
    have start : slice (bitAt (slice (coins H seed x) 320 : Bits (Fin 1856))) 0 = tagStart seed H x :=
      funext fun i => by
        rw [slice, bitAt_slice _ 320 (by omega), coins_apply, Nat.zero_add, Nat.div_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), tagStart, slice]
    rw [start, stream640, Params.stream, masksInput]
  unfold Params.masks
  refine congrArg P.code.read (funext fun s => funext fun i => ?_)
  have : s.1 < 2 ^ 16 := s.2.trans_le size.masks
  rw [slice, slice, read, read, h.masks _ (by split_ifs <;> omega)]

theorem Alike.slotChanges_eq (h : Alike seed x H H') (y) :
    slotChanges H seed (encrypt H (seed ⧺ y) x) = slotChanges H' seed (encrypt H' (seed ⧺ y) x) := by
  have masked := h.masks_eq size
  have vectors : (P.sample (coins H seed x) 2176 : Fin P.ℓB → _) = P.sample (coins H' seed x) 2176 := by
    refine congrArg (Slots.sampleVectors P.k P.ℓB P.t) (funext fun i => ?_)
    have := size.stream
    rw [slice, slice, coins_apply, coins_apply, h.stream _ (by omega) (by omega)]
  rw [encrypt, encrypt, Sum.elim_comp_inl]
  generalize coins H seed x = c, coins H' seed x = c' at masked vectors ⊢
  have tag (H : P.Hash) (c) : tagOf (encryptWith H (seed ⧺ y) x c) = slice c 320 := rfl
  have components (j) : component (encryptWith H (seed ⧺ y) x c) j =
      component (encryptWith H' (seed ⧺ y) x c') j := by
    have selected (W) : P.k + P.code.selectedSlot W (x ∘ inr) j < P.k + P.slots := by
      rw [Slots.MessageCode.selectedSlot, Slots.MessageCode.slotNumber, Nat.div_add_mod']
      exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (toNumber_lt _ _) _)
        (Nat.mul_le_mul_left _ j.2)) _
    unfold component encryptWith
    simp only [Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, mask, masked, vectors, extendedMatrix,
      matrix_eq_of_rows size h.rows, row_eq_of_rows size h.rows (selected _)]
  have remainders (s) : remainder H seed (encryptWith H (seed ⧺ y) x c) s =
      remainder H' seed (encryptWith H' (seed ⧺ y) x c') s := by
    rw [remainder, remainder, components, row_eq_of_rows size h.rows (Nat.add_lt_add_left s.2 _), tag, tag,
      mask, mask, masked]
  unfold slotChanges
  simp only [remainders, tag, masked]

theorem Alike.plantChanges_eq (h : Alike seed x H H') (A y v) :
    plantChanges H seed A y x v = plantChanges H' seed A y x v := by
  rw [plantChanges, plantChanges, withMatrix_eq, withMatrix_eq, matrixChanges_congr size h.rows,
    (h.addToRows _).slotChanges_eq size]

end ShannonKEM.KEM.Simulation
