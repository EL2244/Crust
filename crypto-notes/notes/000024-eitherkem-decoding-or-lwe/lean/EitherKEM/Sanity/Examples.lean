import EitherKEM.Definitions.Specified
import EitherKEM.Hashing.Streams
/-!
# The examples of Section 8, and the room in a hash input
-/
namespace EitherKEM.Sanity
open ShannonKEM.KEM
open ShannonKEM (Bits)
open Complexity (binDigit num)
open OneInstance (Zq ℓB)

/-- The residues 1, ..., 8 are written as the bytes `0140000c000250000cc0014000`. -/
theorem packing_example :
    (List.range 13).map (fun k => num (slice (ShannonKEM.bitAt
      (pack (fun i : Fin 8 => ((i.val + 1 : ℕ) : Zq)) ∘ finProdFinEquiv.symm)) (8 * k) : Bits (Fin 8))) =
    [0x01, 0x40, 0x00, 0x0c, 0x00, 0x02, 0x50, 0x00, 0x0c, 0xc0, 0x01, 0x40, 0x00] := by
  decide +kernel

/-- Sample turns the list (0, 1, 1, 2) and the numbers (9, 2^31, 10, 3) into (-2, 0, 1, -1). -/
theorem sampling_example : List.ofFn (shuffled [0, 1, 1, 2] ![9, 2 ^ 31, 10, 3]) = [-2, 0, 1, -1] := by
  have numbers : (List.ofFn fun p : Fin 4 => ![9, 2 ^ 31, 10, 3] p / 4 * 4 + [0, 1, 1, 2].getD p 0) =
      [8, 2 ^ 31 + 1, 9, 2] := by decide +kernel
  have sorted : [8, 2 ^ 31 + 1, 9, 2].mergeSort = [2, 8, 9, 2 ^ 31 + 1] := by
    simp [List.mergeSort, List.MergeSort.Internal.splitInTwo]
  unfold shuffled
  simp only [numbers, sorted, neg_one_pow_eq_pow_mod_two (R := ℤ) (n := ![9, 2 ^ 31, 10, 3] _)]
  decide +kernel

-- SHA3-384 of the empty string begins with the byte `0c` and ends with `04`. This test runs at compile time.
#guard (List.finRange 384).all fun i =>
  (8 ≤ i.val ∧ i.val < 376) ∨ sha3_384 Fin.elim0 i = binDigit (0x0c + 0x04 * 2 ^ 376) i

/-- No input of the hash function is truncated. The list has the length of the string in each of the domains 53, 48, 58,
49, 52 and 27, and enough bits for the numbers of the blocks that are read. -/
theorem hash_inputs_fit : ∀ L ∈ levels, ∀ use ∈ [(384, 0), (640, 20), (320 + 32, 20), (320 + 320 + ℓB * L.ℓA, 20),
      (320 + 256 + 448, 0), (L.κ + L.κ + (1024 - 2 * L.κ), 0)],
    ∀ (domain : ℕ) (s s' : Bits (Fin use.1)), ∀ block < 2 ^ use.2, ∀ block' < 2 ^ use.2,
      hashInput (P := L.code) domain s block = hashInput domain s' block' → s = s' ∧ block = block' := by
  intro L listed use used
  have room : 8 + use.1 + use.2 ≤ 896 + L.code.m := by
    revert use
    revert L
    decide +kernel
  exact fun _ _ _ _ small _ small' => hashInput_injective room small small'

end EitherKEM.Sanity
