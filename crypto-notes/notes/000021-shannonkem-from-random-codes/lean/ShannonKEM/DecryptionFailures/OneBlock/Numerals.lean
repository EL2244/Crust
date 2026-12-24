import ShannonKEM.DecryptionFailures.OneBlock.SharperComputation
/-! This file defines a compact format for the numerals in the failure bound for one inner block.
The function `float` unpacks a number stored as a mantissa in the low 24 bits with an exponent above
them, and `cutNums` unpacks lists of such numbers into the `Nums` for a given cutoff `m`. -/
namespace ShannonKEM.Slots.InnerBlock
open ReedSolomon
/-- This is the value that `x` encodes, plus a small excess. The excess varies the low bits, which
keeps the numerals apart in the tables of Lean's kernel. -/
def float (x : ℕ) : ℕ := (x % 16777216) <<< (x / 16777216) + (x % 16777216) <<< (x / 16777216) / 3 ^ 26
/-- The numbers for the cutoff `m`. The lists `T` and `I` hold the paper's T(l) and V_k, the
thresholds start at `g`, and `W` holds the factors w_k for each cutoff. -/
def cutNums (T I : List ℕ) (g : ℕ) (W : List (ℕ × List ℕ)) (m : ℕ) : Nums := ⟨96, (T.take (m + 1)).map float, (List.range' g I.length).zip ((((W.lookup m).getD []).map float).zip (I.map float))⟩
end ShannonKEM.Slots.InnerBlock
