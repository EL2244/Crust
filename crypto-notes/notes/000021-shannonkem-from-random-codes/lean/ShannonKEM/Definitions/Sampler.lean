import ShannonKEM.Definitions.SecretVectors
/-!
# Sampling the secret vectors

A vector of weight `t` is sampled from `8 t` bytes, without rejection. Its ranks come in groups of
eight. A group reads its bytes as one fraction, and multiplies it by `n`, `n - 1`, and so on. Each
integer part is a rank, and the fractional part goes on to the next product.
-/
namespace ShannonKEM.Slots
open Scheme

/-- The group of rank `j`. The last `t mod 8` ranks join the last group. -/
def groupOf (t j : ℕ) : ℕ := min (j / 8) (t / 8 - 1)

/-- The number of bits that group `g` reads. -/
def bitsOf (t g : ℕ) : ℕ := 64 * if g + 1 = t / 8 then 8 + t % 8 else 8

/-- The fraction of `w` bits that is left after `i` products. -/
def left (w n x : ℕ) : ℕ → ℕ
  | 0 => x
  | i + 1 => left w n x i * (n - i) % 2 ^ w

/-- The rank of draw `j` among the `n - j` positions that are still zero. -/
def rank (n t : ℕ) (x : ℕ → Bit) (j : ℕ) : ℕ :=
  let g := groupOf t j
  let w := bitsOf t g
  left w (n - 8 * g) (toNumber (fun c => x (512 * g + c)) w) (j - 8 * g) * (n - j) / 2 ^ w

/-- `l` vectors of length `2 k` and weight `t`, from `64 t` bits each. -/
def sampleVectors (k l t : ℕ) (x : Fin (64 * (l * t)) → Bit) : Table (Fin l) (Fin k ⊕ Fin k) :=
  fun i => vectorOfRanks (rank (k + k) t fun c => bitAt x (64 * (i * t) + c)) t

end ShannonKEM.Slots
