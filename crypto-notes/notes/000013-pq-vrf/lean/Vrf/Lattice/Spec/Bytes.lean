import Common.Basic
import Digest.Ring
/-! # SPEC.md sections 1 and 2: integers, bytes, vectors over R, and draws from a stream -/
namespace Vrf.Lattice
open Common (Bytes)

/-- R = Z[X]/(X^256 + 1), by coefficients. -/
abbrev R := Digest.Poly 256 ℤ
abbrev Vec (n : ℕ) := Fin n → R
/-- `r` blocks of `n` elements: the rows of a layer. -/
abbrev Blocks (r n : ℕ) := Fin r → Vec n
def X : R := .of fun u => if u.val = 1 then 1 else 0
/-- Applies `f` to each coefficient. -/
def coef (f : ℤ → ℤ) (a : R) : R := .of fun u => f (a u)
/-- f[n], and 0 from degree 256 on. -/
def at' (a : R) (n : ℕ) : ℤ := if h : n < 256 then a ⟨n, h⟩ else 0
/-- The element with the coefficients `c` below degree `T`. -/
def low {T : ℕ} (c : Fin T → ℤ) : R := .of fun u => if h : u.val < T then c ⟨u, h⟩ else 0
/-- The order of section 1: element by element, each from f[0] to f[255]. -/
def Vec.list {n : ℕ} (v : Vec n) : List ℤ := (List.ofFn fun i => List.ofFn (v i)).flatten
def Blocks.list {r n : ℕ} (v : Blocks r n) : List ℤ := (List.ofFn fun a => (v a).list).flatten
/-- The vector whose list is `f k, f (k + 1), ..`. -/
def Vec.of (n : ℕ) (f : ℕ → ℤ) (k : ℕ := 0) : Vec n := fun i => .of fun u => f (k + 256 * i + u)
def Blocks.of (r n : ℕ) (f : ℕ → ℤ) (k : ℕ := 0) : Blocks r n := fun a => Vec.of n f (k + 256 * n * a)

/-- The little-endian integer of a string. -/
def le (b : Bytes) : ℕ := Nat.ofDigits 256 (b.map Fin.val)
/-- LE_n(a). -/
def toLE (n a : ℕ) : Bytes := List.ofFn fun i : Fin n => Fin.ofNat 256 (a / 256 ^ i.val)
/-- Pack_L. -/
def pack (L : ℕ) (a : List ℕ) : Bytes := toLE (a.length * L / 8) (Nat.ofDigits (2 ^ L) a)
/-- Entry `i` of a packed string. -/
def unpack (L : ℕ) (b : Bytes) (i : ℕ) : ℕ := le b / 2 ^ (L * i) % 2 ^ L
/-- The bit length of M - 1. -/
def bits (M : ℕ) : ℕ := Nat.size (M - 1)

/-- An answer of the hash: the first `L` bytes of its stream. -/
abbrev Stream (L : ℕ) := Fin L → Fin 256
variable {L : ℕ}
/-- The integer of `size` bytes from position `start`. Bytes past the end count as 0. -/
def word (s : Stream L) (start size : ℕ) : ℕ :=
  Nat.ofDigits 256 (List.ofFn fun k : Fin size => if h : start + k < L then (s ⟨start + k, h⟩).val else 0)
/-- What successive tries of Uniform(M) read from position `start` on. -/
def tries (s : Stream L) (start M : ℕ) : List ℕ :=
  let size := (bits M + 7) / 8
  (List.range ((L - start) / size)).map fun i => word s (start + size * i) size % 2 ^ bits M
/-- Draw number `i` of Uniform(M) from position `start` on. It is 0 if the `L` bytes run out. -/
def uniform (s : Stream L) (start M i : ℕ) : ℤ := (((tries s start M).filter (· < M)).getD i 0 : ℕ)
/-- Which tries were repeated. -/
def repeats (s : Stream L) (start M : ℕ) : List Bool := (tries s start M).map (M ≤ ·)
def ternary (s : Stream L) (start i : ℕ) : ℤ := uniform s start 255 i % 3 - 1
/-- Fixed weight `w` on `n` coefficients, from position `start`. -/
def fixedWeight (s : Stream L) : (n w start : ℕ) → List ℤ
  | 0, _, _ => []
  | i + 1, w, start =>
    let u := word s start 24
    if u / 2 * (i + 1) / 2 ^ 191 < w then (-1) ^ u :: fixedWeight s i (w - 1) (start + 24)
    else 0 :: fixedWeight s i w (start + 24)
end Vrf.Lattice
