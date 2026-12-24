import ShannonKEM.GeneralForm.Decoding
/-! This file defines the dimensions of the scheme (`Shape`) and its secret vectors, and writes the
public key (`pub`) and the ciphertext (`enc`) as matrices of bits, for use inside the proofs. It
also defines `fold`, which cuts the bits of a matrix into rows of another length. -/
noncomputable section
namespace ShannonKEM.Basic
open Classical Sum

/-! ## The scheme -/
/-- The matrix has `k2` rows and `k1` columns. The recipient has `la` vectors of weight `ta`, the
sender has `lb` vectors of weight `tb`, and a message has `lm` bits. -/
structure Shape where (k1 k2 ta tb la lb lg lm : ℕ)
variable {P : Shape} {C : Type} {a o U S : ℕ}
/-- A `Secret` consists of the recipient's `la` secret vectors `(u, v)`, and a `Noise` of a sender's
`lb` secret vectors `(x, w)`. -/
abbrev Secret (P : Shape) : Type := Fin P.la → OfWeight (Fin P.k1 ⊕ Fin P.k2) P.ta
abbrev Noise (P : Shape) : Type := Fin P.lb → OfWeight (Fin P.k2 ⊕ Fin P.k1) P.tb
/-- The rows of the matrix with the public key appended. They are also the positions of a component
of the ciphertext. -/
abbrev Row (P : Shape) : Type := Fin P.k2 ⊕ Fin P.la
abbrev Msg (P : Shape) : Type := Fin P.lm → Bit
/-- One string for each component of the ciphertext, such as the encoded message. -/
abbrev Cells (P : Shape) : Type := Table (Fin P.lb) (Row P)
/-- The public key consists of the rows of `A`, followed by the row `u + v A` for each secret vector
`(u, v)` in `e`. -/
def pub (A : Table (Fin P.k2) (Fin P.k1)) (e : Secret P) : Table (Row P) (Fin P.k1) :=
  Sum.elim A fun i c => (e i).1 (inl c) + (fun r => A r c) ⬝ᵥ ((e i).1 ∘ inr)
/-- For each secret vector `f j = (x, w)` of the sender, the ciphertext has the row
`(x, 0) + cells j + N w`. -/
def enc (N : Table (Row P) (Fin P.k1)) (f : Noise P) (cells : Cells P) : Table (Fin P.lb) (Row P) :=
  fun j r => Sum.elim ((f j).1 ∘ inl) (fun _ => 0) r + cells j r + N r ⬝ᵥ ((f j).1 ∘ inr)

/-- The matrix `fold y` holds the bits of `y` in reading order, cut into rows of length `m'` instead
of `m`. -/
def fold {n m n' m' : ℕ} (y : Table (Fin n) (Fin m)) : Table (Fin n') (Fin m') := fun i c =>
  if h : (i * m' + c) / m < n ∧ (i * m' + c) % m < m then y ⟨_, h.1⟩ ⟨_, h.2⟩ else 0
end ShannonKEM.Basic
