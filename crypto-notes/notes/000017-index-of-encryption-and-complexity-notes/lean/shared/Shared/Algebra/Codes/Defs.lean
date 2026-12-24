import Mathlib
import Shared.Algebra.Hamming

/-! # Error-correcting codes

A *word* over the alphabet `A` is a function `ι → A` on a finite set `ι` of positions, so its length is `Fintype.card ι`.
A *code* is a set of words, and a *linear code* over a field `F` is a subspace of `ι → F`. -/

noncomputable section

open Finset

/-! ## Codes over any alphabet -/

namespace Code

variable {ι A : Type*} [Fintype ι] [DecidableEq A]

/-- Any two distinct words of `C` differ in at least `d` positions. A code with fewer than two words has this for every `d`. -/
def DistanceAtLeast (C : Set (ι → A)) (d : ℝ) : Prop := ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y

/-- The minimum distance. It is `⊤` for a code with fewer than two words. -/
def minDist (C : Set (ι → A)) : ℕ∞ := ⨅ x ∈ C, ⨅ y ∈ C, ⨅ _ : x ≠ y, (hammingDist x y : ℕ∞)

/-- The distance from the word `y` to a nearest word of `C`. It is `⊤` for the empty code. -/
def distTo (C : Set (ι → A)) (y : ι → A) : ℕ∞ := ⨅ c ∈ C, (hammingDist y c : ℕ∞)

/-- The rate `log_q |C| / n` of a code of length `n` over an alphabet of size `q`. It is `0` if `n = 0`, `q ≤ 1` or `C` is empty. -/
def rate [Fintype A] (C : Set (ι → A)) : ℝ := Real.log (Nat.card C) / (Fintype.card ι * Real.log (Fintype.card A))

/-- `C` is `(ρ, L)`-list-decodable: at most `L` of its words are within relative distance `ρ` of any one word. -/
def ListDecodable (C : Set (ι → A)) (ρ : ℝ) (L : ℕ) : Prop :=
  ∀ (y : ι → A) (S : Finset (ι → A)), (∀ c ∈ S, c ∈ C ∧ hammingDist y c ≤ ρ * Fintype.card ι) → #S ≤ L

end Code

/-! ## Linear codes -/

/-- A linear code over the field `F` with positions `ι`: a subspace of `ι → F`. -/
abbrev LinearCode (F ι : Type*) [Field F] := Submodule F (ι → F)

namespace LinearCode

variable {F ι κ : Type*} [Field F]

/-- The dimension. -/
abbrev dim (C : LinearCode F ι) : ℕ := Module.finrank F C

/-- The rate: the dimension divided by the length. -/
def rate [Fintype ι] (C : LinearCode F ι) : ℝ := C.dim / Fintype.card ι

/-- The minimum distance of `C` is at least `d`: every nonzero codeword has weight at least `d`.
The zero code has this for every `d`. -/
def DistanceAtLeast [Fintype ι] [DecidableEq F] (C : LinearCode F ι) (d : ℝ) : Prop :=
  ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c

/-- The minimum distance. It is `⊤` for the zero code. -/
def minDist [Fintype ι] [DecidableEq F] (C : LinearCode F ι) : ℕ∞ := Code.minDist (C : Set (ι → F))

/-- The code with generator matrix `G`: the span of its rows. (The span of the columns of `A` is `ofGenerator Aᵀ`.) -/
def ofGenerator (G : Matrix κ ι F) : LinearCode F ι := Submodule.span F (Set.range fun j => G j)

/-- The code with parity-check matrix `H`: the words `x` with `H x = 0`. -/
def ofParityCheck [Fintype ι] (H : Matrix κ ι F) : LinearCode F ι := LinearMap.ker H.mulVecLin

/-- The dual code: the words whose dot product, without conjugation, with every codeword is zero.
Its minimum distance is the *dual distance*. -/
def dual [Fintype ι] (C : LinearCode F ι) : LinearCode F ι where
  carrier := {x | ∀ c ∈ C, c ⬝ᵥ x = 0}
  zero_mem' := fun c _ => dotProduct_zero c
  add_mem' := fun hx hy c hc => by rw [dotProduct_add, hx c hc, hy c hc, add_zero]
  smul_mem' := fun a x hx c hc => by rw [dotProduct_smul, hx c hc, smul_zero]

/-- The code read at the positions `f j`: the words `c ∘ f` with `c ∈ C`. -/
def restrict (C : LinearCode F ι) (f : κ → ι) : LinearCode F κ := Submodule.map (LinearMap.funLeft F F f) C

/-- The codewords that are zero at all the positions in `S`. -/
def vanishingOn (C : LinearCode F ι) (S : Set ι) : LinearCode F ι where
  carrier := {c | c ∈ C ∧ ∀ i ∈ S, c i = 0}
  zero_mem' := ⟨C.zero_mem, fun _ _ => rfl⟩
  add_mem' := fun hx hy => ⟨C.add_mem hx.1 hy.1, fun i hi => by rw [Pi.add_apply, hx.2 i hi, hy.2 i hi, add_zero]⟩
  smul_mem' := fun a x hx => ⟨C.smul_mem a hx.1, fun i hi => by rw [Pi.smul_apply, hx.2 i hi, smul_zero]⟩

/-- Puncturing at `S` deletes the positions in `S`. -/
def puncture (C : LinearCode F ι) (S : Set ι) : LinearCode F {i // i ∉ S} := C.restrict Subtype.val

/-- Shortening at `S` keeps the codewords that are zero on `S`, and deletes the positions in `S`. -/
def shorten (C : LinearCode F ι) (S : Set ι) : LinearCode F {i // i ∉ S} := (C.vanishingOn S).puncture S

/-- The Schur product: the span of the coordinatewise products of a word of `C` and a word of `D`. This is the product of
the two subspaces in the algebra `ι → F`. -/
abbrev schur (C D : LinearCode F ι) : LinearCode F ι := C * D

/-- A permutation of the positions takes `C` to `D`. -/
def PermEquivalent (C D : LinearCode F ι) : Prop := ∃ σ : Equiv.Perm ι, ∀ x, x ∈ C ↔ x ∘ σ ∈ D

/-- A permutation of the positions, followed by multiplying each position by a nonzero scalar, takes `C` to `D`.
Automorphisms of the field are not used. -/
def MonomialEquivalent (C D : LinearCode F ι) : Prop :=
  ∃ (σ : Equiv.Perm ι) (a : ι → F), (∀ i, a i ≠ 0) ∧ ∀ x, x ∈ C ↔ (fun i => a i * x (σ i)) ∈ D

/-- The Reed–Solomon code: the values at the points `α i` of the polynomials of degree less than `k`.
The points are meant to be distinct, and theorems say so. -/
def reedSolomon (α : ι → F) (k : ℕ) : LinearCode F ι := ofGenerator (Matrix.of fun (j : Fin k) i => α i ^ (j : ℕ))

end LinearCode
