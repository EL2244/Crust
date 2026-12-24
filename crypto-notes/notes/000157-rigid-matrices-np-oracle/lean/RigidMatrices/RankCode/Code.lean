import RigidMatrices.RankCode.Membership
import RigidMatrices.RankCode.NormForm
import RigidMatrices.RankCode.Condense
import RigidMatrices.RankCode.Blocks
import Shared.Algebra.Fields.Basic

/-!
# The code, with its sizes fixed

This file collects what has to be precomputed for the two tests, and restates the membership test for blocks of order
`N`.
-/

noncomputable section

namespace RigidMatrices.RankCode

open Finset

/-- The sizes of the tests, counted in blocks. A codeword has `rows` block rows and lies on `band - 1` block diagonals.
The norm test takes `2 ^ depth` codewords. -/
structure Grid where
  (depth band rows : ℕ)
  band_ge : 7 ≤ band
  rows_ge : 40 * (2 ^ depth * 2 ^ depth * band) ≤ rows

/-- No test looks at more block rows or block columns than this. -/
abbrev Grid.size (G : Grid) : ℕ := G.rows + G.band

theorem Grid.band_le (G : Grid) : 40 * G.band ≤ G.rows :=
  (Nat.mul_le_mul_left 40 (Nat.le_mul_of_pos_left _ (by positivity))).trans G.rows_ge

/-- The relations between the sizes that are used all the time. -/
theorem Grid.sizes (G : Grid) : 7 ≤ G.band ∧ 40 * G.band ≤ G.rows ∧ G.size = G.rows + G.band :=
  ⟨G.band_ge, G.band_le, rfl⟩

/-- The window is large enough for the norm test. -/
theorem Grid.room (G : Grid) (N : ℕ) : 5 * (2 ^ G.depth * 2 ^ G.depth * (4 * (G.band * N))) ≤ G.rows * N :=
  le_trans (Nat.le.intro (k := 20 * (2 ^ G.depth * 2 ^ G.depth * G.band) * N) (by ring))
    (Nat.mul_le_mul_right N G.rows_ge)

/-- What the tests need: an element `ω` of large order, the constant `γ` of the norm form, the weights of the parity
checks of the Reed–Solomon code, and the weights with which the norm form is condensed. -/
structure Suitable (G : Grid) (N : ℕ) {L : Type} [Field L] (ω γ : L) (parity condenser : ℕ → L) : Prop where
  pos : 0 < N
  ne_zero : ω ≠ 0
  powers : DistinctPowers ω (G.rows * N)
  anisotropic : Anisotropic γ
  detects : Detects ω (G.rows * N) (G.rows * N - 1) parity
  condenses : Condenses ω (G.rows * N) (2 ^ G.depth) (4 * (G.band * N)) condenser

/-- The precomputed elements of the large field. -/
structure Code (G : Grid) (N : ℕ) (L : Type) [Field L] where
  (ω γ : L)
  (parity condenser : ℕ → L)
  laws : Suitable G N ω γ parity condenser

variable {G : Grid} {N : ℕ} {L : Type} [Field L] {M : Matrix ℕ ℕ L}

/-- They exist in every field with more than a constant times `N` elements. -/
theorem exists_code [Fintype L] (pos : 0 < N) (large : G.rows * N < Fintype.card L) : Nonempty (Code G N L) := by
  obtain ⟨ω, primitive, -⟩ := FiniteField.exists_generator L
  obtain ⟨γ, anisotropic⟩ := exists_anisotropic L
  have := G.band_ge
  have := G.band_le
  have band : 0 < G.band * N := Nat.mul_pos (by omega) pos
  have rows : 0 < G.rows * N := Nat.mul_pos (by omega) pos
  have powers : DistinctPowers ω (G.rows * N) := fun i _ j _ => primitive.pow_inj (by omega) (by omega)
  obtain ⟨parity, detects, -⟩ := powers.exists_detects (m := G.rows * N - 1) Nat.one_pos (by omega)
  obtain ⟨condenser, condenses⟩ := powers.exists_condenses (Nat.two_pow_pos G.depth) (by omega) (G.room N)
  exact ⟨ω, γ, parity, condenser, pos, primitive.ne_zero (by omega), powers, anisotropic, detects, condenses⟩

namespace Code

variable (c : Code G N L)

/-- The four fixed matrices. The membership test uses the first two, and the norm test the others. -/
def fixed : Fin 4 → Matrix ℕ ℕ L
  | 0 => scaledVandermonde c.ω 1 c.parity
  | 1 => scaledVandermonde c.ω⁻¹ 1 1
  | 2 => scaledVandermonde (c.ω ^ 2 ^ G.depth) 1 c.condenser
  | 3 => scaledVandermonde (c.ω ^ 2 ^ G.depth) (fun v => if v % 2 ^ G.depth = 0 then 1 else 0) 1

/-- The matrix that the membership test inspects. -/
def syndrome (M : Matrix ℕ ℕ L) : Matrix ℕ ℕ L :=
  mulBelow (G.rows * N) (c.fixed 0) (mulBelow (G.size * N) M (c.fixed 1))

/-- The matrix that the norm test inspects. -/
def norm (M : ℕ → Matrix ℕ ℕ L) : Matrix ℕ ℕ L :=
  mulBelow (G.rows * N) (c.fixed 2) (mulBelow (G.rows * N) (normForm (G.rows * N) c.γ G.depth M) (c.fixed 3))

theorem syndrome_eq : c.syndrome M = RankCode.syndrome c.ω (G.rows * N) (G.band * N) c.parity M := by
  rw [syndrome, Grid.size, add_mul]
  rfl

/-- The blocks of the syndrome that the test inspects are zero. -/
def NoSyndrome (M : Matrix ℕ ℕ L) : Prop := ∀ a < G.rows - 3 * G.band, ∀ b < G.band, block N (c.syndrome M) a b = 0

theorem noSyndrome_zero : c.NoSyndrome 0 := fun _ _ _ _ => by rw [syndrome, zero_mulBelow, mulBelow_zero, block_zero]

theorem norm_zero : (c.norm fun _ => 0) = 0 := by rw [norm, normForm_zero, zero_mulBelow, mulBelow_zero]

/-- `M` passes the membership test. -/
structure Passes (M : Matrix ℕ ℕ L) : Prop where
  banded : ∀ a < G.rows, ∀ b < G.size, b ≤ a ∨ a + G.band ≤ b → block N M a b = 0
  syndrome : c.NoSyndrome M

variable {c}

/-- **The membership test is sound.** -/
theorem Passes.codeword (h : c.Passes M) : Codeword c.ω (G.rows * N) (4 * (G.band * N)) M := by
  have := G.band_le
  refine (word_of_syndrome (β := G.band * N) (C := 3 * (G.band * N)) c.laws.ne_zero c.laws.powers c.laws.detects
    (Nat.mul_le_mul_right N (by omega)) (fun u hu v hv off => ?_) fun x hx y hy => ?_).mono (by omega)
  · obtain ⟨a, ha, u, rfl⟩ := exists_block_index hu
    obtain ⟨b, hb, v, rfl⟩ := exists_block_index (T := G.size) (add_mul G.rows G.band N ▸ hv)
    refine congrFun₂ (h.banded a ha b hb ?_) u v
    by_contra inside
    have := block_index_lt (show a < b by omega) u
    have := add_mul a G.band N ▸ block_index_lt (show b < a + G.band by omega) v
    omega
  · obtain ⟨a, ha, x, rfl⟩ := exists_block_index (u := x) (N := N) (T := G.rows - 3 * G.band)
      (by rw [Nat.sub_mul, mul_assoc]; omega)
    obtain ⟨b, hb, y, rfl⟩ := exists_block_index hy
    exact c.syndrome_eq (M := M) ▸ congrFun₂ (h.syndrome a ha b hb) x y

/-- Words with exponents in a suitable range pass it. -/
theorem passes_of_word
    (h : Word c.ω (G.size * N) (fun i j => G.band * N ≤ i ∧ i < 3 * (G.band * N) ∧ N ≤ j ∧ j < 6 * N) M) :
    c.Passes M := by
  have wide := Nat.mul_le_mul_right N G.band_ge
  refine ⟨fun a ha b hb off => Matrix.ext fun u v => ?_, fun a ha b hb => Matrix.ext fun x y => ?_⟩
  · refine h.apply_eq_zero (block_index_lt (Nat.lt_add_right _ ha) u) (block_index_lt hb v) fun i j e => ?_
    have := off.imp (Nat.mul_le_mul_right N) (Nat.mul_le_mul_right N)
    rw [add_mul] at this
    omega
  · have lt := block_index_lt ha x
    rw [Nat.sub_mul, mul_assoc] at lt
    rw [Grid.size, add_mul] at h
    rw [syndrome_eq]
    exact Word.syndrome_eq_zero (C := 3 * (G.band * N)) (h.mono (by omega)) c.laws.ne_zero c.laws.detects (by omega)
      (block_index_lt hb y)

end Code

end RigidMatrices.RankCode
