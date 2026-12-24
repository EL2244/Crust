import RandomWiring.FiniteTest
import RandomWiring.FiniteTest.Criteria
import RandomWiring.FiniteTest.SixteenWords

/-!
# Two admissible pairs

Lean's kernel runs a version of the test of Section 16, with the criteria in `Criteria`, on both pairs of Example 16.3.
Two of its searches would take long, so it is given hints that say where to look.
-/

noncomputable section
namespace RandomWiring
namespace Example
open Criteria Equiv

/-! ## The test -/

/-- The pair passes the test. For (Alternating) we are told some `factors` whose product has a 3-cycle as its `k`-th
power. For (Zero-sum), `hint p δ` gives the number of a split and the pairs `(α, β)` to try. -/
structure Passes (S : Perm Nibble) (M : Matrix (Fin 3) (Fin 3) Nibble) (factors : List (Nibble × Nibble)) (k : ℕ)
    (hint : Port 3 → Nibble → ℕ × List (Nibble × Nibble)) : Prop where
  minors : ∀ n ≤ 3, ∀ rows : Fin n → Fin 3, rows.Injective → ∀ columns : Fin n → Fin 3, columns.Injective →
    (M.submatrix rows columns).det ≠ 0
  units : HasUnits M
  nonReciprocal : M 0 0 * (M.det⁻¹ * M.adjugate 0 0) ≠ 1
  nonAffine : ∀ e, e ≠ 0 → ∃ u v, twist S e (u + v) ≠ twist S e u + twist S e v + twist S e 0
  differences : ∀ u, u ≠ 0 → ∃ e e' y, product S [(0, e), (1, e')] (1 + y) = product S [(0, e), (1, e')] y + u
  threeCycle : (product S factors ^ k).support.card = 3
  flattens : ∀ p l, ∃ α ∈ [1, l, 1 + l], ∃ β ∈ [1, l, 1 + l],
    [1, l, 1 + l].Perm [α, β, α + β] ∧ (β = 0 ∨ Flattens M p α β)
  covers : ∀ p δ, δ ≠ 0 → ∃ s ∈ (splits p)[(hint p δ).1]?, Nibble.mask (covered S M p δ s (hint p δ).2) = 0xffff

/-- A pair that passes is admissible, by way of (Planes) and (Zero-sum). -/
theorem Passes.admissible {S M factors k hint} (passes : Passes S M factors k hint) :
    Admissible S M ∧ Planes S M ∧ ZeroSum S M := by
  have mds : IsMDS M := fun n rows columns =>
    passes.minors n (Fin.le_of_embedding rows) rows rows.injective columns columns.injective
  have planes := planes_of_flattens S M passes.units passes.flattens
  have zeroSum := zeroSum_of_covered S M passes.units fun p δ nonzero =>
    let ⟨s, mem, covers⟩ := passes.covers p δ nonzero
    ⟨s, List.mem_of_getElem? mem, _, Nibble.mem_of_mask covers⟩
  have differences (u) (nonzero : u ≠ 0) : ∃ l y, product S l (1 + y) = product S l y + u :=
    let ⟨_, _, maps⟩ := passes.differences u nonzero
    ⟨_, maps⟩
  refine ⟨?_, planes, zeroSum⟩
  exact {
    three_le := le_rfl
    three_le_width := by decide
    mds
    nonReciprocal := ⟨0, 0, by rw [Matrix.inv_def, Ring.inverse_eq_inv]; exact passes.nonReciprocal⟩
    nonAffine := passes.nonAffine
    alternating := alternating_of_threeCycle S (x := .of 2) (by decide +kernel) (by decide +kernel) differences
      (card_support_eq_three_iff.1 passes.threeCycle)
    quartets := finite_test _ _ _ _ le_rfl mds planes zeroSum }

/-- Unpacks a hint for (Zero-sum). Its last hexadecimal digit is the number of a split. The digits before that are up to
three pairs of words, which we multiply by `c`. -/
def unpack (code : ℕ) (c : Nibble) : ℕ × List (Nibble × Nibble) :=
  (code % 16, [4, 12, 20].map fun i => (c * .of (code >>> (i + 4)), c * .of (code >>> i)))

/-! ## An S-box that is given by a table -/

/-- The map whose values are the hexadecimal digits of `table`, from the left. -/
def lookup (table : ℕ) (v : Nibble) : Nibble := .of (table.shiftRight (Nat.sub 60 (Nat.mul 4 v.digit)))

def sbox : Perm Nibble where
  toFun := lookup 0x1865f7a34c2dbe90
  invFun := lookup 0xf0a783251e6c9bd4
  left_inv v := by revert v; decide +kernel
  right_inv v := by revert v; decide +kernel

def matrix : Matrix (Fin 3) (Fin 3) Nibble := !![4, 8, 9; 5, 7, 4; 4, 7, 0xf].map .of

/-- For each port, the hints for `δ = 1, …, 15`. -/
def sboxHints : Port 3 → List ℕ
  | .inl 0 => [0xb74, 0x2c2, 0x88171, 0x853, 0x2f6, 0x410, 0xc12, 0x47230,
      0x3d6, 0x3b4, 0x521, 0xb83, 0x532, 0x991, 0xd82]
  | .inl 1 => [0x686, 0xfc3, 0x825, 0x852a1, 0xafde1, 0xeb1b0, 0xe8732, 0x640,
      0xab650, 0x31330, 0x5f4c1, 0x4f2, 0x356, 0x1a5, 0x674]
  | .inl 2 => [0x1b1, 0x27970, 0x251, 0x3b6, 0x910, 0x894, 0xd42, 0xaf1,
      0x2f1, 0x583, 0x8a5, 0x861, 0x140, 0x750, 0xd2cc1]
  | .inr 0 => [0x7c2, 0x384, 0x935, 0x5cae2, 0x5d3, 0x4b4, 0x270, 0x5e520,
      0x822, 0x531, 0x570, 0x78770, 0x6b7f2, 0x271, 0x58960]
  | .inr 1 => [0x314, 0x923, 0xc83, 0x83181, 0x2e3, 0xec0, 0xe22f1, 0x87b90,
      0x193, 0x1e5, 0x2e0, 0x221, 0xec0, 0xea2, 0x7d4]
  | .inr 2 => [0x4d3, 0xb83, 0xc22, 0x514, 0x8d3, 0x371, 0x420, 0x8f1,
      0xef6, 0x534, 0x2fbe0, 0xf6110, 0x721, 0x146, 0xd65]

theorem sbox_passes :
    Passes sbox matrix [(1, .of 3), (.of 7, .of 9)] 4 fun p δ => unpack (sboxHints p)[δ.digit.val - 1]! 1 := by
  constructor <;> decide +kernel

/-! ## Inversion -/

def circulant : Matrix (Fin 3) (Fin 3) Nibble := !![1, 2, 0xa; 0xa, 1, 2; 2, 0xa, 1].map .of

/-- Inversion commutes with scaling, so one hint for each port serves for all `δ`. -/
def inversionHint : Port 3 → ℕ
  | .inl 0 => 0x33fd6
  | .inl 1 => 0x33df6
  | .inl 2 => 0x33fd6
  | .inr 0 => 0x19832f1
  | .inr 1 => 0x4f2e6f0
  | .inr 2 => 0x66a3d60

theorem inversion_passes :
    Passes (Equiv.inv Nibble) circulant [(1, .of 6), (.of 2, .of 0xa)] 5 fun p δ => unpack (inversionHint p) δ := by
  constructor <;> decide +kernel

end Example

/-- **Example 16.3.** -/
theorem examples_are_admissible : Statements.ExamplesAreAdmissible := by
  have same {S : Equiv.Perm Nibble} {M M' : Matrix (Fin 3) (Fin 3) Nibble}
      (passes : Admissible S M ∧ Planes S M ∧ ZeroSum S M) (equal : M = M') :
      Admissible S M' ∧ Planes S M' ∧ ZeroSum S M' := equal ▸ passes
  exact ⟨Nibble, inferInstance, .of 2, Example.sbox, rfl, by decide +kernel, by decide +kernel,
    same Example.sbox_passes.admissible (by decide +kernel),
    same Example.inversion_passes.admissible (by decide +kernel)⟩

end RandomWiring
