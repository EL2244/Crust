import Mathlib
import ThreeXors.Pads.Splitting.SpaceOfRemainders
import ThreeXors.Pads.Tree.SizesOfSegments
import ThreeXors.Pads.Tree.TruncatedTree
import ThreeXors.ThinTables.Windows.LargeIntersections
import Foundations.Circuit.Bilinear
import Foundations.Math.Binomial
import Foundations.Math.BorderedDet
import Foundations.Math.Codes
import Foundations.Math.Hasse
import Foundations.Math.PolyFun
import Foundations.Math.ReedSolomon
import Foundations.Math.Triangular
import Foundations.Math.TwoPow
import Foundations.PolyTime.Bits.Linear
import Foundations.PolyTime.Bridge.FormulaProgram
import Foundations.PolyTime.Circuit.Advice
import Foundations.PolyTime.Circuit.LevelsClassW
import Foundations.PolyTime.Program.Small
import Foundations.PolyTime.Search.Interpolation
import Foundations.PolyTime.Search.Kernel
import Foundations.Prob.Hits

/-! # The thin code of the tree

A form of Theorem 18.14(d), with ℓ = ku. There are fewer than 2^ℓ terms of at most κ literals, so if the κ-basic sets
have 10ℓ coordinates each, then U_κ has dimension at most 2^(n − 9ℓ) (`finrank_le_of_meets`). The results are restated
for a tree whose numbers satisfy `Shape.Fits`, and the index sets of the truncated tree are counted. -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Shape

open Finset

variable {τ : Shape} {C : Codes} {n ka k m N u : ℕ}

/-- The number of terms of at most κ literals is at most 2^ℓ, with a factor 2^u to spare. -/
theorem two_pow_mul_card_lit_le (hk : ka * (N + 4) < k) (hC : C.Small m N u) (chunk : 3 ≤ u) (parts : m ≤ 2 ^ u)
    (card_node : Fintype.card τ.Node ≤ 2 ^ u) : 2 ^ u * (Fintype.card (Lit τ.Node C) + 1) ^ ka ≤ 2 ^ (k * u) :=
  calc _ ≤ 2 ^ u * (2 ^ ((N + 4) * u)) ^ ka := by
        gcongr
        exact card_lit_lt hC card_node parts chunk
    _ = 2 ^ ((ka * (N + 4) + 1) * u) := by ring
    _ ≤ _ := by gcongr; omega

/-- In a κ-wise 10ℓ-intersecting system, U_κ has dimension at most 2^(n − 9ℓ). -/
theorem finrank_le_of_meets (hk : ka * (N + 4) < k) (hC : C.Small m N u) (chunk : 3 ≤ u) (parts : m ≤ 2 ^ u)
    (card_node : Fintype.card τ.Node ≤ 2 ^ u) {σ : System τ.Node C (Fin n)} (meets : σ.Meets ka (10 * (k * u))) :
    Module.finrank F2 (σ.space ka) * 2 ^ (9 * (k * u)) ≤ 2 ^ n := by
  have terms := two_pow_mul_card_lit_le hk hC chunk parts card_node
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos (k * u))
  calc _ = Module.finrank F2 (σ.space ka) * 2 ^ (10 * (k * u)) := by ring
    _ ≤ 3 * (Fintype.card (Lit τ.Node C) + 1) ^ ka * 2 ^ n := by simpa using meets.finrank_space_le
    _ ≤ 2 ^ u * (Fintype.card (Lit τ.Node C) + 1) ^ ka * 2 ^ n := by
        gcongr
        exact chunk.trans Nat.lt_two_pow_self.le
    _ ≤ _ := by
        rw [mul_comm (2 ^ n)]
        gcongr

/-- Some labels and columns make the system of the tree κ-wise 10ℓ-intersecting, and so make U_κ small. -/
theorem exists_meets_finrank_le (floor : Fin n → τ.Floor)
    (hk : ka * (N + 4) < k) (hC : C.Small m N u) (blocks : ka < τ.half)
    (floors : ka * τ.h + ka ^ 2 < τ.steps + τ.h) (chunk : 3 ≤ u) (parts : m ≤ 2 ^ u)
    (card_floor : Fintype.card τ.Floor ≤ 2 ^ u) (card_node : Fintype.card τ.Node ≤ 2 ^ u)
    (big : ∀ φ, 8 * (k * u + 10 * (k * u) + 2) * (4 * m ^ 2 * τ.cols φ) ^ (2 * ka) ≤
      #{x | floor x = φ} * τ.t ^ (2 * ka)) :
    ∃ label col, (system (C := C) floor label col).Meets ka (10 * (k * u)) ∧
      Module.finrank F2 ((system floor label col).space ka) * 2 ^ (9 * (k * u)) ≤ 2 ^ n :=
  let ⟨label, col, meets⟩ := exists_meets floor blocks floors hC.area hC.cell
    ((Nat.mul_le_mul_right _ card_floor).trans (two_pow_mul_card_lit_le hk hC chunk parts card_node)) big
  ⟨label, col, meets, finrank_le_of_meets hk hC chunk parts card_node meets⟩

end Pke.Keys.Shape

namespace Pke.Keys

open Filter Notions

namespace Shape.Fits

variable {τ : Shape} {n : ℕ} {floor : Fin n → τ.Floor} {ka k m a g u : ℕ} (h : τ.Fits floor ka k m a g u)
include h

/-- There are at least 10ℓ coordinates. -/
theorem short : 10 * (k * u) ≤ n := by
  have φ : τ.Floor := (⟨0, by have := h.blocks; omega⟩, ⟨0, by have := τ.steps_pos; omega⟩)
  have := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 4 (Nat.pow_pos h.g_pos))).trans ((h.wide φ).trans (h.cols φ))
  omega

/-- The products into which an array splits at one node are indexed by a set of at most 2^u elements. -/
theorem card_index : Fintype.card (Node.Index g τ.h) ≤ 2 ^ u := (Node.card_index_le ..).trans h.index

/-- For every small signature, some labels and columns make the system κ-wise 10ℓ-intersecting. -/
theorem exists_meets {N : ℕ} (hk : ka * (N + 4) < k) {C : Codes} (hC : C.Small m N u) :
    ∃ label col, (system (C := C) floor label col).Meets ka (10 * (k * u)) :=
  let ⟨label, col, meets, _⟩ := exists_meets_finrank_le floor hk hC h.blocks h.floors h.chunk h.parts h.card_floor
    h.card_node h.big
  ⟨label, col, meets⟩

/-- For such a system, U_κ has dimension at most 2^(n − 9ℓ). -/
theorem finrank_le {N : ℕ} (hk : ka * (N + 4) < k) {C : Codes} (hC : C.Small m N u) {σ : System τ.Node C (Fin n)}
    (meets : σ.Meets ka (10 * (k * u))) : Module.finrank F2 (σ.space ka) * 2 ^ (9 * (k * u)) ≤ 2 ^ n :=
  finrank_le_of_meets hk hC h.chunk h.parts h.card_node meets

end Shape.Fits

variable {Nd J X : Type} {C : Codes} [Fintype Nd] [Fintype J] [DecidableEq X] (σ : System Nd C X)

/-- A pad for the truncated tree (Definition 18.10) has one product for each inner node and each index in J, so at most
2^(2u) of them. -/
theorem System.card_padTree_node {u : ℕ} (hNd : Fintype.card Nd ≤ 2 ^ u) (hJ : Fintype.card J ≤ 2 ^ u)
    (d lam : ℕ) : Fintype.card (σ.padTree J d lam).Node ≤ 2 ^ (2 * u) := by
  rw [two_mul, pow_add]
  exact (Fintype.card_prod ..).trans_le (Nat.mul_le_mul ((Fintype.card_subtype_le _).trans hNd) hJ)

/-- The mask of such a pad has at most one summand for each node. -/
theorem System.card_padTree_leaf (d lam : ℕ) :
    Fintype.card (σ.padTree J d lam).Leaf ≤ Fintype.card Nd := Fintype.card_subtype_le _

end Pke.Keys
