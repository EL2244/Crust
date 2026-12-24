import Mathlib
import Shared.Cryptography.Basic
import Shared.Cryptography.Noise.FixedWeight
import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Complexity.PolyTime.Calculus.MoreLists
import Shared.Complexity.PolyTime.Calculus.Strings

/-! # Vectors of bits, and how a sparse vector is written -/

noncomputable section
namespace Homomorphic
open Complexity Cryptography Finset
open Matrix (of)
open scoped Matrix

variable {ι κ : Type} {n w : ℕ}

theorem bit_ne_zero : ∀ {b : F2}, b ≠ 0 ↔ b = 1 := by decide

/-- The vector whose ones are the members of `P`. -/
def mark (P : Finset ι) : ι → F2 := Set.indicator P 1

theorem mark_apply [DecidableEq ι] (P : Finset ι) (q : ι) : mark P q = if q ∈ P then 1 else 0 := by
  simp [mark, Set.indicator_apply]

theorem mark_union [DecidableEq ι] {A B : Finset ι} (h : Disjoint A B) : mark (A ∪ B) = mark A + mark B := by
  rw [mark, coe_union]
  exact Set.indicator_union_of_disjoint (disjoint_coe.2 h) 1

theorem mark_insert [DecidableEq ι] {A : Finset ι} {q : ι} (h : q ∉ A) : mark (insert q A) = mark {q} + mark A := by
  rw [insert_eq, mark_union (disjoint_singleton_left.2 h)]

section
variable [Fintype ι]

@[simp] theorem weight_mark (P : Finset ι) : hammingNorm (mark P) = #P := by classical simp [hammingNorm, mark_apply]

/-- Adding some of its own ones to a vector removes them. -/
theorem weight_add_mark {v : ι → F2} {P : Finset ι} (h : ∀ q ∈ P, v q = 1) : hammingNorm (v + mark P) + #P = hammingNorm v := by
  rw [← weight_mark P]
  simp only [hammingNorm_eq_sum, ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  by_cases mem : q ∈ P <;> simp [mark, mem, h q, CharTwo.add_self_eq_zero]

theorem sum_eq_weight (v : ι → F2) : ∑ i, v i = hammingNorm v := by simp only [F2.sum_eq_card, hammingNorm, bit_ne_zero]

/-- The product `x ᵥ* of rows` is the sum of the rows that `x` selects. -/
theorem mark_vecMul (P : Finset ι) (rows : ι → κ → F2) : mark P ᵥ* of rows = ∑ i ∈ P, rows i := by
  classical
  ext q
  simp [Matrix.vecMul, dotProduct, mark_apply]

theorem weight_vecMul_le [Fintype κ] {k : ℕ} (rows : ι → κ → F2) (h : ∀ i, hammingNorm (rows i) ≤ k) (x : ι → F2) :
    hammingNorm (x ᵥ* of rows) ≤ k * hammingNorm x := by
  rw [(Matrix.vecMul_eq_sum x (of rows)).trans (F2.sum_smul_eq univ x rows)]
  calc _ ≤ ∑ i with x i = 1, hammingNorm (rows i) :=
        le_sum_of_subadditive (fun v : κ → F2 => hammingNorm v) (by simp) (fun v v' => hammingNorm_add_le v v') _ rows
    _ ≤ #{i | x i = 1} • k := sum_le_card_nsmul _ _ k fun i _ => h i
    _ = _ := by simp only [hammingNorm, bit_ne_zero, smul_eq_mul, mul_comm]

end

/-- The positions of the ones, in increasing order. -/
def ones (v : Str n) : List (Fin n) := (List.finRange n).filter fun q => v q = 1

@[simp] theorem mem_ones {v : Str n} {q : Fin n} : q ∈ ones v ↔ v q = 1 := by simp [ones]

theorem nodup_ones (v : Str n) : (ones v).Nodup := (List.nodup_finRange n).filter _

theorem length_ones (v : Str n) : (ones v).length = hammingNorm v := by
  rw [← List.toFinset_card_of_nodup (nodup_ones v)]
  exact congrArg card (by ext; simp only [List.mem_toFinset, mem_ones, mem_filter, mem_univ, true_and, bit_ne_zero])

/-- A vector of length `n` and weight at most `w`, written as a list of positions that is padded to the length `w`. -/
abbrev Sparse (n w : ℕ) : Type := Fin w → Option (Fin n)

/-- The vector that the list stands for. -/
def dense (a : Sparse n w) : Str n := fun q => if ∃ j, a j = some q then 1 else 0

/-- The list of the first `w` ones of a vector. -/
def sparse (w : ℕ) (v : Str n) : Sparse n w := fun j => (ones v)[j.val]?

theorem weight_dense_le (a : Sparse n w) : hammingNorm (dense a) ≤ w :=
  calc hammingNorm (dense a) ≤ #(univ.image a) :=
        card_le_card_of_injOn some (fun q hq => by simpa [dense] using hq) fun _ _ _ _ => Option.some.inj
    _ ≤ w := card_image_le.trans (by simp)

theorem dense_sparse {v : Str n} (h : hammingNorm v ≤ w) : dense (sparse w v) = v := by
  funext q
  have listed : (∃ j, sparse w v j = some q) ↔ v q = 1 := by
    rw [← mem_ones, List.mem_iff_getElem?]
    refine ⟨fun ⟨j, hj⟩ => ⟨j, hj⟩, fun ⟨j, hj⟩ => ⟨⟨j, ?_⟩, hj⟩⟩
    exact (List.getElem?_eq_some_iff.1 hj).1.trans_le ((length_ones v).trans_le h)
  rcases F2.eq_zero_or_one (v q) with eq | eq <;> simp [dense, listed, eq]

section
variable {α : Type} {e : α → Tree} {n w : α → ℕ}

@[ptime] theorem ptime_ones {v : ∀ a, Str (n a)} (hv : PTime e v) : PTime e fun a => ones (v a) := by
  have := PTime.of_listed_fin hv.listed
  unfold ones
  ptime

@[ptime] theorem ptime_dense {x : ∀ a, Sparse (n a) (w a)} (hn : PTime e n) (hx : PTime e x) : PTime e fun a => dense (x a) := by
  have := hx.listed
  unfold dense
  ptime

@[ptime] theorem ptime_sparse {v : ∀ a, Str (n a)} (hw : PTime e w) (hv : PTime e v) : PTime e fun a => sparse (w a) (v a) := by
  unfold sparse
  ptime

@[ptime] theorem ptime_mark {P : ∀ a, Finset (Fin (n a))} (hn : PTime e n) (hP : PTime e P) : PTime e fun a => mark (P a) :=
  .congr (f := fun a q => if q ∈ P a then 1 else 0) (by ptime) fun _ => funext (mark_apply _)

end

end Homomorphic
