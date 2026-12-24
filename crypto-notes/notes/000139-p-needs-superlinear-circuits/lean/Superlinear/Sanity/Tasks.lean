import Superlinear.Language.Parts
import Superlinear.SignedSums
import Shared.Probability.Fourier.Binary
import Shared.Probability.Uniform

/-! # Wrong answers are wrong

A task has exactly one right answer when its promise is met, a blind guess has a negligible correlation, and data cannot
be moved without gates. -/

noncomputable section
namespace Superlinear.Sanity
open Complexity Matrix Finset Language

/-! ## The language -/

/-- An input of 26 bits with `w = 2` and one list. The first word of `a` is given, and its other words are 0. The words
of `Y` are 0, 0, 0, 1, and those of `Z` are 1, 0, 0, 0. -/
def shortInput (low high : Bool) : List Bool :=
  [false, true] ++
  [low, high, false, false, false, false, false, false] ++
  [false, false, false, false, false, false, true, false] ++
  [true, false, false, false, false, false, false, false]

/-- The answer is yes just when the first word of `a` points at the last word of `Y`. -/
theorem lookupParity_follows_address (low high : Bool) :
    shortInput low high ∈ lookupParity ↔ low = true ∧ high = true := by
  have power : Nat.isPowerOfTwo 2 := ⟨1, rfl⟩
  have header : numberAt (shortInput low high) 0 (headerLength (shortInput low high).length) = 2 := by
    revert low high
    decide +kernel
  rw [mem_lookupParity, header, AcceptsWith, and_iff_right power]
  revert low high
  decide +kernel

/-! ## Sorting and solving -/

/-- If the keys are distinct, the only right answer has each word at the place of its key. -/
theorem sorts_iff {w : ℕ} (key : Equiv.Perm (Word w)) (word sorted : Word w → Word w) :
    Sorts w (key, word) sorted ↔ sorted = word ∘ key.symm :=
  ⟨fun h => funext fun j => by simpa using h key.injective (key.symm j), fun h _ i => by simp [h]⟩

/-- If the matrix is invertible, the only right answer is the first coordinate of the solution. -/
theorem firstCoordinate_iff {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) F2} {u : Word (n + 1)}
    (invertible : IsUnit (A + diagonal u)) (x : Word (n + 1)) (answer : F2) :
    FirstCoordinate A (u, (A + diagonal u) *ᵥ x) answer ↔ answer = x 0 :=
  ⟨fun h => h invertible x rfl n.succ_pos,
    fun h _ _ solves _ => by rw [mulVec_injective_iff_isUnit.2 invertible solves]; exact h⟩

/-- A matrix of ones is sparse with three rows, and not with four. -/
theorem sparse_ones : Sparse (of fun _ _ : Fin 3 => 1) ∧ ¬Sparse (of fun _ _ : Fin 4 => 1) := by
  unfold Sparse
  decide

/-! ## Guessing -/

/-- A constant guess has a correlation of 1/2 for each bit of `Y`. Theorem 7.4 sets its limit above this. -/
theorem meanCorrelation_constant {t w : ℕ} (labels : Lists t w (2 * w)) :
    meanCorrelation labels (fun _ => 1) = 1 / 2 ^ (t * w * 2 ^ w) := by
  have inner (Y : Lists t w w) :
      ((unif (Lists t w w)).ex fun Z => bitSign (∑ ι, ∑ j, Y ι j ⬝ᵥ Z ι j)) = if Y = 0 then 1 else 0 := by
    simp only [bitSign_sum]
    rw [ex_unif_prod fun ι (Z : Word w → Word w) => ∏ j, bitSign (Y ι j ⬝ᵥ Z j)]
    simp only [fun ι => ex_unif_prod fun j (Z : Word w) => bitSign (Y ι j ⬝ᵥ Z), Cube.ex_bitSign_dotProduct,
      prod_boole, mem_univ, true_imp_iff, funext_iff (f := Y), Pi.zero_apply]
    simp only [← funext_iff]
    congr!
  have zero (π : Fin t → Equiv.Perm (Word w)) (Y : Lists t w w) : permute π Y = 0 ↔ Y = 0 :=
    ⟨fun h => funext fun ι => funext fun j => by simpa [permute] using congrFun₂ h ι (π ι j), by rintro rfl; rfl⟩
  simp only [meanCorrelation, ex_unif_pair, one_mul, inner, zero, ← Law.pr_eq, pr_unif_eq, Law.ex_const]
  rw [abs_of_nonneg (by positivity)]
  simp [← pow_mul]
  ring_nf

/-! ## Moving data -/

/-- Without gates, a signed sum that is within 1/2 of `F` vanishes just where an input bit or a constant does. -/
theorem exists_wire_of_overhead_zero {α : Type} [Bits α] {F : α → ℝ} {data : ℕ} (pos : 0 < data)
    (h : HasOverhead F data 0) :
    ∃ wire ∈ inputs α, ∀ x, (F x = 0 → wire x = 0) ∧ (F x = 1 → wire x ≠ 0) := by
  obtain ⟨F', ⟨z, e, σ, he, hz, ⟨n, hn, S, gates, outputs⟩, value⟩, near⟩ := h 1 le_rfl
  obtain rfl : z = 0 := by simpa using hz
  obtain rfl : e = 0 := by simpa using he
  obtain rfl : n = 0 := by simpa using hn
  cases gates
  have half : (1 : ℝ) / 2 ^ (1 * data) ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (le_self_pow₀ one_le_two (by omega))
  refine ⟨fun x => (σ (x, 0)).1, ?_, fun x => ?_⟩
  · obtain ⟨i | i, same⟩ | ⟨c, same⟩ := outputs (.inl ())
    · exact .inl ⟨i, funext fun x => congrFun same (x, 0)⟩
    · exact i.1.elim0
    · exact .inr ⟨c, funext fun x => congrFun same (x, 0)⟩
  · have close := abs_le.1 ((near x).trans half)
    rw [value, Fintype.sum_subsingleton _ 0, pow_zero, div_one, signedValue] at close
    beta_reduce
    constructor
    · intro zero
      by_contra nonzero
      rw [ite_eq_right nonzero, zero] at close
      rcases bitSign_eq_or (σ (x, 0)).2 with sign | sign <;> rw [sign] at close <;> norm_num at close
    · intro one zero
      rw [ite_eq_left zero, one] at close
      norm_num at close

theorem translations_need_gates (p : ℕ) : ¬TranslationsHaveOverhead p 0 := by
  rintro ⟨S, hS, free⟩
  obtain ⟨wire, isInput, decides⟩ := exists_wire_of_overhead_zero (by positivity) free
  have accepts := (decides (0, 0, 0)).2 (by simp [translations])
  have rejects := (decides (0, 0, 1)).1 (ite_eq_right fun h => one_ne_zero (α := F2) (h ⟨0, hS⟩ 0))
  obtain ⟨i, rfl⟩ | ⟨c, rfl⟩ := isInput
  · rcases i with _ | _ | _ <;> exact accepts rfl
  · exact accepts rejects

theorem lookups_need_gates {p : ℕ} (hp : 0 < p) : ¬LookupsHaveOverhead p 0 := by
  rintro ⟨m, -, free⟩
  obtain ⟨wire, isInput, decides⟩ := exists_wire_of_overhead_zero (by positivity) free
  have accepts := (decides (fun _ => (1, 0), 0)).2 (by simp [lookups])
  -- A table with a 0 at the address `a + 1` only, which is looked up.
  have rejects (a : Word p) :=
    (decides (fun b => (if b = a + 1 then 0 else 1, 0), fun _ => a + 1)).1 (by simp [lookups])
  obtain ⟨⟨a, _ | _⟩ | _, rfl⟩ | ⟨c, rfl⟩ := isInput
  · have other : a ≠ a + 1 := fun h => one_ne_zero (α := F2) (congrFun (left_eq_add.1 h) ⟨0, hp⟩)
    exact one_ne_zero ((ite_eq_right other).symm.trans (rejects a))
  · exact accepts rfl
  · exact accepts rfl
  · exact accepts (rejects 0)

end Superlinear.Sanity
