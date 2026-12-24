import ShiftConjugacy.Words.Rounding.RealMatrices
import ShiftConjugacy.Words.Rotations
/-!
# Rounding the contraction

This is Step 3 of the proof of Proposition 7.4, and Figure 2. Fix a homomorphism φ that kills the small closed words.
The roundings of two neighbouring nodes differ by a small word, and its image under φ labels the edge between them. The
labels around a cell multiply to 1. So the product of the labels along a row does not change from one row to the next.

No finite set of rows is chosen. There is a row for every θ in [0, 1], and its product is locally constant in θ.
-/
namespace ShiftConjugacy.Rounding
open PowerSeries Matrix Finset Filter Topology WordGroups
noncomputable section
variable [Radius] {ι G : Type} [Fintype ι] [DecidableEq ι] [Group G] {φ : Matrix ι ι 𝒮 → G} {P : Matrix ι ι 𝒮}
  {a : 𝒮} {i j : ι} {m l : ℕ} {ε : ℝ}

/-! ## Cutting the word into small letters -/

/-- The entry is divisible by t^l, and is no larger than t^l. -/
def FineEntry (l : ℕ) (a : 𝒮) : Prop := X ^ l ∣ 𝒮.lim a ∧ NormLE (𝒮.lim a) (r ^ l)

/-- An entry that is divisible by t^l is a sum of monomials ±t^k with k ≥ l and of a small tail. -/
theorem cut_letter (hij : i ≠ j) (ha : X ^ l ∣ 𝒮.lim a) : WordWith (FineEntry l) (𝐞 i j a) := by
  let H : AddSubgroup 𝒮 :=
    { carrier := {a | WordWith (FineEntry l) (𝐞 i j a)}
      zero_mem' := by rw [Set.mem_ofPred_eq, transvection_zero]; exact .one
      add_mem' := fun h h' => by
        rw [Set.mem_ofPred_eq, ← transvection_mul_transvection_same _ _ hij]; exact WordWith.mul h h'
      neg_mem' := fun h => by
        rw [Set.mem_ofPred_eq, ← letter_inv hij]
        exact WordWith.inv' h fun a h => by rw [FineEntry, map_neg]; exact ⟨dvd_neg.2 h.1, h.2.neg⟩ }
  have head (K) : ∃ s ∈ H, 𝒮.lim s = truncate K (𝒮.lim a) := by
    induction K with
    | zero => exact ⟨0, zero_mem _, by simp [truncate]⟩
    | succ K ih =>
      obtain ⟨s, hs, e⟩ := ih
      rw [truncate_succ]
      by_cases low : K < l
      · exact ⟨s, hs, by simp [e, X_pow_dvd_iff.1 ha K low]⟩
      obtain ⟨t, ht⟩ := 𝒮.exists_lift (normLE_X_pow K).mem
      have monomial : t ∈ H := WordWith.letter hij (by
        rw [FineEntry, ht]; exact ⟨pow_dvd_pow _ (by omega), (normLE_X_pow K).mono (r_pow_anti (by omega))⟩)
      exact ⟨s + coeff K (𝒮.lim a) • t, add_mem hs (zsmul_mem monomial _), by simp [e, ht]⟩
  obtain ⟨K, late, small⟩ := ((eventually_ge_atTop l).and (a.lim_mem.choose_spec.tail (r_pow_pos l))).exists
  obtain ⟨s, hs, e⟩ := head K
  have tail : a - s ∈ H := WordWith.letter hij (by
    rw [FineEntry, map_sub, e]; exact ⟨(pow_dvd_pow _ late).trans (dvd_sub_truncate _ _), small⟩)
  have sum := add_mem tail hs
  rwa [sub_add_cancel] at sum

theorem cut_word (h : WordWith (· ∈ tIdeal l) P) : WordWith (FineEntry l) P := by
  induction h with
  | one => exact .one
  | step hij ha _ ih => exact (cut_letter hij (mem_tIdeal.1 ha)).mul ih

theorem longWord_dilate (h : WordWith (FineEntry l) P) (θ : ℝ) : LongWord l ((P.map 𝒮.lim).map (dilate θ)) :=
  h.map ((dilate θ).comp 𝒮.lim) fun _ ha => dvd_dilate ha.1 θ

/-! ## Labelling the edges -/

/-- If φ kills the small closed words, its value on a small word depends only on the limit. -/
theorem exists_value_on_limits (hφ : WordHom φ) (kills : ∀ P, WeightLE P ε → Closed P → φ P = 1) :
    ∃ value : SeriesMatrix ι → G, ∀ P, WeightLE P (ε / 2) → value (P.map 𝒮.lim) = φ P := by
  have choice (A : SeriesMatrix ι) : ∃ g, ∀ P, WeightLE P (ε / 2) → P.map 𝒮.lim = A → g = φ P := by
    by_cases hA : LimitOfWeight A (ε / 2)
    · obtain ⟨Q, hQ, rfl⟩ := hA
      refine ⟨φ Q, fun P hP same => inv_mul_eq_one.1 ?_⟩
      rw [← hφ.inv hQ.word, ← hφ.mul hQ.word.inv hP.word]
      refine kills _ ((hQ.inv.mul hP).mono (by linarith)) ⟨hQ.word.inv.mul hP.word, ?_⟩
      rw [Matrix.map_mul, same, ← Matrix.map_mul, hQ.word.inv_mul, map_one_matrix]
    · exact ⟨1, fun P hP e => absurd ⟨P, hP, e⟩ hA⟩
  choose value spec using choice
  exact ⟨value, fun P hP => spec _ P hP rfl⟩

/-- `label A B` is the label of the edge from the node B to a close node A. -/
structure Labelling (φ : Matrix ι ι 𝒮 → G) (m l : ℕ) (label : RealMatrix ι → RealMatrix ι → G) : Prop where
  lt : m < l
  /-- The labels around a triangle multiply to 1. -/
  triangle : ∀ {A B C}, LongWord l A → LongWord l B → LongWord l C → Close m A B → Close m B C →
    label A B * label B C = label A C
  /-- In the row θ = 1, the labels are the letters of the word. -/
  letter : ∀ {i j a} {A : SeriesMatrix ι}, i ≠ j → FineEntry l a → IsUnit A.det →
    label ((𝐞 i j (𝒮.lim a) * A).map (dilate 1)) (A.map (dilate 1)) = φ (𝐞 i j a)

/-- **Rounding gives labels**, with a degree `l` that depends only on ε and the size of the matrices. -/
theorem exists_labelling (o : ι) (hε : 0 < ε) : ∃ m l, ∀ {G : Type} [Group G] {φ : Matrix ι ι 𝒮 → G}, WordHom φ →
    (∀ P, WeightLE P ε → Closed P → φ P = 1) → ∃ label, Labelling φ m l label := by
  obtain ⟨m, l₀, round, lt, rule⟩ := exists_roundingRule o (η := ε / 4) (by linarith)
  obtain ⟨l, le, small⟩ := ((eventually_ge_atTop l₀).and (r_pow_small (half_pos hε))).exists
  have long {A : RealMatrix ι} (h : LongWord l A) : LongWord l₀ A := h.mono fun _ => (pow_dvd_pow _ le).trans
  refine ⟨m, l, fun {G} _ φ hφ kills => ?_⟩
  obtain ⟨value, spec⟩ := exists_value_on_limits hφ kills
  refine ⟨fun A B => value (round A * (round B)⁻¹), by omega, fun hA hB hC AB BC => ?_, fun hij ha unit => ?_⟩
  · obtain ⟨P, hP, first⟩ := rule.small (long hA) (long hB) AB
    obtain ⟨Q, hQ, second⟩ := rule.small (long hB) (long hC) BC
    rw [← first, ← second, spec P (hP.mono (by linarith)), spec Q (hQ.mono (by linarith)), ← hφ.mul hP.word hQ.word,
      ← spec _ ((hP.mul hQ).mono (by linarith)), Matrix.map_mul, first, second, mul_assoc,
      nonsing_inv_mul_cancel_left _ _ (rule.unit (long hB))]
  · rw [rule.integer, rule.integer, mul_nonsing_inv_cancel_right _ _ unit, ← letter_map,
      spec _ (.letter hij (ha.2.mono small.le))]

/-! ## The product along a row -/

variable {label : RealMatrix ι → RealMatrix ι → G} {A : SeriesMatrix ι} {row : ℝ → G}

/-- `row θ` behaves like the product of the labels along a row of the grid that leads from I to A(θt): it is trivial at
θ = 0, and two nearby rows differ by the label of the edge between their ends. -/
structure RowProducts (label : RealMatrix ι → RealMatrix ι → G) (A : SeriesMatrix ι) (row : ℝ → G) : Prop where
  bottom : row 0 = 1
  next : ∀ θ ∈ Set.Icc 0 1, ∀ᶠ θ' in 𝓝[Set.Icc 0 1] θ, row θ' = label (A.map (dilate θ')) (A.map (dilate θ)) * row θ

namespace Labelling
variable (h : Labelling φ m l label)
include h

theorem self {A : RealMatrix ι} (hA : LongWord l A) : label A A = 1 :=
  mul_eq_left.1 (h.triangle hA hA hA (.refl m A) (.refl m A))

/-- One more letter adds a column of cells, and each cell consists of two triangles. -/
theorem add_column (rows : RowProducts label A row) (hA : Word 𝒪 A) (long : ∀ θ, LongWord l (A.map (dilate θ)))
    (hij : i ≠ j) (ha : FineEntry l a) : RowProducts label (𝐞 i j (𝒮.lim a) * A)
      fun θ => label ((𝐞 i j (𝒮.lim a) * A).map (dilate θ)) (A.map (dilate θ)) * row θ where
  bottom := by
    simp only [Matrix.map_mul, letter_map, dilate_zero (const_of_dvd ha.1 (Nat.zero_lt_of_lt h.lt)), transvection_zero,
      one_mul, h.self (long 0), rows.bottom]
  next θ hθ := by
    have long' (θ) : LongWord l ((𝐞 i j (𝒮.lim a) * A).map (dilate θ)) := by
      rw [Matrix.map_mul, letter_map]; exact (long θ).step hij (dvd_dilate ha.1 θ)
    have small : NormLE (𝒮.lim a) (r ^ m) := ha.2.mono (r_pow_anti h.lt.le)
    filter_upwards [rows.next θ hθ, close_dilate hA hθ m, close_dilate (hA.step hij a.lim_mem) hθ m,
      self_mem_nhdsWithin] with θ' before left right hθ'
    rw [before, ← mul_assoc, ← mul_assoc, h.triangle (long' θ') (long θ') (long θ) (close_letter i j A small hθ') left,
      h.triangle (long' θ') (long' θ) (long θ) right (close_letter i j A small hθ)]

/-- Every word in small long letters has row products, and the top one is its image under φ. -/
theorem exists_rows (hφ : WordHom φ) (hP : WordWith (FineEntry l) P) :
    ∃ row, RowProducts label (P.map 𝒮.lim) row ∧ row 1 = φ P := by
  induction hP with
  | one =>
    refine ⟨fun _ => 1, ⟨rfl, fun θ _ => .of_forall fun θ' => ?_⟩, hφ.one.symm⟩
    simp only [map_one_matrix, h.self .one, mul_one]
  | step hij ha hP ih =>
    obtain ⟨row, rows, top⟩ := ih
    have word : Word 𝒪 _ := hP.map 𝒮.lim fun a _ => a.lim_mem
    rw [Matrix.map_mul, letter_map]
    refine ⟨_, h.add_column rows word (longWord_dilate hP) hij ha, ?_⟩
    rw [h.letter hij ha word.unit, top, hφ.mul (inEL_letter hij) (inEL_of hP)]

end Labelling
end
end ShiftConjugacy.Rounding
