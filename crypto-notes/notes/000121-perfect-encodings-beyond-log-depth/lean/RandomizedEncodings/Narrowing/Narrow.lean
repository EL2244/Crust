import RandomizedEncodings.Narrowing.Interpolation
import RandomizedEncodings.Sums.Passes

/-! # One round of narrowing (the first half of Lemma 11.2)

A parity of the outputs of a wide slice is a long sum of values of the polynomial that interpolates the slice. A chain
of links leads from it to short sums of values, and each of those is a parity of the outputs of a narrow circuit. -/

noncomputable section

namespace RandomizedEncodings.Narrowing

open Complexity Finset MvPolynomial Sums

/-- `O` is the set of outputs of a slice with the inputs `S`: at most `2 ^ width` predicates, of depth `depth`. -/
structure IsSlice {Y : Type} (width depth : ℕ) (O : Finset (Y → F2)) (S : Set (Y → F2)) : Prop where
  card_le : #O ≤ 2 ^ width
  hasDepth : ∀ f ∈ O, HasDepth S depth f

/-- For a slice of depth `h` with `2 ^ (m h)` outputs there are `2 ^ w` narrow circuits, of depth `D` with `2 ^ D`
outputs, such that `τ` links lead from any parity of the outputs to parities of the outputs of single narrow
circuits. -/
def Narrows (ϰ ρ w τ m h D : ℕ) : Prop :=
  ∀ (Y : Type) (O : Finset (Y → F2)) (S : Set (Y → F2)), IsSlice (m * h) h O S →
    ∃ 𝒪 : Finset (Finset (Y → F2)), #𝒪 ≤ 2 ^ w ∧ (∀ O' ∈ 𝒪, IsSlice D D O' (parities S)) ∧
      ∀ ψ ∈ parities (O : Set (Y → F2)), ∃ M : Finset (Y → F2), #M ≤ 2 ^ w ∧ Chain ϰ ρ w τ {ψ} ↑M ∧
        ∀ φ ∈ M, ∃ O' ∈ 𝒪, φ ∈ parities (O' : Set (Y → F2))

variable {Y K : Type} [Field K] [Fintype K] [Algebra F2 K] {ϰ ρ w τ m h j b p D : ℕ}

/-- The parities of the outputs of a slice are linear functionals of one polynomial with shallow values. -/
theorem IsSlice.exists_polynomial {O : Finset (Y → F2)} {S : Set (Y → F2)} (hO : IsSlice (m * h) h O S) (hm : 1 ≤ m)
    (large : 2 ^ (h + 1) ≤ Fintype.card K) (small : Fintype.card K ≤ 2 ^ 2 ^ j) :
    ∃ g : Y → MvPolynomial (Fin m) K, (∀ y i, degreeOf i (g y) < 2 ^ (h + 1 + (h + 1))) ∧
      (∀ x, FieldDepth (parities S) (h * (j + 3)) fun y => eval x (g y)) ∧
      ∀ ψ ∈ parities (O : Set (Y → F2)),
        ∃ φ : MvPolynomial (Fin m) K →ₗ[K] K, ∀ y, φ (g y) = algebraMap F2 K (ψ y) := by
  classical
  obtain ⟨U, -, hU⟩ := exists_subset_card_eq (s := (univ : Finset K)) large
  obtain ⟨place⟩ : Nonempty (↥(insert 1 O) ↪ (Fin m → U)) := Function.Embedding.nonempty_of_card_le <|
    calc _ = #(insert 1 O) := Fintype.card_coe _
      _ ≤ 2 ^ (m * h + 1) := by
        have := card_insert_le 1 O; have := hO.card_le; have := Nat.two_pow_pos (m * h); omega
      _ ≤ 2 ^ ((h + 1) * m) := Nat.pow_le_pow_right two_pos (by linarith)
      _ = _ := by simp [hU, pow_mul]
  let point (o : ↥(insert 1 O)) : Fin m → K := fun i => place o i
  have distinct : Function.Injective point := fun _ _ e => place.injective (funext fun i => Subtype.ext (congrFun e i))
  obtain ⟨g, degree, on_grid, depth⟩ := exists_interpolation (S := S) small U h (Function.extend point Subtype.val 1)
    fun x => by
      by_cases hx : ∃ o, point o = x
      · obtain ⟨⟨o, ho⟩, rfl⟩ := hx
        rw [distinct.extend_apply]
        obtain rfl | ho := mem_insert.1 ho
        exacts [.const 1, hO.hasDepth o ho]
      · rw [Function.extend_apply' _ _ _ hx]
        exact .const 1
  refine ⟨g, fun y i => ?_, depth, fun ψ hψ => ?_⟩
  · have := degree y i
    rw [hU, ← pow_add] at this
    exact (Nat.lt_add_of_pos_right (Nat.two_pow_pos _)).trans_le this
  induction hψ using Submodule.span_induction with
  | mem o ho =>
    let o' : ↥(insert 1 O) := ⟨o, by simpa using ho⟩
    exact ⟨(aeval (point o')).toLinearMap, fun y => (on_grid y (point o') fun i => (place o' i).2).trans
      (by rw [distinct.extend_apply])⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ h h' =>
    obtain ⟨φ, h⟩ := h
    obtain ⟨φ', h'⟩ := h'
    exact ⟨φ + φ', by simp [h, h']⟩
  | smul c _ _ h =>
    obtain ⟨φ, h⟩ := h
    rcases F2.eq_zero_or_one c with rfl | rfl
    exacts [⟨0, by simp⟩, ⟨φ, by simpa using h⟩]

/-- Short sums of values of that polynomial are narrow circuits. -/
theorem narrows_of_shortens (short : Shortens K m ϰ ρ w τ (2 ^ b) (2 ^ p)) (hm : 1 ≤ m)
    (large : 2 ^ (h + 1) ≤ Fintype.card K) (small : Fintype.card K ≤ 2 ^ 2 ^ j) (hb : h + 1 + (h + 1) ≤ b)
    (width : p + j ≤ D) (depth : h * (j + 3) ≤ D) : Narrows ϰ ρ w τ m h D := by
  classical
  intro Y O S hO
  obtain ⟨𝒳, h𝒳, few_points, chain⟩ := short
  obtain ⟨g, degree, shallow, functional⟩ := hO.exists_polynomial hm large small
  obtain ⟨n, hn, basis, coordinate, expand⟩ := exists_coordinates small
  let bits (points : Finset (Fin m → K)) : Finset (Y → F2) :=
    image₂ (fun x ι y => coordinate ι (eval x (g y))) points univ
  have bits_span (points) : Submodule.span F2 (valueBits g points) ≤ parities (bits points : Set (Y → F2)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, χ, rfl⟩
    have : (fun y => χ (eval x (g y))) = ∑ ι, χ (basis ι) • fun y => coordinate ι (eval x (g y)) :=
      funext fun y => (expand χ _).trans (by simp [Finset.sum_apply, mul_comm])
    rw [this]
    exact Submodule.sum_mem _ fun ι _ =>
      Submodule.smul_mem _ _ (mem_parities (mem_image₂.2 ⟨x, hx, ι, mem_univ ι, rfl⟩))
  refine ⟨𝒳.image bits, card_image_le.trans h𝒳, fun _ h => ?_, fun ψ hψ => ?_⟩
  · obtain ⟨points, hpoints, rfl⟩ := mem_image.1 h
    refine ⟨(card_image₂_le _ _ _).trans (le_trans ?_ (Nat.pow_le_pow_right two_pos width)), fun _ hf => ?_⟩
    · rw [pow_add]
      exact Nat.mul_le_mul (few_points _ hpoints) (by simpa using hn)
    · obtain ⟨x, -, ι, -, rfl⟩ := mem_image₂.1 hf
      exact (shallow x (coordinate ι)).mono depth
  · obtain ⟨φ, hφ⟩ := functional ψ hψ
    obtain ⟨χ, hχ⟩ := Module.Projective.exists_dual_eq_one F2 (one_ne_zero (α := K))
    obtain ⟨M, hM, links, sums⟩ := chain Y χ φ g fun y i => (degree y i).trans_le (Nat.pow_le_pow_right two_pos hb)
    refine ⟨M, hM, by simpa [hφ, Algebra.algebraMap_eq_smul_one, hχ] using links, fun f hf => ?_⟩
    obtain ⟨points, hpoints, hf⟩ := sums f hf
    exact ⟨bits points, mem_image_of_mem _ hpoints, bits_span points hf⟩

end RandomizedEncodings.Narrowing
