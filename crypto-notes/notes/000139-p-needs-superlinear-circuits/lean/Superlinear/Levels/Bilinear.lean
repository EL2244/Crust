import Superlinear.Levels.SmallBias

/-! # Bilinear generators of small bias (Lemma 18.2)

Let `V` be the generator matrix of a code of length `n` whose dimension and distance are both `x`. The seed is a pair
`(a, b)` of arrays that have one block of `q` bits for each column `u` of `V`. The output consists of the bits

    β(p, p', i) = ∑ u, V(i, u) a(u, p) b(u, p').

So `2 n q` bits are stretched to `q² x` bits. A parity of the output is a sum of bilinear forms, one for each column, in
independent blocks. If the parity is not empty, at least `x` of these forms are nonzero, by the distance of the code.
Each nonzero form halves the bias. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset

/-! ## One bilinear form -/

/-- A nonzero bilinear form, plus any linear form, has bias at most one half. If the form is 1 at `(e, e')`, then on
every square with the sides `e` and `e'` the four signs multiply to -1, so two of them cancel. -/
theorem bilinear_bias {X : Type} [Strings X] [Fintype X] [AddCommGroup X] [LinearBits X] {form : X → X → F2}
    (left : ∀ a a' b, form (a + a') b = form a b + form a' b) (right : ∀ a b b', form a (b + b') = form a b + form a b')
    {e e' : X} (nonzero : form e e' = 1) (ξ ζ : X) :
    |(unif X).ex fun a => (unif X).ex fun b => character ξ a * character ζ b * bitSign (form a b)| ≤ 1 / 2 := by
  let sign (a b : X) : ℝ := character ξ a * character ζ b * bitSign (form a b)
  have cancel (s s' : F2) : |1 + bitSign s + bitSign s' - bitSign s * bitSign s'| = 2 := by
    rcases bitSign_eq_or s with h | h <;> rcases bitSign_eq_or s' with h' | h' <;> rw [h, h'] <;> norm_num
  have square (a b : X) : |sign a b + sign a (b + e') + (sign (a + e) b + sign (a + e) (b + e'))| ≤ 2 := by
    have size : |sign a b| = 1 := by simp [sign, abs_mul]
    rw [← one_mul 2, ← size, ← cancel (bits ξ ⬝ᵥ bits e + form e b) (bits ζ ⬝ᵥ bits e' + form a e'), ← abs_mul]
    refine (congrArg abs ?_).le
    simp only [sign, character_add, left, right, nonzero, bitSign_add, bitSign_one]
    unfold character
    ring
  -- Each corner of a uniform square is uniform.
  have four := (unif X).abs_ex_le_const fun a => (unif X).abs_ex_le_const (square a)
  simp only [Law.ex_add, fun a => ex_unif_comp (law_add_right e') (sign a)] at four
  rw [ex_unif_comp (law_add_right e) fun a => (unif X).ex (sign a), abs_le] at four
  show |(unif X).ex fun a => (unif X).ex (sign a)| ≤ 1 / 2
  exact abs_le.2 ⟨by linarith [four.1], by linarith [four.2]⟩

/-! ## The generator -/

/-- A seed: two arrays of `n` blocks of `q` bits. -/
abbrev BilinearSeed (n q : ℕ) : Type := (Fin n → Word q) × (Fin n → Word q)

variable {Y : Type} [Strings Y] {n q x : ℕ} (V : Matrix (Fin x) (Fin n) F2) (name : Idx Y ↪ (Fin q × Fin q) × Fin x)

/-- The paper's map β. Its output may be any string `Y` of at most `q² x` bits, and `name` gives each of these bits its
indices `((p, p'), i)`. -/
def bilinear (a b : Fin n → Word q) : Y :=
  let table (p : Fin q × Fin q) := V.mulVec fun u => a u p.1 * b u p.2
  ofBits Y fun j => table (name j).1 (name j).2

/-- For each pair `(p, p')`, the circuit forms `n` products and multiplies them by `V`. -/
theorem hasCirc_bilinear (circuit : HasCirc (fun y => V.mulVec y) n) :
    HasCirc (fun s : BilinearSeed n q => bilinear V name s.1 s.2) (q * q * (n + n)) := by
  have table : HasCirc (fun (s : BilinearSeed n q) (p : Fin q × Fin q) =>
    V.mulVec fun u => s.1 u p.1 * s.2 u p.2) (q * q * (n + n)) := by gates
  exact Circ.rewire table fun j => ⟨⟨(name j).1, (name j).2, ()⟩, fun _ => bit_ofBits _ _⟩

/-- The rows of `V` that the parity `η` adds up for the pair `p`. -/
def rowsOf (η : Y) (p : Fin q × Fin q) (i : Fin x) : F2 := Function.extend name (bits η) 0 (p, i)

theorem rowsOf_name (η : Y) (j : Idx Y) : rowsOf name η (name j).1 (name j).2 = bit j η :=
  name.injective.extend_apply (bits η) 0 j

/-- The bilinear form that the parity `η` applies to the two blocks of the column `u`. For each `p`, its coefficients in
the various columns form a codeword. -/
def columnForm (η : Y) (u : Fin n) (a b : Word q) : F2 := ∑ p, Matrix.vecMul (rowsOf name η p) V u * (a p.1 * b p.2)

/-- A parity of the output is the sum of the forms of all columns. -/
theorem character_bilinear (η : Y) (a b : Fin n → Word q) :
    character η (bilinear V name a b) = ∏ u, bitSign (columnForm V name η u (a u) (b u)) := by
  rw [character, ← bitSign_sum]
  refine congrArg bitSign ?_
  calc bits η ⬝ᵥ bits (bilinear V name a b)
      = ∑ c : (Fin q × Fin q) × Fin x, rowsOf name η c.1 c.2 * V.mulVec (fun u => a u c.1.1 * b u c.1.2) c.2 := by
        refine Fintype.sum_of_injective name name.injective _ _ (fun c outside => ?_) fun j => ?_
        · exact mul_eq_zero_of_left (Function.extend_apply' _ _ c outside) _
        · exact congrArg₂ _ (rowsOf_name name η j).symm (bit_ofBits _ _)
    _ = ∑ p : Fin q × Fin q, ∑ u, Matrix.vecMul (rowsOf name η p) V u * (a u p.1 * b u p.2) := by
        rw [Fintype.sum_prod_type]
        exact sum_congr rfl fun p _ => Matrix.dotProduct_mulVec (rowsOf name η p) V fun u => a u p.1 * b u p.2
    _ = ∑ u, columnForm V name η u (a u) (b u) := by
        simp only [columnForm]
        exact sum_comm

/-- The blocks of different columns are independent, so their biases multiply. Here `ξ` is a parity of the seed. -/
theorem ex_character_bilinear (ξ : BilinearSeed n q) (η : Y) :
    (unif (BilinearSeed n q)).ex (fun s => character ξ s * character η (bilinear V name s.1 s.2)) =
      ∏ u, (unif (Word q)).ex fun a => (unif (Word q)).ex fun b =>
        character (ξ.1 u) a * character (ξ.2 u) b * bitSign (columnForm V name η u a b) := by
  rw [ex_unif_pair, ← ex_unif_prod (Ω := fun _ : Fin n => Word q)]
  refine Law.ex_congr _ fun a => ?_
  rw [← ex_unif_prod (Ω := fun _ : Fin n => Word q)]
  refine Law.ex_congr _ fun b => ?_
  rw [character_bilinear, character_pair, character_pi ξ.1, character_pi ξ.2, prod_mul_distrib, prod_mul_distrib]

/-- A column has bias at most one half if the codeword of some pair `p` is nonzero there. -/
theorem columnForm_bias (η : Y) (p : Fin q × Fin q) (u : Fin n) (ξ ζ : Word q) :
    |(unif (Word q)).ex fun a => (unif (Word q)).ex fun b =>
      character ξ a * character ζ b * bitSign (columnForm V name η u a b)| ≤
        if Matrix.vecMul (rowsOf name η p) V u ≠ 0 then 1 / 2 else 1 := by
  split_ifs with nonzero
  · refine bilinear_bias (e := Pi.single p.1 1) (e' := Pi.single p.2 1) (fun _ _ _ => ?_) (fun _ _ _ => ?_) ?_ ξ ζ
    · simp only [columnForm, Pi.add_apply, add_mul, mul_add, sum_add_distrib]
    · simp only [columnForm, Pi.add_apply, mul_add, sum_add_distrib]
    · simpa [columnForm, Pi.single_apply, Fintype.sum_prod_type] using F2.eq_one_of_ne_zero nonzero
  · exact Law.abs_ex_le_const _ fun a => Law.abs_ex_le_const _ fun b => by simp [abs_mul]

variable [AddCommGroup Y] [LinearBits Y]

theorem add_bilinear (a a' b : Fin n → Word q) :
    bilinear V name (a + a') b = bilinear V name a b + bilinear V name a' b := ext_bits fun j => by
  simp only [bilinear, LinearBits.bit_add, bit_ofBits, Matrix.mulVec, dotProduct, Pi.add_apply, add_mul, mul_add,
    sum_add_distrib]

theorem bilinear_add (a b b' : Fin n → Word q) :
    bilinear V name a (b + b') = bilinear V name a b + bilinear V name a b' := ext_bits fun j => by
  simp only [bilinear, LinearBits.bit_add, bit_ofBits, Matrix.mulVec, dotProduct, Pi.add_apply, mul_add,
    sum_add_distrib]

/-- **Lemma 18.2.** If the code has distance `x`, the seed together with its bilinear image has bias `1 / 2 ^ x`. -/
theorem smallBias_bilinear [Fintype Y] (distance : ∀ y, y ≠ 0 → x ≤ hammingNorm (Matrix.vecMul y V)) :
    SmallBias (fun s : BilinearSeed n q => (s, bilinear V name s.1 s.2)) (1 / 2 ^ x) := by
  rintro ⟨ξ, η⟩
  have uniform : (unif Y).ex (character η) = 𝟙[η = 0] := by simpa using ex_character_mul η 0
  rw [ex_character_pair, ex_law, uniform]
  simp only [character_pair (ξ, η)]
  -- A parity of the seed alone has no bias at all.
  by_cases zero : η = 0
  · simp [zero]
  -- Any other parity reads some output bit `j`. The pair to which that bit belongs has a nonzero codeword.
  obtain ⟨j, read⟩ : ∃ j, bit j η ≠ 0 := not_forall.1 fun h => zero (ext_bits fun j => (h j).trans (bit_zero j).symm)
  have heavy : x ≤ hammingNorm (Matrix.vecMul (rowsOf name η (name j).1) V) :=
    distance _ fun none => read ((rowsOf_name name η j).symm.trans (congrFun none (name j).2))
  -- Each nonzero entry of the codeword halves the bias.
  rw [ind_neg zero, mul_zero, zero_sub, abs_neg, ex_character_bilinear, abs_prod]
  refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun u _ => columnForm_bias V name η (name j).1 u _ _).trans ?_
  rw [← prod_filter, prod_const, ← one_div_pow]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) heavy

end Superlinear.Recursion
