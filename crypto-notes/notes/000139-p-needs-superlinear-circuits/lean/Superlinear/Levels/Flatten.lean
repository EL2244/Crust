import Superlinear.Levels.Layers

/-! # Making the weight constant (Lemma 18.9)

A weighted permutation may give almost all permutations the weight 0. So we route in two phases: the items go to random
positions, each is shifted by a pseudorandom amount, and then they go on to their goals. If the shift were uniform, the
labels of the two phases would be independent, and every permutation would get the same weight, the product of the two
mean weights. The signed measure of Lemma 18.1 is close enough to uniform, and we divide by that product.

The positions are `U × A`, where `U` names the arrays of a batch and `A` is the type of addresses. A label is the
address to which an item should go within its array, and `ω` is the type of words. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset Cells
set_option synthInstance.maxSize 4096

/-- A kernel that takes a label and a word at each position of a batch, and leaves a word at each position. -/
abbrev BatchKernel (U A ω : Type) : Type := (U × A → A) × (U × A → ω) → (U × A → ω) → ℝ

/-- The kernel that we are after. It moves every word to its label, and rejects unless each array is permuted. -/
def permuteBatch (U A ω : Type) : BatchKernel U A ω := fun z => moves ((arrays U A).goal z.1) z.2

variable {O : Oracle} {U A ω Seed : Type} {η η' : (U × A → A) → ℝ} {c c' μ t : ℕ}

/-- What a weighted permutation with the weight `η` would be without its error. -/
def withWeight (ω : Type) (η : (U × A → A) → ℝ) : BatchKernel U A ω := fun z Y => η z.1 * permuteBatch U A ω z Y

theorem normLE_permuteBatch : NormLE (permuteBatch U A ω) 1 := normLE_moves _ _

theorem normLE_withWeight (bounded : ∀ α, |η α| ≤ 1) : NormLE (withWeight ω η) 1 :=
  (normLE_permuteBatch.smul (fun _ _ => bounded _) zero_le_one).mono (one_mul 1).le

variable [Fintype U] [DecidableEq U] [Strings A] [Fintype A] [DecidableEq A] [Strings ω] [Fintype ω] [Strings Seed]
  [Fintype Seed]

/-! ## Routing in two phases -/

section
variable {F₁ G₁ : BatchKernel U A (A × ω)} {D : (U × A → A × ω) → (U × A → A × ω) → ℝ} {F₂ G₂ : BatchKernel U A ω}

/-- `F₁` takes each word and its label to a random position, `D` moves them on, and `F₂` takes the word to its label. -/
def twoPhase (F₁ : BatchKernel U A (A × ω)) (D : (U × A → A × ω) → (U × A → A × ω) → ℝ) (F₂ : BatchKernel U A ω) :
    BatchKernel U A ω := fun z Y =>
  (unif (U × A → A)).ex fun α =>
    ∑ X, F₁ (α, fun i => (z.1 i, z.2 i)) X * ∑ Z, D X Z * F₂ (fun i => (Z i).1, fun i => (Z i).2) Y

/-- Beyond its three parts, it costs only the coins for the random positions. -/
theorem runs_twoPhase (first : Runs O 1 F₁ c) (middle : Runs O 1 D c') (second : Runs O 1 F₂ c) :
    Runs O 1 (twoPhase F₁ D F₂) (2 * c + c' + 8 * (Fintype.card (U × A) * len A) + 2) := by
  have outward :=
    first.pre (s := 0) fun z : ((U × A → A) × (U × A → ω)) × (U × A → A) => (z.2, fun i => (z.1.1 i, z.1.2 i))
  have rest := middle.bind (second.pre (s := 0) fun z => (fun i => (z.2 i).1, fun i => (z.2 i).2))
  have program := (outward.bind (rest.pre (s := 0) fun z => z.2)).average
  refine program.finish (fun z Y => by simp only [twoPhase]) ?_
  rw [len_fun]
  linarith

/-- An error `ε` in each phase is magnified only by the norm `d` of the step between them. -/
theorem twoPhase_close {d ε : ℝ} (close₁ : NormLE (fun z Y => F₁ z Y - G₁ z Y) ε)
    (close₂ : NormLE (fun z Y => F₂ z Y - G₂ z Y) ε) (norm₁ : NormLE G₁ 1) (norm : NormLE D d) (norm₂ : NormLE G₂ 1)
    (d0 : 0 ≤ d) (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1) :
    NormLE (fun z Y => twoPhase F₁ D F₂ z Y - twoPhase G₁ D G₂ z Y) (3 * d * ε) := by
  let unpack (Z : U × A → A × ω) : (U × A → A) × (U × A → ω) := (fun i => (Z i).1, fun i => (Z i).2)
  have rest : NormLE (fun X Y => ∑ Z, D X Z * F₂ (unpack Z) Y - ∑ Z, D X Z * G₂ (unpack Z) Y) (d * ε) :=
    (norm.bind (fun _ => close₂.pre unpack) ε0).congr fun X Y => by simp only [mul_sub, sum_sub_distrib]
  have whole := NormLE.average (unif (U × A → A)) fun z : (U × A → A) × (U × A → ω) =>
    NormLE.bind_sub (close₁.pre fun α => (α, fun i => (z.1 i, z.2 i))) (fun _ => rest) (norm₁.pre _)
      (fun _ => norm.bind (fun _ => norm₂.pre unpack) zero_le_one) (by positivity) (by positivity)
  refine (whole.mono ?_).congr fun z Y => by simp only [twoPhase, Law.ex_sub, unpack]
  linarith [mul_le_mul_of_nonneg_right ε1 (mul_nonneg d0 ε0)]

end

/-! ## The weight of the second phase -/

/-- The weight of the second phase, if it finds the item with the label `π i` at the address `v i`. -/
def onward (η : (U × A → A) → ℝ) (π v : U × A → A) : ℝ := ∑ β, moves ((arrays U A).goal v) π β * η β

/-- Items that carry their labels reach them from wherever they are. -/
theorem sum_onward (π v : U × A → A) (X Y : U × A → ω) :
    ∑ Z : U × A → A × ω,
      moves ((arrays U A).goal v) (fun i => (π i, X i)) Z * withWeight ω η (fun i => (Z i).1, fun i => (Z i).2) Y =
    onward η π v * permuteBatch U A ω (π, X) Y := by
  simp only [withWeight, permuteBatch]
  rw [onward, sum_moves_mul, sum_moves_mul, mul_assoc]
  refine ind_mul_congr fun valid => congrArg _ ?_
  rw [← one_mul (moves _ _ _), ← ind_pos valid, ← moves_comp]
  exact congrArg (moves · X Y) (funext fun i => Prod.ext rfl (congrArg π (origin_apply valid i)))

/-- For uniform addresses `v` the mean of this weight does not depend on `π`, because each permutation `β` is the way
onward from exactly one `v`. -/
theorem ex_onward (weight : IsWeight (arrays U A) η μ) {π : U × A → A}
    (valid : Function.Bijective ((arrays U A).goal π)) : (unif _).ex (onward η π) = (unif _).ex η := by
  rw [ex_unif, ex_unif]
  refine congrArg (· / _) (sum_comm.trans (sum_congr rfl fun β _ => ?_))
  by_cases permutation : Function.Bijective ((arrays U A).goal β)
  swap
  · simp [weight.invalid β permutation]
  -- The item `i` has to start from `β⁻¹ (π i)`.
  let start (i : U × A) := origin ((arrays U A).goal β) ((arrays U A).goal π i)
  have reaches (i : U × A) : (start i).1 = i.1 ∧ β (start i) = π i :=
    Prod.mk.inj (apply_origin permutation ((arrays U A).goal π i))
  have placed : (arrays U A).goal (fun i => (start i).2) = start := funext fun i => Prod.ext (reaches i).1.symm rfl
  have unique (v : U × A → A) : moves ((arrays U A).goal v) π β = 𝟙[v = fun i => (start i).2] := by
    refine ind_congr ⟨fun moved => funext fun i => ?_, ?_⟩
    · have same : (i.1, v i) = start i :=
        permutation.1 (Prod.ext (reaches i).1.symm ((moved.2 i).trans (reaches i).2.symm))
      exact congrArg Prod.snd same
    · rintro rfl
      rw [placed]
      exact ⟨(origin _).bijective.comp valid, fun i => (reaches i).2⟩
  simp only [unique, sum_ind_eq]

/-! ## The shift, and the total weight -/

variable [AddCommGroup A] [LinearBits A] {G : Seed → A}

/-- The paper's kernel `D`. It adds an offset `Δ i` to each address, and rejects if two items collide. The offsets have
the signed measure in which all but `t` of them come from the generator `G`. -/
def shift (t : ℕ) (G : Seed → A) {β : Type} (X Y : U × A → β) : ℝ :=
  ∑ Δ : U × A → A, nearlyUniform t G Δ * moves ((arrays U A).goal fun i => i.2 + Δ i) X Y

theorem normLE_shift : NormLE (shift t G : (U × A → ω) → _) (2 ^ (2 * Fintype.card (U × A))) :=
  (NormLE.bind (fun _ => sum_abs_nearlyUniform) (fun _ => normLE_moves _ _) zero_le_one).mono (mul_one _).le

/-- The measure treats all items alike, so a move to `α` and then a shift is a move to `α + Δ`. -/
theorem sum_moves_shift {α : U × A → A} (valid : Function.Bijective ((arrays U A).goal α)) (X : U × A → ω)
    (f : (U × A → ω) → ℝ) :
    ∑ Y, moves ((arrays U A).goal α) X Y * ∑ Z, shift t G Y Z * f Z =
      ∑ Δ, nearlyUniform t G Δ * ∑ Z, moves ((arrays U A).goal (α + Δ)) X Z * f Z := by
  rw [sum_moves_mul, ← sum_nearlyUniform_comp valid]
  simp only [shift, sum_mul, mul_sum]
  refine sum_comm.trans (sum_congr rfl fun Δ _ => sum_congr rfl fun Z _ => ?_)
  have twice : moves ((arrays U A).goal (α + fun i => Δ ((arrays U A).goal α i))) X Z = _ :=
    moves_comp ((arrays U A).goal α) ((arrays U A).goal fun i => i.2 + Δ i) X Z
  rw [twice]
  ring

/-- The weight with which two phases, of weights `η` and `η'`, and the shift between them carry out `π`. -/
def totalWeight (t : ℕ) (G : Seed → A) (η η' : (U × A → A) → ℝ) (π : U × A → A) : ℝ :=
  (unif (U × A → A)).ex fun α => η α * ∑ Δ, nearlyUniform t G Δ * onward η' π (α + Δ)

/-- Without their errors, the two phases are the right permutation times the total weight. -/
theorem twoPhase_withWeight (weight : IsWeight (arrays U A) η μ) (z : (U × A → A) × (U × A → ω)) (Y : U × A → ω) :
    twoPhase (withWeight (A × ω) η) (shift t G) (withWeight ω η') z Y =
      totalWeight t G η η' z.1 * permuteBatch U A ω z Y := by
  rw [totalWeight, ← Law.ex_mul_const]
  refine Law.ex_congr _ fun α => ?_
  have first (X X' : U × A → A × ω) : withWeight (A × ω) η (α, X) X' = η α * moves ((arrays U A).goal α) X X' := rfl
  by_cases valid : Function.Bijective ((arrays U A).goal α)
  · simp only [first, mul_assoc, ← mul_sum, sum_moves_shift valid, sum_onward, sum_mul]
  · simp only [first, weight.invalid α valid, zero_mul, sum_const_zero]

/-- **Step 1.** If the generator has a small bias `δ`, every permutation has nearly the same total weight. -/
theorem totalWeight_flat {δ : ℝ} (first : IsWeight (arrays U A) η μ) (second : IsWeight (arrays U A) η' μ)
    (bias : SmallBias G δ) (δ1 : δ ≤ 1) {π : U × A → A} (valid : Function.Bijective ((arrays U A).goal π)) :
    |totalWeight t G η η' π - (unif _).ex η * (unif _).ex η'| ≤ 2 ^ Fintype.card (U × A) * δ ^ t := by
  have δ0 := bias.nonneg
  have bounded (v : U × A → A) : |onward η' π v| ≤ 1 := by
    rw [onward, sum_moves_mul, abs_mul, abs_ind]
    exact mul_le_one₀ (ind_le_one _) (abs_nonneg _) (second.bounded _)
  -- For most `α`, the shift smooths the weight of the second phase to its mean.
  have smooth := ex_abs_le_of_sq (nearlyUniform_smooths (t := t) bias δ1 bounded) (by positivity)
  rw [totalWeight, ← ex_onward second valid, ← Law.ex_mul_const, ← Law.ex_sub]
  refine (Law.abs_ex_le _ _).trans (le_trans (Law.ex_mono _ fun α => ?_) smooth)
  rw [← mul_sub, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (first.bounded α)

/-- **Step 2.** So one constant `a` cancels the total weight of every permutation, to `E` bits of accuracy. -/
theorem exists_inverse_totalWeight {x : ℕ} (first : IsWeight (arrays U A) η μ) (second : IsWeight (arrays U A) η' μ)
    (bias : SmallBias G (1 / 2 ^ x)) (E : ℕ) (accurate : E + 2 * μ + Fintype.card (U × A) + 1 ≤ x * t) :
    ∃ a : ℝ, |a| ≤ 2 ^ (2 * μ) ∧ (∀ (α : Type) [Bits α], IsSignedSum (fun _ : α => a) (28 * μ + 7 * E + 7)) ∧
      ∀ π, Function.Bijective ((arrays U A).goal π) → |a * totalWeight t G η η' π - 1| ≤ 1 / 2 ^ E := by
  have low : 1 / 2 ^ (2 * μ) ≤ (unif _).ex η * (unif _).ex η' := by
    rw [two_mul, pow_add, ← one_div_mul_one_div]
    exact mul_le_mul first.mean second.mean (by positivity) (le_trans (by positivity) first.mean)
  have high : (unif _).ex η * (unif _).ex η' ≤ 1 := (le_abs_self _).trans <| (abs_mul _ _).trans_le <|
    mul_le_one₀ (Law.abs_ex_le_const _ first.bounded) (abs_nonneg _) (Law.abs_ex_le_const _ second.bounded)
  obtain ⟨a, size, inverse, constant⟩ := exists_reciprocal (2 * μ) (E + 1) low (high.trans (one_le_pow₀ (by norm_num)))
  refine ⟨a, size, fun α _ => (constant α).mono (by omega), fun π valid => ?_⟩
  have flat := totalWeight_flat (t := t) first second bias (half_pow_le_one x) valid
  rw [one_div_pow, ← pow_mul] at flat
  replace flat := flat.trans (mul_le_mul_of_nonneg_left (half_pow_le accurate) (by positivity))
  generalize (unif _).ex η * (unif _).ex η' = mean, Fintype.card (U × A) = m at flat inverse
  calc |a * totalWeight t G η η' π - 1| = |a * (totalWeight t G η η' π - mean) + (a * mean - 1)| :=
        congrArg _ (by ring)
    _ ≤ |a| * |totalWeight t G η η' π - mean| + |a * mean - 1| := by rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ 2 ^ (2 * μ) * (2 ^ m * (1 / 2 ^ (E + 2 * μ + m + 1))) + 1 / 2 ^ (E + 1) := by gcongr
    _ = 1 / 2 ^ E := by field_simp; ring

/-- **Lemma 18.9.** Two weighted permutations, of cost `c` and mean weight `1 / 2 ^ μ`, and one shift of cost `c'`
permute a batch of `m` items to `E` bits of accuracy. -/
theorem flatten {E m x : ℕ} (items : Fintype.card (U × A) = m)
    (weighted : Weighted O (arrays U A) (A × ω) c μ (1 / 2 ^ (E + 2 * μ + 2 * m + 3)))
    (shifts : Runs O 1 (shift t G : (U × A → A × ω) → _) c') (bias : SmallBias G (1 / 2 ^ x))
    (accurate : E + 2 * μ + m + 2 ≤ x * t) :
    ∃ R : BatchKernel U A ω, Runs O 1 R (2 * c + c' + 8 * (m * len A) + (2 * O.guessPrice + 28) * μ + 7 * E + 18) ∧
      NormLE (fun z Y => R z Y - permuteBatch U A ω z Y) (1 / 2 ^ E) := by
  obtain ⟨F₂, η', runs₂, weight₂, close₂⟩ := weighted.shorter (ω' := ω) (by simp)
  obtain ⟨F₁, η, runs₁, weight₁, close₁⟩ := weighted
  obtain ⟨a, size, constant, inverse⟩ := exists_inverse_totalWeight (t := t) weight₁ weight₂ bias (E + 1) (by omega)
  have program := (Runs.of_bounded (constant _) fun _ => size).mul (runs_twoPhase runs₁ shifts runs₂)
  refine ⟨fun z Y => a * twoPhase F₁ (shift t G) F₂ z Y, program.le (by rw [items]; linarith), ?_⟩
  -- One part of the error comes from the two phases.
  have phases := (twoPhase_close close₁ close₂ (normLE_withWeight weight₁.bounded) (normLE_shift (t := t) (G := G))
    (normLE_withWeight weight₂.bounded) (by positivity) (by positivity) (half_pow_le_one _)
    (G₁ := withWeight (A × ω) η) (G₂ := withWeight ω η')).smul (fun _ _ => size) (by positivity)
  -- The other comes from the total weight, which is not quite constant.
  have weights : NormLE (fun z Y => (a * totalWeight t G η η' z.1 - 1) * permuteBatch U A ω z Y)
      (1 / 2 ^ (E + 1) * 1) := fun z outputs => by
    by_cases valid : Function.Bijective ((arrays U A).goal z.1)
    · exact normLE_permuteBatch.smul (fun _ _ => inverse z.1 valid) (by positivity) z outputs
    · simp only [permuteBatch, moves_eq, ind_neg valid, zero_mul, mul_zero, abs_zero, sum_const_zero]
      positivity
  refine ((phases.add weights).mono ?_).congr fun z Y => by rw [twoPhase_withWeight weight₁]; ring
  calc _ = 7 / 8 * (1 / 2 ^ E : ℝ) := by rw [items]; field_simp; ring
    _ ≤ 1 / 2 ^ E := mul_le_of_le_one_left (by positivity) (by norm_num)

end Superlinear.Recursion
