import Superlinear.Levels.Layer

/-! # The butterfly (Lemma 18.8)

An address consists of several digits, and one layer corrects one digit. Its cells consist of the positions that differ
only in that digit. The items carry the later digits of their labels with them, as part of their words.

Nobody looks for a route without collisions. If two items collide, the labels of that layer are not valid and the weight
is 0. The weights of the layers multiply. So do their means, since uniform digits are still uniform when they have been
moved. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
variable {O : Oracle} {ι A A₁ A₂ ω ω' : Type} {c c' μ μ' : ℕ} {ε ε' : ℝ}

/-! ## Correcting an address in two parts -/

/-- Moving by `π` and then by `σ` is moving by their composition. -/
theorem moves_comp [Fintype ι] {β : Type} (π σ : ι → ι) (X Z : ι → β) :
    moves (fun i => σ (π i)) X Z = 𝟙[Function.Bijective π] * moves σ (fun p => X (origin π p)) Z := by
  by_cases valid : Function.Bijective π
  · rw [ind_pos valid, one_mul]
    refine ind_congr (and_congr (Function.Bijective.of_comp_iff σ valid) (valid.2.forall.trans ?_).symm)
    simp only [origin_apply valid]
  · rw [ind_neg valid, zero_mul]
    exact ind_neg fun both => valid (Function.Injective.of_comp (f := σ) both.1.1).bijective_of_finite

namespace Cells
variable (C : Cells ι A) (split : A ≃ A₁ × A₂)

/-- The cells in which only the second part of the index varies. For the first part, see `Cells.part`. -/
def rest : Cells ι A₂ := C.part (split.trans (Equiv.prodComm _ _))

/-- The first parts of the labels. -/
def partLabels (α : ι → A) (i : ι) : A₁ := (split (α i)).1

/-- The second parts of the labels, after the items have carried them to where the first parts lead. -/
def restLabels (α : ι → A) (p : ι) : A₂ := (split (α (origin ((C.part split).goal (partLabels split α)) p))).2

/-- If there is no collision in the first move, the two moves together take each item to its goal. -/
theorem goal_eq_comp {α : ι → A} (valid : Function.Bijective ((C.part split).goal (partLabels split α))) :
    C.goal α = fun i => (C.rest split).goal (C.restLabels split α) ((C.part split).goal (partLabels split α) i) := by
  funext i
  rw [goal.eq_1 (C.rest split), restLabels, origin_apply valid]
  simp [goal, rest, part, partLabels]

end Cells

open Cells
variable [Fintype ι] [DecidableEq ι] [Strings A] [Fintype A] [Strings A₁] [Fintype A₁] [Strings A₂] [Fintype A₂]
  [Strings ω] [Strings ω'] {C : Cells ι A}

/-- The product of the weights of the two moves is a weight, and its mean is the product of the means. -/
theorem IsWeight.comp {split : A ≃ A₁ × A₂} {η₁ : (ι → A₁) → ℝ} {η₂ : (ι → A₂) → ℝ}
    (first : IsWeight (C.part split) η₁ μ) (second : IsWeight (C.rest split) η₂ μ') :
    IsWeight C (fun α => η₁ (partLabels split α) * η₂ (C.restLabels split α)) (μ + μ') where
  bounded α := (abs_mul _ _).trans_le (mul_le_one₀ (first.bounded _) (abs_nonneg _) (second.bounded _))
  invalid α invalid := by
    by_cases valid : Function.Bijective ((C.part split).goal (partLabels split α))
    · rw [C.goal_eq_comp split valid] at invalid
      exact mul_eq_zero_of_right _ (second.invalid _ fun valid' => invalid (valid'.comp valid))
    · exact mul_eq_zero_of_left (first.invalid _ valid) _
  mean := by
    -- The two parts are independent, and the second is uniform however the first has moved it.
    let parts : (ι → A) ≃ (ι → A₁) × (ι → A₂) :=
      ((Equiv.refl ι).arrowCongr split).trans (Equiv.arrowProdEquivProdArrow ι (fun _ => A₁) fun _ => A₂)
    have stillUniform (σ : ι ≃ ι) := ex_unif_comp (law_bijective σ.bijective.comp_right) η₂
    calc (1 : ℝ) / 2 ^ (μ + μ') = 1 / 2 ^ μ * (1 / 2 ^ μ') := by rw [pow_add, one_div_mul_one_div]
      _ ≤ (unif _).ex η₁ * (unif _).ex η₂ :=
        mul_le_mul first.mean second.mean (by positivity) (le_trans (by positivity) first.mean)
      _ = (unif ((ι → A₁) × (ι → A₂))).ex fun β => η₁ β.1 * η₂ (β.2 ∘ origin ((C.part split).goal β.1)) := by
        simp only [ex_unif_pair, Law.ex_const_mul, stillUniform, Law.ex_mul_const]
      _ = _ := (ex_unif_equiv parts _).symm

/-! ## Composing weighted permutations -/

namespace Weighted

omit [DecidableEq ι] in
theorem mono (h : Weighted O C ω c μ ε) (cost : c ≤ c') (mean : μ ≤ μ') (error : ε ≤ ε') : Weighted O C ω c' μ' ε' := by
  obtain ⟨F, η, runs, weight, close⟩ := h
  exact ⟨F, η, runs.le cost, ⟨weight.bounded, weight.invalid, (half_pow_le mean).trans weight.mean⟩, close.mono error⟩

omit [DecidableEq ι] in
/-- Shorter words are padded. -/
theorem shorter (h : Weighted O C ω c μ ε) (fits : len ω' ≤ len ω) : Weighted O C ω' c μ ε := by
  obtain ⟨F, η, runs, weight, close⟩ := h
  have input : HasCirc (fun x : (ι → A) × (ι → ω') => (x.1, fun i => recode ω (x.2 i))) 0 := by gates
  have output : HasCirc (fun (Y : ι → ω') i => recode ω (Y i)) 0 := by gates
  have injective : Function.Injective fun (Y : ι → ω') i => recode ω (Y i) := (recode_injective fits).comp_left
  have padded := close.comp (fun x : (ι → A) × (ι → ω') => (x.1, fun i => recode ω (x.2 i))) injective
  refine ⟨_, η, runs.substitute input output injective, weight, padded.congr fun x Y => ?_⟩
  simp only [moves, (recode_injective fits).eq_iff]

/-- In cells of one position, nothing has to move. -/
theorem of_subsingleton [Subsingleton A] : Weighted O C ω (3 * (Fintype.card ι * len ω) + 2) 0 0 := by
  have stay (α : ι → A) : C.goal α = id :=
    funext fun i => (congrArg (C.move i) (Subsingleton.elim _ _)).trans (C.move_index i)
  have weight : IsWeight C (fun _ => 1) 0 := ⟨by simp, fun α h => absurd (stay α ▸ Function.bijective_id) h, by simp⟩
  refine ⟨_, _, (Runs.of_gates (Circ.snd Circ.id)).le (by lengths; omega), weight, fun x S => ?_⟩
  simp [stay, moves, Function.bijective_id, funext_iff]

/-- **Step 1 of Lemma 18.8.** Correct one part of the address and then the other. The first move carries the second part
of each label along with its word. Splitting an address must cost no gates. -/
theorem comp (split : A ≃ A₁ × A₂) (wiring : HasCirc (fun a => split a) 0)
    (first : Weighted O (C.part split) (A₂ × ω) c μ ε) (second : Weighted O (C.rest split) ω c' μ' ε') (ε0 : 0 ≤ ε)
    (ε'0 : 0 ≤ ε') (ε'1 : ε' ≤ 1) : Weighted O C ω (c + c') (μ + μ') (2 * ε + ε') := by
  have := @Fintype.ofFinite ω (finite_strings ω)
  obtain ⟨F₁, η₁, runs₁, weight₁, close₁⟩ := first
  obtain ⟨F₂, η₂, runs₂, weight₂, close₂⟩ := second
  let pack (x : (ι → A) × (ι → ω)) := (partLabels split x.1, fun i => ((split (x.1 i)).2, x.2 i))
  let unpack (Y : ι → A₂ × ω) := (fun i => (Y i).1, fun i => (Y i).2)
  have program : Runs O 1 (fun x Z => ∑ Y, F₁ (pack x) Y * F₂ (unpack Y) Z) (c + c') :=
    (runs₁.pre (s := 0) pack (by unfold pack partLabels; gates)).bind
      (runs₂.pre (s := 0) (fun z => unpack z.2) (by unfold unpack; gates))
  -- The program is close to the composition of the two ideal moves, whose norms are at most 1.
  have close := NormLE.bind_sub (close₁.pre pack) (fun _ => close₂.pre unpack)
    ((normLE_moves _ _).smul (fun _ _ => weight₁.bounded _) zero_le_one)
    (fun _ => (normLE_moves _ _).smul (fun _ _ => weight₂.bounded _) zero_le_one) ε'0 (by norm_num)
  refine ⟨_, _, program, weight₁.comp weight₂, (close.mono ?error).congr fun x Z => congrArg (_ - ·) ?ideal⟩
  case error => linarith [mul_le_mul_of_nonneg_left ε'1 ε0]
  -- That composition is the ideal move for the whole labels.
  simp only [pack, unpack, mul_assoc, ← mul_sum, sum_moves_mul]
  by_cases valid : Function.Bijective ((C.part split).goal (partLabels split x.1))
  · rw [C.goal_eq_comp split valid, moves_comp, mul_left_comm (η₂ _)]
    rfl
  · simp only [weight₁.invalid _ valid, zero_mul]

/-- **Lemma 18.8.** Suppose that there is a layer for every division into cells of the size of `A₁`. Then `k` layers
give a weighted permutation for addresses `A` that are `k` times as long. The layers need words `ω'` with room for an
address beside the word `ω`. Costs, exponents of the mean weight and errors all grow in proportion to `k`. -/
theorem butterfly (layer : ∀ C : Cells ι A₁, Weighted O C ω' c μ ε) (ε0 : 0 ≤ ε) (k : ℕ) :
    ∀ (A : Type) [Strings A] [Fintype A] (C : Cells ι A), len A = k * len A₁ → len A + len ω ≤ len ω' → 2 * k * ε ≤ 1 →
      Weighted O C ω (k * c + 3 * (Fintype.card ι * len ω) + 2) (k * μ) (2 * k * ε) := by
  induction k with intro A _ _ C length fits small
  | zero =>
    have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.1 (by simp [card_strings, length])
    exact of_subsingleton.mono (by omega) (by omega) (by simp)
  | succ k ih =>
    rw [Nat.succ_mul] at length
    push_cast at small ⊢
    -- Split off one digit. A layer corrects it, and a butterfly with `k` layers corrects the others.
    let split : A ≃ A₁ × Word (k * len A₁) := recodeEquiv (by lengths; omega)
    have smaller : 2 * k * ε ≤ 1 := by linarith
    have digit : Weighted O (C.part split) (Word (k * len A₁) × ω) c μ ε := (layer _).shorter (by lengths; omega)
    have others := ih _ (C.rest split) (len_word _) (by lengths; omega) smaller
    have all := digit.comp split isProj_recode.hasCirc others ε0 (by positivity) smaller
    apply all.mono <;> linarith

end Weighted

end Superlinear.Recursion
