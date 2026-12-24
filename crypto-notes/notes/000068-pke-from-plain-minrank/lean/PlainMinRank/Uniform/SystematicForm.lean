import PlainMinRank.Uniform.Absorb

/-!
# Noise in systematic form (Lemma 18.2)

The passage to support learning needs a left factor whose top square block is invertible. A uniform factor fails this with
constant probability, because of its last few columns. So the reduction starts with fewer columns and adds the others itself, one
at a time. A column that fails has the same effect as one that is zero on top, and that effect is subtracted, with a negative
weight.
-/

noncomputable section
namespace PlainMinRank.Uniform
open Complexity Matrix Noise Tests

section Weights
variable {V : Type} [AddCommGroup V] {C : ℝ} {φ φ₁ φ₂ : V → ℝ}

/-- The test `φ`, run after further noise from `ν` is added. -/
def afterNoise (ν : Law V) (φ : V → ℝ) (E : V) : ℝ := ν.ex fun E' => φ (E + E')

/-- Whatever noise fools all translates of `φ` also fools those of `φ'`, up to a factor `C`. -/
def Dominated (C : ℝ) (φ φ' : V → ℝ) : Prop :=
  ∀ (μ : Law V) (e : ℝ), (∀ x, |μ.ex fun E => φ (E + x)| ≤ e) → ∀ x, |μ.ex fun E => φ' (E + x)| ≤ C * e

theorem Dominated.afterNoise (h : Dominated C φ φ₁) (ν : Law V) : Dominated C φ (afterNoise ν φ₁) := fun μ e he x => by
  simp only [Uniform.afterNoise, μ.ex_comm ν, add_assoc]
  exact ν.abs_ex_le_const fun _ => h μ e he _

/-- The rule (Linearity). -/
theorem Dominated.sub (h₁ : Dominated C φ φ₁) (h₂ : Dominated C φ φ₂) {a b C' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (le : (a + b) * C ≤ C') : Dominated C' φ fun E => a * φ₁ E - b * φ₂ E := fun μ e he x => by
  rw [Law.ex_sub, Law.ex_const_mul, Law.ex_const_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  linarith [mul_le_mul_of_nonneg_left (h₁ μ e he x) ha, mul_le_mul_of_nonneg_left (h₂ μ e he x) hb,
    mul_le_mul_of_nonneg_right le ((abs_nonneg _).trans (he x))]

end Weights

variable {J top bot m κ : Type} [Finite J] [Fintype top] [Fintype bot] [Finite m] [Fintype κ]

/-- Noise of rank one, whose column is `x` on top and uniform below. -/
def column (x : top → F2) : Law (J → Matrix (top ⊕ bot) m F2) :=
  (unif (Matrix bot Unit F2)).bind fun y => withLeft ((replicateCol Unit x).fromRows y)

omit [Fintype top] in
/-- A new column whose top depends on the old ones could as well be zero on top. -/
theorem plus_column_of_dependent (T : Matrix top κ F2) (F : Matrix bot κ F2) (u : κ → F2) :
    plus (withLeft (T.fromRows F)) (column (T *ᵥ u)) = plus (withLeft (T.fromRows F)) (column (J := J) (m := m) 0) := by
  let U := replicateCol Unit u
  have split (y) : (replicateCol Unit (T *ᵥ u)).fromRows (F * U + y) = T.fromRows F * U + (replicateCol Unit 0).fromRows y := by
    ext (i | i) _
    exacts [(add_zero _).symm, rfl]
  rw [plus_comm, plus_comm (withLeft _), column, column, plus, plus]
  conv_lhs => rw [← law_add_left (F * U)]
  simp only [Law.bind_bind, law_bind, withLeft, law_map, split]
  refine Law.bind_congr _ fun y => Law.bind_congr _ fun R' =>
    Eq.trans (law_congr fun R => funext fun j => ?_) (law_comp (law_add_right fun j => U * R' j) _)
  simp only [Pi.add_apply, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

/-- The test `φ` has the mean `β` for every left factor with `n` columns whose tops are independent. -/
def HasMean (n : ℕ) (β : ℝ) (φ : (J → Matrix (top ⊕ bot) m F2) → ℝ) : Prop :=
  ∀ (κ : Type) [Fintype κ] (T : Matrix top κ F2) (F : Matrix bot κ F2), Fintype.card κ = n → T.rank = Fintype.card κ →
    (withLeft (T.fromRows F)).ex φ = β

variable {n : ℕ} {β θ : ℝ} {φ : (J → Matrix (top ⊕ bot) m F2) → ℝ}

/-- A uniform new column fails with probability `θ`, whatever the old columns are. -/
theorem HasMean.step (h : HasMean (n + 1) β φ) (hθ : θ = 2 ^ n / 2 ^ Fintype.card top) (lt : θ < 1) :
    HasMean n β fun E => 1 / (1 - θ) * afterNoise ((unif _).bind column) φ E - θ / (1 - θ) * afterNoise (column 0) φ E := by
  classical
  intro κ _ T F card independent
  have value (x : top → F2) : (withLeft (T.fromRows F)).ex (afterNoise (column x) φ) =
      if x ∈ Finset.univ.image T.mulVec then (withLeft (T.fromRows F)).ex (afterNoise (column 0) φ) else β := by
    split_ifs with hx
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hx
      exact congrArg (·.ex φ) (plus_column_of_dependent T F u)
    refine ((withLeft (T.fromRows F)).ex_comm (unif (Matrix bot Unit F2)) _).trans
      ((Law.ex_congr _ fun y => ?_).trans (Law.ex_const _ β))
    refine Eq.trans ?_ (h _ (T.fromCols (replicateCol Unit x)) (F.fromCols y) (by simp [card])
      (rank_eq_card_width_iff.2 fun u hu => ?_))
    · rw [fromRows_fromCols_eq_fromBlocks, ← fromCols_fromRows_eq_fromBlocks, withLeft_fromCols]
      rfl
    have eq : T *ᵥ (fun c => u (.inl c)) = u (.inr ()) • x := eq_of_sum_eq_zero <| funext fun i => by
      simpa [mulVec, dotProduct, Fintype.sum_sum_type, mul_comm] using congrFun hu i
    rcases F2.eq_zero_or_one (u (.inr ())) with last | last <;> rw [last] at eq
    · exact funext fun
        | .inl c => congrFun (rank_eq_card_width_iff.1 independent _ (eq.trans (zero_smul _ _))) c
        | .inr () => last
    · exact (hx (Finset.mem_image.2 ⟨_, Finset.mem_univ _, eq.trans (one_smul _ _)⟩)).elim
  have mixed : (withLeft (T.fromRows F)).ex (afterNoise ((unif _).bind column) φ) =
      (unif _).ex fun x => (withLeft (T.fromRows F)).ex (afterNoise (column x) φ) :=
    (withLeft (T.fromRows F)).ex_comm (unif (top → F2)) _
  have fails : (unif (top → F2)).pr (· ∈ Finset.univ.image T.mulVec) = θ := by
    rw [pr_unif_mem, Finset.card_image_of_injective _ (rank_eq_card_width_iff_injective.1 independent), hθ]
    simp [card]
  have : 1 - θ ≠ 0 := by linarith
  rw [Law.ex_sub, Law.ex_const_mul, Law.ex_const_mul, mixed, funext value, Law.ex_ite, fails]
  field_simp
  ring

/-- With `i` columns fewer, the weights add up to at most `2 i + 1`. -/
theorem HasMean.fewer_columns (h : HasMean (Fintype.card top) β φ) (i : ℕ) (hn : n + i = Fintype.card top) :
    ∃ φ', Dominated (2 * i + 1) φ φ' ∧ HasMean n β φ' := by
  induction i generalizing n with
  | zero => exact ⟨φ, fun _ _ he => by simpa using he, by rwa [← hn] at h⟩
  | succ i ih =>
    obtain ⟨φ', dominated, mean⟩ := ih (n := n + 1) (by omega)
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 2 ^ n / 2 ^ Fintype.card top := ⟨_, rfl⟩
    have pos : 0 < θ := by rw [hθ]; positivity
    have small : θ * (2 * i + 2) ≤ 1 := by
      have : θ * 2 ^ (i + 1) = 1 := by rw [hθ, ← hn, pow_add _ n]; field_simp
      have : (i + 1 : ℝ) ≤ 2 ^ i := by exact_mod_cast Nat.lt_two_pow_self (n := i)
      nlinarith [pow_succ (2 : ℝ) i]
    have lt : 0 < 1 - θ := by nlinarith [Nat.cast_nonneg (α := ℝ) i]
    refine ⟨_, (dominated.afterNoise _).sub (dominated.afterNoise _) (by positivity) (by positivity) ?_,
      mean.step hθ (by linarith)⟩
    rw [← add_div, div_mul_eq_mul_div, div_le_iff₀ lt]
    push_cast
    linarith

/-- So the mean of a test over noise in systematic form is bounded by its means over translates of uniform noise. -/
theorem HasMean.small {a : ℕ} {ε : ℝ} (h : HasMean (Fintype.card top) β φ) (bounded : ∀ E, |φ E| ≤ 1) (hβ : |β| ≤ 1)
    (fooled : ∀ x, |(left a).ex fun E => φ (E + x)| ≤ ε) (le : a ≤ Fintype.card top) (rare : 2 ^ a / 2 ^ Fintype.card top ≤ ε) :
    |β| ≤ (2 * Fintype.card top + 1) * (3 * ε) := by
  classical
  have hε := (abs_nonneg _).trans (fooled 0)
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨φ', dominated, mean⟩ := h.fewer_columns i hi.symm
  have small := dominated (left a) ε fooled 0
  -- The tops of `a` uniform columns are almost always independent.
  have bad : ((unif (Matrix (top ⊕ bot) (Fin a) F2)).pr fun L => (L.submatrix .inl id).rank ≠ Fintype.card (Fin a)) ≤ ε :=
    (pr_unif_comp (law_of_onto (fun L : Matrix (top ⊕ bot) (Fin a) F2 => L.submatrix .inl id) fun T => ⟨T.fromRows 0, rfl⟩)
      _).trans_le (pr_rank_ne_card_width_le.trans (by simpa using rare))
  have hi0 := Nat.cast_nonneg (α := ℝ) i
  have close := (unif (Matrix (top ⊕ bot) (Fin a) F2)).abs_ex_sub_le (φ := fun _ => β) (ψ := fun L => (withLeft L).ex φ')
    (e := fun L => if (L.submatrix .inl id).rank ≠ Fintype.card (Fin a) then 2 * (2 * i + 1) else 0) fun L => by
      split_ifs with good
      · have := dominated (withLeft L) 1 (fun x => Law.abs_ex_le_const _ fun _ => bounded _) 0
        simp only [add_zero] at this
        exact (abs_sub _ _).trans (by linarith)
      · rw [← mean _ _ (L.submatrix .inr id) (Fintype.card_fin a) (not_not.1 good), fromRows_submatrix_self, sub_self, abs_zero]
  simp only [add_zero, left, Law.ex_bind] at small
  rw [Law.ex_const, Law.ex_ite] at close
  have fewer := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega : i ≤ Fintype.card top)) hε
  have weighted := mul_le_mul_of_nonneg_right bad (by positivity : (0 : ℝ) ≤ 2 * i + 1)
  rw [abs_le] at small close ⊢
  constructor <;> linarith only [small.1, small.2, close.1, close.2, fewer, weighted]

/-- **Lemma 18.2.** Let the reduction `Ψ` produce the law `target` from every noise in systematic form. If its output is
indistinguishable from `ρ` whenever the noise includes a uniform part of inner dimension `a`, then so is `target`. -/
theorem near_of_systematic [DecidableEq top] {W : Type} [AddCommGroup W] {𝒟 : Tests} {ε : ℝ} {a : ℕ} {target ρ : Law W}
    (Ψ : (J → Matrix (top ⊕ bot) m F2) → Law W) (hidden : ∀ x, 𝒟.Near ε ((left a).bind fun E => Ψ (E + x)) ρ)
    (systematic : ∀ F : Matrix bot top F2, (withLeft (fromRows 1 F)).bind Ψ = target) (le : a ≤ Fintype.card top)
    (rare : 2 ^ a / 2 ^ Fintype.card top ≤ ε) : 𝒟.Near ((2 * Fintype.card top + 1) * (3 * ε)) target ρ := by
  classical
  intro D hD f hf
  let bias (μ : Law W) : ℝ := (μ.ex fun x => D (f x)) - ρ.ex fun x => D (f x)
  have average (μ : Law (J → Matrix (top ⊕ bot) m F2)) (Ψ : _ → Law W) : (μ.ex fun E => bias (Ψ E)) = bias (μ.bind Ψ) := by
    simp only [bias, Law.ex_sub, Law.ex_const, Law.ex_bind]
  have range (μ : Law W) : 0 ≤ (μ.ex fun x => D (f x)) ∧ (μ.ex fun x => D (f x)) ≤ 1 :=
    ⟨μ.const_le_ex fun _ => (𝒟.bounded D hD _).1, μ.ex_le_const fun _ => (𝒟.bounded D hD _).2⟩
  have bounded (μ) : |bias μ| ≤ 1 := abs_sub_le_of_nonneg_of_le (range μ).1 (range μ).2 (range ρ).1 (range ρ).2
  -- A factor with an invertible top block has the column space of one in systematic form.
  have square : HasMean (Fintype.card top) (bias target) fun E => bias (Ψ E) := fun κ _ T F card rank => by
    obtain ⟨T₁, h₁⟩ := rank_eq_card_width_iff_exists_left_inverse.1 rank
    obtain ⟨T₂, h₂⟩ := rank_eq_card_height_iff_exists_right_inverse.1 (rank.trans card)
    rw [average, ← systematic (F * T₁), ← withLeft_mul (fromRows 1 (F * T₁)) h₂, fromRows_mul, Matrix.one_mul,
      Matrix.mul_assoc, h₁, Matrix.mul_one]
  refine square.small (fun _ => bounded _) (bounded _) (fun x => ?_) le rare
  rw [average _ fun E => Ψ (E + x)]
  exact hidden x D hD f hf

end PlainMinRank.Uniform
