import DenseCNF.Lifting.Balanced
import DenseCNF.Lifting.Closure
/-!
# Drawing blocks one after another (Proposition 11.1, third step)

If each block is `κ`-balanced given the earlier ones, then `k` independent equations hold with probability at most
`2 ^ (-κ k / b)`. An induction on the blocks takes the place of the paper's Gaussian elimination.
-/
noncomputable section
namespace DenseCNF.Blocks
open Finset Function
variable {Block Bit : Type} [DecidableEq Block] [DecidableEq Bit]

/-- `CanDraw κ marked Goal N x`: starting from `x`, the blocks of `N` can be drawn afresh one after another, each with
`κ`-balanced unmarked bits given the earlier ones, so that `Goal` holds at the end whatever the marked bits are. -/
inductive CanDraw (κ : ℝ) (marked : Block → Bit) (Goal : (Block → Bit → Bool) → Prop) :
    Finset Block → (Block → Bit → Bool) → Prop
  | done {x} : Goal x → CanDraw κ marked Goal ∅ x
  | draw {i N x} (ν : Law (Bit → Bool)) : i ∉ N → Balanced κ (marked i) ν →
      (∀ s ∈ ν.support, ∀ b, CanDraw κ marked Goal N (update x i (update s (marked i) b))) →
      CanDraw κ marked Goal (insert i N) x

variable {κ : ℝ} {marked : Block → Bit} {Goal Goal' : (Block → Bit → Bool) → Prop} {N M : Finset Block}
  {x : Block → Bit → Bool}

theorem CanDraw.andThen (h : CanDraw κ marked Goal N x) (disjoint : Disjoint N M)
    (next : ∀ y, Goal y → CanDraw κ marked Goal' M y) : CanDraw κ marked Goal' (N ∪ M) x := by
  induction h with
  | done h => simpa using next _ h
  | draw ν new balanced _ ih =>
    rw [disjoint_insert_left] at disjoint
    rw [insert_union]
    exact .draw ν (by simp [new, disjoint.1]) balanced fun s hs b => ih s hs b disjoint.2

/-- To draw the blocks `N`, keep up an invariant `Inv D` of the set `D` of blocks drawn so far. -/
theorem canDraw_of_invariant (Inv : Finset Block → (Block → Bit → Bool) → Prop) (start : Inv ∅ x)
    (step : ∀ D ⊆ N, ∀ i ∈ N, i ∉ D → ∀ y, Inv D y → ∃ ν, Balanced κ (marked i) ν ∧
      ∀ s ∈ ν.support, ∀ b, Inv (insert i D) (update y i (update s (marked i) b))) :
    CanDraw κ marked (Inv N) N x := by
  refine N.induction_on' (motive := fun D => CanDraw κ marked (Inv D) D x) (.done start) fun i D hi hD new ih => ?_
  have := ih.andThen (Goal' := Inv (insert i D)) (disjoint_singleton_right.2 new) fun y hy =>
    have ⟨ν, balanced, keeps⟩ := step D hD i hi new y hy
    .draw ν (notMem_empty i) balanced fun s hs b => .done (keeps s hs b)
  rwa [union_comm, ← insert_eq] at this

/-- Blocks that do not matter are drawn uniformly. -/
theorem canDraw_uniformly [Fintype Bit] (hκ : κ ≤ 1 / 2) : CanDraw κ marked (fun y => ∀ i ∉ N, y i = x i) N x :=
  canDraw_of_invariant (fun D y => ∀ i ∉ D, y i = x i) (by simp) fun D _ i _ _ y hy =>
    ⟨unif _, balanced_unif hκ, by simp +contextual [hy]⟩

theorem CanDraw.mono (h : CanDraw κ marked Goal N x) (weaker : ∀ y, Goal y → Goal' y) : CanDraw κ marked Goal' N x := by
  simpa using h.andThen (disjoint_empty_right N) fun y hy => .done (weaker y hy)

/-! ## The result is hard to guess -/

variable [Fintype Block] [Fintype Bit]

/-- The point with these bits. -/
def point (x : Block → Bit → Bool) : Point (Form (Block × Bit)) :=
  Fintype.linearCombination 𝔽₂ fun v => bit (x v.1 v.2)

omit [DecidableEq Block] [DecidableEq Bit] in
theorem point_apply (x : Block → Bit → Bool) (f : Form (Block × Bit)) :
    point x f = ∑ i, ∑ j with f (i, j) ≠ 0, bit (x i j) := by
  have scalar : ∀ a b : 𝔽₂, a • b = if a ≠ 0 then b else 0 := by decide
  simp only [point, Fintype.linearCombination_apply, Fintype.sum_prod_type, sum_filter, scalar]

@[simp] theorem values_point (x : Block → Bit → Bool) (v : Block × Bit) : values (point x) v = x v.1 v.2 :=
  bit_injective (by simp [bit_values, point])

/-- Under `μ` only the blocks `N` of `x` are changed, and each independent equation on them has `κ / b` bits of
entropy. -/
structure HardToGuess (κ : ℝ) (N : Finset Block) (x : Block → Bit → Bool) (μ : Law (Block → Bit → Bool)) : Prop where
  keeps : ∀ y ∈ μ.support, ∀ i ∉ N, y i = x i
  pr_le : ∀ Q guess, μ.pr (fun y => Agree Q guess (point y)) ≤
    2 ^ (-(κ / Fintype.card Bit) * dimOver Q (blockSpace Nᶜ))

/-- A form that does not use the later blocks `N` has its value as soon as the block `i` is drawn. -/
private theorem point_apply_of_keeps {i : Block} {s : Bit → Bool} {y : Block → Bit → Bool} {f : Form (Block × Bit)}
    (hf : f ∈ blockSpace Nᶜ) (keeps : ∀ k ∉ N, y k = update x i s k) :
    point y f = ∑ j with f (i, j) ≠ 0, bit (s j) + ∑ k ∈ univ.erase i, ∑ j with f (k, j) ≠ 0, bit (x k j) := by
  have : point y f = point (update x i s) f := by
    rw [point_apply, point_apply]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j hj => ?_
    rw [keeps k fun hk => (mem_filter.1 hj).2 (mem_blockSpace.1 hf _ (by simpa using hk))]
  rw [this, point_apply, ← add_sum_erase _ _ (mem_univ i), update_self]
  exact congrArg _ (sum_congr rfl fun k hk => by rw [update_of_ne (ne_of_mem_erase hk)])

private theorem one_sub_le_two_rpow_neg (hκ : 0 ≤ κ) : 1 - κ ≤ (2 : ℝ) ^ (-κ) := by
  have := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos two_pos) hκ
  rw [Real.rpow_def_of_pos two_pos]
  linarith [Real.add_one_le_exp (Real.log 2 * -κ)]

/-- One more block accounts for at most `b` more equations. If it accounts for any, then one of them is decided by
that block, and holds with probability at most `1 - κ`. -/
theorem HardToGuess.bind [Nonempty Bit] {i : Block} {ν : Law (Bit → Bool)}
    {μ : (Bit → Bool) → Law (Block → Bit → Bool)} (hκ : 0 ≤ κ) (new : i ∉ N)
    (balanced : ∀ t : Finset Bit, t.Nonempty → ∀ c, ν.pr (fun s => ∑ j ∈ t, bit (s j) = c) ≤ 1 - κ)
    (later : ∀ s ∈ ν.support, HardToGuess κ N (update x i s) (μ s)) : HardToGuess κ (insert i N) x (ν.bind μ) where
  keeps y hy k hk := by
    obtain ⟨s, hs, hy⟩ := Law.mem_support_bind.1 hy
    rw [mem_insert, not_or] at hk
    rw [(later s hs).keeps y hy k hk.2, update_of_ne hk.1]
  pr_le Q guess := by
    have b_pos : (0 : ℝ) < Fintype.card Bit := Nat.cast_pos.2 Fintype.card_pos
    have rate := div_nonneg hκ b_pos.le
    by_cases decided : Q ⊓ blockSpace Nᶜ ≤ blockSpace (insert i N)ᶜ
    · have no_more : dimOver Q (blockSpace (insert i N)ᶜ) ≤ dimOver Q (blockSpace Nᶜ) := by
        have := dimOver_add_dim_inf Q (blockSpace Nᶜ)
        have := dimOver_add_dim_inf Q (blockSpace (insert i N)ᶜ)
        have := dim_mono (_root_.le_inf inf_le_left decided)
        omega
      exact ν.ex_le_const_support fun s hs => ((later s hs).pr_le Q guess).trans <|
        Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonpos_left (mod_cast no_more) (by linarith))
    · obtain ⟨f, ⟨hfQ, hf⟩, uses⟩ := Set.not_subset.1 decided
      have nonzero : Finset.Nonempty {j | f (i, j) ≠ 0} := by
        simp only [SetLike.mem_coe, mem_blockSpace, mem_compl, not_not, mem_insert, Prod.forall] at hf uses
        simp only [Finset.Nonempty, mem_filter, mem_univ]; grind
      have at_most : (dimOver Q (blockSpace (insert i N)ᶜ) : ℝ) ≤ Fintype.card Bit + dimOver Q (blockSpace Nᶜ) := by
        have : (dim (blockSpace (insert i N)ᶜ ⊔ Q) : ℝ) ≤ dim (blockSpace Nᶜ ⊔ Q) :=
          mod_cast dim_mono (sup_le_sup_right (blockSpace_mono (compl_subset_compl.2 (subset_insert i N))) Q)
        rw [cast_dimOver, cast_dimOver, dim_blockSpace, dim_blockSpace, ← card_erase_add_one (mem_compl.2 new),
          ← compl_insert]
        push_cast; linarith
      set bound : ℝ := 2 ^ (-(κ / Fintype.card Bit) * dimOver Q (blockSpace Nᶜ))
      set c := guess f - ∑ k ∈ univ.erase i, ∑ j with f (k, j) ≠ 0, bit (x k j)
      calc _ ≤ ν.ex fun s => if ∑ j with f (i, j) ≠ 0, bit (s j) = c then bound else 0 := by
            refine ν.ex_mono_support fun s hs => ?_
            split_ifs with right
            · exact (later s hs).pr_le Q guess
            · refine (Law.pr_eq_zero_iff.2 fun y hy agrees => right (eq_sub_of_add_eq ?_)).le
              rw [agrees hfQ, point_apply_of_keeps hf ((later s hs).keeps y hy)]
        _ ≤ 2 ^ (-κ) * bound := by
            rw [Law.ex_ite, mul_zero, add_zero]
            exact mul_le_mul_of_nonneg_right ((balanced _ nonzero c).trans (one_sub_le_two_rpow_neg hκ)) (by positivity)
        _ ≤ _ := by
            rw [← Real.rpow_add two_pos]
            refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
            linarith [mul_le_mul_of_nonneg_left at_most rate, div_mul_cancel₀ κ b_pos.ne']

theorem CanDraw.exists_law [Nonempty Bit] (h : CanDraw κ marked Goal N x) (hκ : 0 ≤ κ) (hκ2 : κ ≤ 1 / 2) :
    ∃ μ : Law (Block → Bit → Bool), (∀ y ∈ μ.support, Goal y) ∧ HardToGuess κ N x μ := by
  induction h with
  | @done x h =>
    refine ⟨.pure x, by simpa using h, by simp, fun Q guess => ?_⟩
    rw [dimOver_of_le fun f _ => by simp [mem_blockSpace]]
    simpa using Law.pr_le_one _ _
  | @draw i N x ν new balanced _ ih =>
    let block := ν.bind fun s => (unif Bool).map (update s (marked i))
    have later : ∀ s ∈ block.support, ∃ μ, (∀ y ∈ μ.support, Goal y) ∧ HardToGuess κ N (update x i s) μ := by
      simp only [block, Law.mem_support_bind, Law.mem_support_map]
      rintro _ ⟨s, hs, b, -, rfl⟩
      exact ih s hs b
    have : Nonempty (Law (Block → Bit → Bool)) := ⟨.pure x⟩
    choose! μ reaches hard using later
    refine ⟨block.bind μ, fun y hy => ?_, .bind hκ new (fun _ => balanced.with_coin hκ2) hard⟩
    obtain ⟨s, hs, hy⟩ := Law.mem_support_bind.1 hy
    exact reaches s hs y hy

end DenseCNF.Blocks
