import PartitionRank.Multilinear.Zeros
import PartitionRank.Background.ShortSums
import PartitionRank.Background.FieldSize

/-!
# The two ranks of a multilinear map (Section 3)

A form in `k` arguments is a vector-valued map in `d = k - 1` arguments, and the proof works with maps.
`Forms/AsMaps` translates back.
-/

noncomputable section

namespace PartitionRank.Map

open Finset Pointwise

variable {ι : Type} {K : Type} [Field K]
  {V V' : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, AddCommGroup (V' i)] [∀ i, Module K (V' i)]
  {W W' : Type} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']
  {F : MultilinearMap K V W} {F' : MultilinearMap K V' W'}

/-- `F'` is a restriction of `F`: it comes from `F` by applying linear maps to the arguments and to the value. -/
def IsRestriction (F' : MultilinearMap K V' W') (F : MultilinearMap K V W) : Prop :=
  ∃ (l₀ : W →ₗ[K] W') (l : ∀ i, V' i →ₗ[K] V i), F' = l₀.compMultilinearMap (F.compLinearMap l)

variable [DecidableEq ι] [Fintype ι]

/-! ## Partition rank -/

variable (K V W) in
/-- A product is a multilinear form in a nonempty set of arguments, times a multilinear map in the others. -/
def products : Set ((∀ i, V i) → W) :=
  {P | ∃ (S : Finset ι) (a : (∀ i, V i) → K) (b : (∀ i, V i) → W),
    S.Nonempty ∧ IsMultilinearIn K S a ∧ IsMultilinearIn K Sᶜ b ∧ ∀ x, P x = a x • b x}

/-- The least number of products that add up to `F`. -/
def prank (F : MultilinearMap K V W) : ℕ := sInf {m : ℕ | ⇑F ∈ m • products K V W}

theorem prank_le {m : ℕ} (h : ⇑F ∈ m • products K V W) : prank F ≤ m := Nat.sInf_le h

@[simp] theorem prank_zero : prank (0 : MultilinearMap K V W) = 0 := Nat.le_zero.1 (prank_le rfl)

section
variable [Nonempty ι] [Module.Finite K W]

/-- The minimum is attained, since each coordinate of `F` gives a product. -/
theorem mem_prank_nsmul (F : MultilinearMap K V W) : ⇑F ∈ prank F • products K V W := by
  let b := Module.finBasis K W
  refine Nat.sInf_mem (s := {m : ℕ | ⇑F ∈ m • products K V W})
    ⟨_, Set.mem_nsmul_iff_sum.2 ⟨fun j x => b.coord j (F x) • b j, fun j => ?_, by ext x; simp⟩⟩
  exact ⟨univ, _, fun _ => b j, univ_nonempty, (isMultilinearIn_univ F).map (b.coord j), by simpa using .const _,
    fun _ => rfl⟩

theorem prank_add_le (F G : MultilinearMap K V W) : prank (F + G) ≤ prank F + prank G :=
  prank_le (by rw [add_nsmul]; exact Set.add_mem_add (mem_prank_nsmul F) (mem_prank_nsmul G))

theorem prank_sum_le {α : Type} (s : Finset α) (F : α → MultilinearMap K V W) :
    prank (∑ a ∈ s, F a) ≤ ∑ a ∈ s, prank (F a) :=
  le_sum_of_subadditive prank prank_zero.le prank_add_le s F

/-- **Lemma 3.1(a),** for partition rank. -/
theorem IsRestriction.prank_le (h : IsRestriction F' F) : prank F' ≤ prank F := by
  obtain ⟨l₀, l, rfl⟩ := h
  refine Map.prank_le (map_mem_nsmul (mem_prank_nsmul F) (fun P (y : ∀ i, V' i) => l₀ (P fun i => l i (y i)))
    (fun _ _ => funext fun _ => l₀.map_add _ _) ?_)
  rintro P ⟨S, a, b, hS, ha, hb, hP⟩
  exact ⟨S, _, _, hS, ha.comp l, (hb.comp l).map l₀, by simp [hP]⟩

end

/-! ## Analytic rank -/

variable [Fintype K] [∀ i, Finite (V i)] [∀ i, Finite (V' i)]

/-- `F` vanishes with probability `Q ^ (-arank F)`, where the field has `Q` elements. -/
def arank (F : MultilinearMap K V W) : ℝ := -Real.logb (Fintype.card K) ((unif _).pr (F · = 0))

omit [DecidableEq ι] in
theorem arank_nonneg (F : MultilinearMap K V W) : 0 ≤ arank F :=
  neg_nonneg.2 (Real.logb_nonpos (one_lt_card K) (Law.pr_nonneg _ _) (Law.pr_le_one _ _))

variable [Nonempty ι]

omit [DecidableEq ι] [Fintype K] in
theorem pr_zero_pos (F : MultilinearMap K V W) : 0 < (unif _).pr (F · = 0) := pr_unif_pos ⟨0, F.map_zero⟩

omit [DecidableEq ι] in
theorem arank_pos (ne : F ≠ 0) : 0 < arank F := by
  refine neg_pos.2 (Real.logb_neg (one_lt_card K) (pr_zero_pos F) ((Law.pr_le_one _ _).lt_of_ne fun h => ?_))
  exact ne (MultilinearMap.ext fun x => Law.pr_eq_one_iff.1 h x (mem_support_unif x))

/-- **Lemma 3.1(a),** for analytic rank. -/
theorem IsRestriction.arank_le (h : IsRestriction F' F) : arank F' ≤ arank F := by
  obtain ⟨l₀, l, rfl⟩ := h
  exact neg_le_neg <| Real.logb_le_logb_of_le (one_lt_card K) (pr_zero_pos F) <|
    (pr_zero_le_pr_comp_zero F l).trans (Law.pr_mono _ fun y hy => by simp [hy])

/-! ## Splittings -/

/-- One round of peeling: `F` as a main part, meant to be a short sum of products, plus a remainder. -/
structure Splitting (F : MultilinearMap K V W) where
  (main rem : MultilinearMap K V W)
  eq_add : F = main + rem

instance : Inhabited (Splitting F) := ⟨F, 0, (add_zero F).symm⟩

/-- A splitting passes to any restriction, and neither rank increases. -/
theorem IsRestriction.exists_splitting [Module.Finite K W] (h : IsRestriction F' F) (D : Splitting F) :
    ∃ D' : Splitting F', prank D'.main ≤ prank D.main ∧ arank D'.rem ≤ arank D.rem := by
  obtain ⟨l₀, l, rfl⟩ := h
  obtain ⟨main, rem, rfl⟩ := D
  exact ⟨⟨l₀.compMultilinearMap (main.compLinearMap l), l₀.compMultilinearMap (rem.compLinearMap l), by ext; simp⟩,
    IsRestriction.prank_le ⟨l₀, l, rfl⟩, IsRestriction.arank_le ⟨l₀, l, rfl⟩⟩

end PartitionRank.Map
