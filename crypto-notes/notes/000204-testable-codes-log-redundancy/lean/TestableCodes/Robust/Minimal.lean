import TestableCodes.Robust.Agreement

/-!
# Pairs that no correction improves

Subtracting one word `f₀` of `𝒜ₐ' ∩ 𝒜_b` from `x ∈ 𝒜ₐ'` and from `y ∈ 𝒜_b` may reduce the number of nonzero columns of
`x` and of nonzero rows of `y`. Suppose that no `f₀` does so by much. Then `x` and `y` differ often wherever `x` has
many nonzero columns, for otherwise Lemma A.1 would supply a correction.
-/

noncomputable section

namespace TestableCodes.Robust

/-- The small constant in the proof of Proposition 6.3. -/
scoped notation "α" => (1 / 100 : ℝ)

variable {F : Type} [Field F] [Fintype F] [Alphabet F] {r ν : ℕ} {δ : ℝ} {Λ : LocalCodes F r δ} {a b : ZMod 3}
  {x y f₀ : G F ν → F} {g : G F ν}

variable (a b x y f₀) in
/-- The **cost** of the correction `f₀` counts the nonzero columns and rows that it leaves, with a small penalty for its
own size. -/
def cost : ℝ :=
  density ((columns a).support (x - f₀)) + density ((rows b).support (y - f₀)) + α / 4 * density {g | f₀ g ≠ 0}

variable (Λ a b x y) in
/-- The pair `x, y` is **minimal** if no correction costs less than doing nothing. -/
def IsMinimal : Prop := ∀ f₀ ∈ Λ.right ν a ⊓ Λ.left ν b, cost a b x y 0 ≤ cost a b x y f₀

theorem cost_zero : cost a b x y 0 = density ((columns a).support x) + density ((rows b).support y) := by
  simp [cost, density]

variable (a b x y f₀ g) in
/-- The cost, measured in the double coset of `g`. -/
def costAt : ℝ :=
  columnDist (array a b x g) (array a b f₀ g) + rowDist (array a b y g) (array a b f₀ g) +
    α / 4 * entryDist (array a b f₀ g) (array a b 0 g)

theorem ex_costAt : ((unif (G F ν)).ex fun g => costAt a b x y f₀ g) = cost a b x y f₀ := by
  simp only [cost, costAt, columnDist_array, rowDist_array, entryDist_array, Law.ex_add, Law.ex_const_mul,
    Cosets.ex_densityAt, Pi.zero_apply]

/-- A correction cannot help on any one double coset, because it could be applied only where it helps. -/
theorem IsMinimal.costAt_le (minimal : IsMinimal Λ a b x y) (h₀ : f₀ ∈ Λ.right ν a ⊓ Λ.left ν b) (g : G F ν) :
    costAt a b x y 0 g ≤ costAt a b x y f₀ g := by
  classical
  let helps : Set (G F ν) := {g | costAt a b x y f₀ g < costAt a b x y 0 g}
  have union : (doubleCosets a b).IsUnion helps := fun g p => by
    simp only [helps, Set.mem_ofPred_eq, costAt, columnDist_array, rowDist_array, entryDist_array,
      Cosets.densityAt_point]
  -- Set f₀ to zero on the other double cosets. The result is still a codeword,
  have pullback (g) : array a b (helps.indicator f₀) g = array a b (if g ∈ helps then f₀ else 0) g := by
    ext
    simp only [array, Set.indicator_apply, union g, ite_apply, Pi.zero_apply]
  have codeword : helps.indicator f₀ ∈ Λ.right ν a ⊓ Λ.left ν b := mem_inf_iff.2 fun g => by
    rw [pullback]
    split_ifs
    exacts [mem_inf_iff.1 h₀ g, .zero]
  -- and on every double coset it has the smaller of the two costs.
  have better (g) : costAt a b x y (helps.indicator f₀) g = min (costAt a b x y f₀ g) (costAt a b x y 0 g) := by
    rw [costAt, pullback]
    split_ifs with hg
    exacts [(min_eq_left hg.out.le).symm, (min_eq_right (le_of_not_gt hg)).symm]
  by_contra! lower
  have cheaper : cost a b x y (helps.indicator f₀) < cost a b x y 0 := by
    simp only [← ex_costAt, better]
    exact (unif _).ex_lt_ex (fun g _ => min_le_right _ _) ⟨g, mem_support_unif g, (min_le_left _ _).trans_lt lower⟩
  exact (minimal _ codeword).not_gt cheaper

/-- In a double coset where at least a fraction `α` of the columns of `x` are nonzero, `x` and `y` differ on at least a
fraction `α / 512` of the elements. -/
theorem IsMinimal.differ_often (minimal : IsMinimal Λ a b x y) (hx : x ∈ Λ.right ν a) (hy : y ∈ Λ.left ν b)
    (dense : α ≤ (doubleCosets a b).densityAt ((columns a).support x) g) :
    α / 512 ≤ (doubleCosets a b).densityAt {g | x g ≠ y g} g := by
  obtain ⟨f₀, h₀, agrees⟩ := agreement hx hy
  suffices α ≤ 256 * entryDist (array a b x g) (array a b y g) + α / 4 by rw [← entryDist_array]; linarith
  calc α ≤ costAt a b x y 0 g := by
        rw [costAt, columnDist_array, sub_zero]
        linarith [rowDist_nonneg (array a b y g) (array a b 0 g), entryDist_nonneg (array a b 0 g) (array a b 0 g)]
    _ ≤ costAt a b x y f₀ g := minimal.costAt_le h₀ g
    _ ≤ 256 * entryDist (array a b x g) (array a b y g) + α / 4 :=
      add_le_add (agrees g) (by linarith [entryDist_le_one (array a b f₀ g) (array a b 0 g)])

end TestableCodes.Robust
