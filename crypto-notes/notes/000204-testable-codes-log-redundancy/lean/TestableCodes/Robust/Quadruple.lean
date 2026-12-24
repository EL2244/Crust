import TestableCodes.Robust.Minimal

/-!
# Four functions and their disagreement

Fix two kinds of columns and two kinds of rows. For each of the four pairs, Lemma A.1 gives a function near `f` that
satisfies both kinds of constraints. We choose these four functions to disagree as little as possible, with a small
penalty for straying from `f`.
-/

noncomputable section

namespace TestableCodes.Robust

variable {F : Type} [Field F] [Fintype F] [Alphabet F] {r ν : ℕ} {δ ρ : ℝ} {Λ : LocalCodes F r δ}
  {I J : Bool ↪ ZMod 3} {f : G F ν → F}

variable (Λ ν I J) in
/-- Four functions `f_ab ∈ 𝒜ₐ' ∩ 𝒜_b`, where `a` runs through the pair `I` and `b` through the pair `J`. The other
member of the pair is written `!a` or `!b`. -/
structure Quadruple where
  f : Bool → Bool → G F ν → F
  mem : ∀ a b, f a b ∈ Λ.right ν (I a) ⊓ Λ.left ν (J b)

namespace Quadruple
variable (Q : Quadruple ν Λ I J) (a b : Bool)

/-- The difference of the two functions in `𝒜ₐ'`. The characteristic is two. -/
def x : G F ν → F := Q.f a true + Q.f a false

/-- The difference of the two functions in `𝒜_b`. -/
def y : G F ν → F := Q.f true b + Q.f false b

/-- The union of the columns on which `xₐ` is not zero. -/
def X : Set (G F ν) := (columns (I a)).support (Q.x a)

/-- The union of the rows on which `y_b` is not zero. -/
def Y : Set (G F ν) := (rows (J b)).support (Q.y b)

/-- The **disagreement**, which is the paper's `m`. -/
def disagreement : ℝ := ∑ a, density (Q.X a) + ∑ b, density (Q.Y b)

/-- The quantity to be minimized. -/
def potential (f : G F ν → F) : ℝ := Q.disagreement + α / 4 * ∑ a, ∑ b, relDist f (Q.f a b)

/-! ## The differences -/

theorem x_mem : Q.x a ∈ Λ.right ν (I a) := add_mem (Q.mem a true).1 (Q.mem a false).1

theorem y_mem : Q.y b ∈ Λ.left ν (J b) := add_mem (Q.mem true b).2 (Q.mem false b).2

theorem isUnion_X : (columns (I a)).IsUnion (Q.X a) := Cosets.isUnion_support _ _

theorem isUnion_Y : (rows (J b)).IsUnion (Q.Y b) := Cosets.isUnion_support _ _

variable {Q a} in
theorem x_eq_zero {g : G F ν} (outside : g ∉ Q.X a) : Q.x a g = 0 := Cosets.eq_zero_of_notMem_support _ outside

variable {Q b} in
theorem y_eq_zero {g : G F ν} (outside : g ∉ Q.Y b) : Q.y b g = 0 := Cosets.eq_zero_of_notMem_support _ outside

/-- The support of `xₐ` nearly fills `Xₐ`. -/
theorem x_fills : 99 / 100 * density (Q.X a) ≤ density {g | Q.x a g ≠ 0} :=
  density_support_le _ (mem_right_iff.1 (Q.x_mem a))

/-- The support of `y_b` nearly fills `Y_b`. -/
theorem y_fills : 99 / 100 * density (Q.Y b) ≤ density {g | Q.y b g ≠ 0} :=
  density_support_le _ (mem_left_iff.1 (Q.y_mem b))

/-- The four differences add up to zero. -/
theorem x_add_x (g : G F ν) : Q.x a g + Q.x (!a) g = Q.y b g + Q.y (!b) g := by
  cases a <;> cases b <;> simp only [x, y, Pi.add_apply, Bool.not_true, Bool.not_false] <;> ring

theorem disagreement_eq :
    Q.disagreement = density (Q.X a) + density (Q.X !a) + density (Q.Y b) + density (Q.Y !b) := by
  cases a <;> cases b <;> simp only [disagreement, Fintype.sum_bool, Bool.not_true, Bool.not_false] <;> ring

theorem density_add_le : density (Q.X a) + density (Q.Y b) ≤ Q.disagreement := by
  linarith [Q.disagreement_eq a b, density_nonneg (Q.X !a), density_nonneg (Q.Y !b)]

theorem density_X_le : density (Q.X a) ≤ Q.disagreement :=
  (le_add_of_nonneg_right (density_nonneg _)).trans (Q.density_add_le a true)

theorem density_Y_le : density (Q.Y b) ≤ Q.disagreement :=
  (le_add_of_nonneg_left (density_nonneg _)).trans (Q.density_add_le true b)

theorem disagreement_nonneg : 0 ≤ Q.disagreement := (density_nonneg _).trans (Q.density_X_le true)

/-- Without disagreement, the four functions are equal. -/
theorem f_eq (agree : Q.disagreement = 0) : Q.f a b = Q.f true true := by
  have along (a) : Q.f a true = Q.f a false := funext fun g =>
    CharTwo.add_eq_zero.1 (x_eq_zero (notMem_of_density_nonpos (agree ▸ Q.density_X_le a) g))
  have across (b) : Q.f true b = Q.f false b := funext fun g =>
    CharTwo.add_eq_zero.1 (y_eq_zero (notMem_of_density_nonpos (agree ▸ Q.density_Y_le b) g))
  cases a <;> cases b <;> simp only [along, across]

/-! ## Minimizing the potential -/

theorem le_potential : Q.disagreement + α / 4 * relDist f (Q.f a b) ≤ Q.potential f := by
  rw [potential, ← Fintype.sum_prod_type']
  gcongr
  exact Finset.single_le_sum (f := fun p : Bool × Bool => relDist f (Q.f p.1 p.2)) (fun _ _ => Law.pr_nonneg _ _)
    (Finset.mem_univ (a, b))

variable (I J) in
/-- Lemma A.1 provides four functions within `513 ρ` of `f`, and their potential is at most `4200 ρ`. -/
theorem exists_potential_le (left : ∀ k, IsClose ρ f (Λ.left ν k)) (right : ∀ k, IsClose ρ f (Λ.right ν k)) :
    ∃ Q : Quadruple ν Λ I J, Q.potential f ≤ 4200 * ρ := by
  obtain ⟨Q, near⟩ : ∃ Q : Quadruple ν Λ I J, ∀ a b, relDist f (Q.f a b) ≤ 513 * ρ := by
    choose f' mem near using fun a b => isClose_inf (right (I a)) (left (J b))
    exact ⟨⟨f', mem⟩, near⟩
  have apart (a b a' b') : density {g | (Q.f a b + Q.f a' b') g ≠ 0} ≤ 1026 * ρ := calc
    _ = relDist (Q.f a b) (Q.f a' b') := Law.pr_congr _ fun g => CharTwo.add_eq_zero.not
    _ ≤ 1026 * ρ := by linarith [relDist_le_add f (Q.f a b) (Q.f a' b'), near a b, near a' b']
  have fewColumns (a) : 99 / 100 * density (Q.X a) ≤ 1026 * ρ := (Q.x_fills a).trans (apart ..)
  have fewRows (b) : 99 / 100 * density (Q.Y b) ≤ 1026 * ρ := (Q.y_fills b).trans (apart ..)
  refine ⟨Q, ?_⟩
  simp only [potential, disagreement, Fintype.sum_bool]
  linarith [fewColumns true, fewColumns false, fewRows true, fewRows false, density_nonneg (Q.X true),
    near true true, near true false, near false true, near false false]

/-- Subtract the correction `f₀` from `f_ab`. This subtracts it from `xₐ` and `y_b`, and keeps the other differences. -/
def correct (f₀ : G F ν → F) (h₀ : f₀ ∈ Λ.right ν (I a) ⊓ Λ.left ν (J b)) : Quadruple ν Λ I J where
  f a' b' := if a' = a ∧ b' = b then Q.f a' b' - f₀ else Q.f a' b'
  mem a' b' := by
    split_ifs with same
    · obtain ⟨rfl, rfl⟩ := same
      exact sub_mem (Q.mem a' b') h₀
    · exact Q.mem a' b'

/-- If the potential is least, then no correction of `f_ab` improves the pair `xₐ, y_b`. -/
theorem isMinimal (least : ∀ Q' : Quadruple ν Λ I J, Q.potential f ≤ Q'.potential f) :
    IsMinimal Λ (I a) (J b) (Q.x a) (Q.y b) := fun f₀ h₀ => by
  -- Only three terms of the potential change.
  have terms : density (Q.X a) + density (Q.Y b) + α / 4 * relDist f (Q.f a b) ≤
      density ((columns (I a)).support (Q.x a - f₀)) + density ((rows (J b)).support (Q.y b - f₀)) +
        α / 4 * relDist f (Q.f a b - f₀) := by
    have corrected := least (Q.correct a b f₀ h₀)
    cases a <;> cases b <;>
      simp [correct, potential, disagreement, X, Y, x, y, sub_add_eq_add_sub, ← add_sub_assoc] at corrected ⊢ <;>
      linarith
  have strays : relDist f (Q.f a b - f₀) ≤ relDist f (Q.f a b) + density {g | f₀ g ≠ 0} :=
    Law.pr_le_add _ fun g => by rw [Pi.sub_apply]; grind
  rw [cost_zero, cost, ← X, ← Y]
  linarith

instance : Finite (Quadruple ν Λ I J) := .of_injective Quadruple.f fun ⟨_, _⟩ ⟨_, _⟩ same => by congr

variable (I J) in
/-- The quadruple of least potential has small potential, and all its pairs `xₐ, y_b` are minimal. -/
theorem exists_minimal (left : ∀ k, IsClose ρ f (Λ.left ν k)) (right : ∀ k, IsClose ρ f (Λ.right ν k)) :
    ∃ Q : Quadruple ν Λ I J, Q.potential f ≤ 4200 * ρ ∧ ∀ a b, IsMinimal Λ (I a) (J b) (Q.x a) (Q.y b) := by
  obtain ⟨Q₀, start⟩ := exists_potential_le I J left right
  have : Nonempty (Quadruple ν Λ I J) := ⟨Q₀⟩
  obtain ⟨Q, least⟩ := Finite.exists_min fun Q : Quadruple ν Λ I J => Q.potential f
  exact ⟨Q, (least Q₀).trans start, fun a b => Q.isMinimal a b least⟩

end Quadruple

end TestableCodes.Robust
