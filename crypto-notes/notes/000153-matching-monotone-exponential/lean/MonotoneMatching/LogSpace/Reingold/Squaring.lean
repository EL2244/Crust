import MonotoneMatching.LogSpace.Reingold.Labels

/-!
# Repeated squaring makes every component a clique

Let `ℓ = 2 ^ r`, and let the graph have at most `8 ^ ℓ` vertices. The first `100 ℓ` derandomized squarings use expanders of
constant degree, and raise the gap to a constant. Then `r + 2` squarings, with expanders that get better and better, make the
eigenvalues so small that any two vertices of a component are adjacent. All along, a label has only `O(ℓ)` digits.
-/

noncomputable section

namespace MonotoneMatching.Reingold

/-! ## The eigenvalues -/

/-- The bound on the eigenvalues of the expander that is used in the round `m`. It is constant up to the round `m₀`. -/
def quality (m₀ m : ℕ) : ℝ := (1 / 25) ^ 2 ^ (m - m₀)

theorem quality_pos (m₀ m : ℕ) : 0 < quality m₀ m := pow_pos (by norm_num) _

theorem quality_le_one (m₀ m : ℕ) : quality m₀ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

/-- The bound on the eigenvalues after `m` rounds, if the gap is `γ` at the start. -/
def eigenvalue (γ : ℝ) (m₀ : ℕ) : ℕ → ℝ
  | 0 => 1 - γ
  | m + 1 => (1 - quality m₀ m) * eigenvalue γ m₀ m ^ 2 + quality m₀ m

section
variable {γ : ℝ} {m₀ : ℕ}

theorem eigenvalue_nonneg (hγ : γ ≤ 1) : ∀ m, 0 ≤ eigenvalue γ m₀ m
  | 0 => sub_nonneg.2 hγ
  | m + 1 => add_nonneg (mul_nonneg (sub_nonneg.2 (quality_le_one m₀ m)) (sq_nonneg _)) (quality_pos m₀ m).le

/-- In the first phase the gap grows by a factor `6/5` in each round, until it is `3/4`. -/
theorem first_phase (pos : 0 < γ) (hγ : γ ≤ 1) {m : ℕ} (le : m ≤ m₀) :
    eigenvalue γ m₀ m ≤ 1 / 4 ∨ eigenvalue γ m₀ m ≤ 1 - (6 / 5) ^ m * γ := by
  induction m with
  | zero => exact .inr (by simp [eigenvalue])
  | succ m ih =>
    have nonneg := eigenvalue_nonneg (m₀ := m₀) hγ m
    have gap : 0 < (6 / 5) ^ m * γ := by positivity
    replace ih := ih (by omega)
    rw [eigenvalue, quality, Nat.sub_eq_zero_of_le (by omega), pow_zero, pow_one, pow_succ _ m]
    generalize eigenvalue γ m₀ m = x at nonneg ih ⊢
    obtain small | large := le_or_gt x (1 / 4)
    · exact .inl (by linarith [mul_le_mul_of_nonneg_left small nonneg])
    · replace ih := ih.resolve_left large.not_ge
      exact .inr (by linarith [mul_nonneg (sub_nonneg.2 large.le) (show 0 ≤ 1 - x by linarith)])

/-- In the second phase the number of leading zeros doubles in each round. -/
theorem second_phase (pos : 0 < γ) (hγ : γ ≤ 1) (enough : 1 ≤ (6 / 5) ^ m₀ * γ) (j : ℕ) :
    eigenvalue γ m₀ (m₀ + j) ≤ (1 / 2) ^ 2 ^ j / 2 := by
  induction j with
  | zero => obtain h | h := first_phase pos hγ (le_refl m₀) <;> norm_num <;> linarith
  | succ j ih =>
    have square := pow_le_pow_left₀ (eigenvalue_nonneg hγ _) ih 2
    have good : quality m₀ (m₀ + j) ≤ ((1 / 2) ^ 2 ^ j) ^ 2 * (4 / 25) := calc
      _ = ((1 / 2 : ℝ) ^ 2 ^ j) ^ 2 * (4 / 25) ^ 2 ^ j := by
        rw [quality, Nat.add_sub_cancel_left, pow_right_comm, ← mul_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_of_le_one (by norm_num) (by norm_num) (by positivity)) (sq_nonneg _)
    rw [← Nat.add_assoc, eigenvalue, pow_succ 2, pow_mul]
    generalize (1 / 2 : ℝ) ^ 2 ^ j = y at square good ⊢
    linarith [mul_nonneg (quality_pos m₀ (m₀ + j)).le (sq_nonneg (eigenvalue γ m₀ (m₀ + j))), sq_nonneg y]

end

/-! ## The graphs -/

/-- The number of squarings. -/
def rounds (r : ℕ) : ℕ := 100 * 2 ^ r + (r + 2)

/-- After `m` rounds, a label has twice this many octal digits. -/
def digits (r m : ℕ) : ℕ := 2 ^ r + 18 * (min m (100 * 2 ^ r) + (2 ^ min (m - 100 * 2 ^ r) (r + 2) - 1))

/-- After `m` rounds, the labels are the points of a torus with this side. -/
def side (r m : ℕ) : ℕ := 8 ^ digits r m

instance (r m : ℕ) : NeZero (side r m) := inferInstanceAs (NeZero (8 ^ _))

/-- The length of the walks that form the expander of the round `m`. -/
def walkLength (r m : ℕ) : ℕ := 2 * (digits r (m + 1) - digits r m)

/-- The graph after `m` derandomized squarings. -/
def squared (G : SimpleGraph ℕ) (r : ℕ) : (m : ℕ) → (label vertex : ℕ) → ℕ
  | 0 => fun t => exchange G (side r 0) t
  | m + 1 => fun t v => squared G r m (secondLabel (side r m) (walkLength r m) t) (squared G r m (t % (side r m * side r m)) v)

variable {G : SimpleGraph ℕ} {r m s : ℕ}

theorem side_zero (r : ℕ) : side r 0 = 8 ^ 2 ^ r := by simp [side, digits]

theorem digits_succ (lt : m < rounds r) : digits r (m + 1) = digits r m + 18 * 2 ^ (m - 100 * 2 ^ r) := by
  unfold rounds at lt
  unfold digits
  generalize 100 * 2 ^ r = m₀ at lt ⊢
  rw [min_eq_left (a := m + 1 - m₀) (by omega), min_eq_left (a := m - m₀) (by omega)]
  obtain early | late := lt_or_ge m m₀
  · rw [Nat.sub_eq_zero_of_le early, Nat.sub_eq_zero_of_le early.le]
    omega
  · have := Nat.two_pow_pos (m - m₀)
    rw [Nat.sub_add_comm late]
    omega

theorem mixes_squared (K : G.ConnectedComponent) [Fintype K] (below : ∀ v ∈ K, v < side r 0) (le : m ≤ rounds r) :
    Mixes (Subtype.val : K → ℕ) (side r m * side r m) (squared G r m) (eigenvalue (1 / (4 * side r 0 ^ 7)) (100 * 2 ^ r) m) := by
  induction m with
  | zero => exact mixes_exchange K below
  | succ m ih =>
    have length : walkLength r m = 36 * 2 ^ (m - 100 * 2 ^ r) := by rw [walkLength, digits_succ le]; omega
    have labels : side r (m + 1) * side r (m + 1) = 8 ^ walkLength r m * (side r m * side r m) := by
      simp only [side, ← pow_add, length, digits_succ le]
      congr 1
      omega
    rw [labels]
    refine (ih (by omega)).derandomizedSquare ?_ (quality_le_one _ _)
    rw [length, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _

/-- In the end the eigenvalues are below one over the number of vertices. -/
theorem eigenvalue_rounds (r : ℕ) : |eigenvalue (1 / (4 * side r 0 ^ 7)) (100 * 2 ^ r) (rounds r)| * side r 0 < 1 := by
  rw [side_zero, Nat.cast_pow, Nat.cast_ofNat]
  have le_one : (1 / (4 * (8 ^ 2 ^ r) ^ 7) : ℝ) ≤ 1 :=
    (div_le_one (by positivity)).2 (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (one_le_pow₀ (by norm_num))))
  have enough : (1 : ℝ) ≤ (6 / 5) ^ (100 * 2 ^ r) * (1 / (4 * (8 ^ 2 ^ r) ^ 7)) := by
    rw [mul_one_div, one_le_div (by positivity), pow_mul, pow_right_comm]
    calc (4 * (8 ^ 7) ^ 2 ^ r : ℝ) ≤ 4 ^ 2 ^ r * (8 ^ 7) ^ 2 ^ r :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by positivity)) (by positivity)
      _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have small : ((1 / 2) ^ 2 ^ (r + 2) * 8 ^ 2 ^ r : ℝ) ≤ 1 := by
    rw [pow_add, pow_mul', ← mul_pow]
    exact pow_le_one₀ (by positivity) (by norm_num)
  rw [abs_of_nonneg (eigenvalue_nonneg le_one _), rounds]
  refine (mul_le_mul_of_nonneg_right (second_phase (by positivity) le_one enough (r + 2)) (by positivity)).trans_lt ?_
  rw [div_mul_eq_mul_div]
  exact (div_lt_one two_pos).2 (small.trans_lt one_lt_two)

/-- **Two vertices are connected if and only if they are adjacent after the squarings.** -/
theorem reachable_iff_squared (below : ∀ v, G.Reachable s v → v < side r 0) (v : ℕ) :
    G.Reachable s v ↔ ∃ t < side r (rounds r) * side r (rounds r), squared G r (rounds r) t s = v := by
  let K := G.connectedComponentMk s
  have mem {v : ℕ} : v ∈ K ↔ G.Reachable s v := SimpleGraph.ConnectedComponent.eq.trans G.reachable_comm
  simp only [← mem] at below ⊢
  have inj : Function.Injective fun v : K => (⟨v, below v v.2⟩ : Fin (side r 0)) := fun _ _ eq => Subtype.ext (Fin.mk.inj eq)
  have := Fintype.ofInjective _ inj
  obtain ⟨π, mixes, steps⟩ := mixes_squared K below le_rfl
  refine ⟨fun connected => ?_, fun ⟨t, lt, eq⟩ => (steps ⟨t, lt⟩ ⟨s, rfl⟩).trans eq ▸ (π _ _).2⟩
  have vertices : (Fintype.card K : ℝ) ≤ side r 0 := by simpa using Fintype.card_le_of_injective _ inj
  obtain ⟨t, edge⟩ := mixes.exists_edge (S := {⟨s, rfl⟩}) (T := {⟨v, connected⟩}) <| by
    rw [Finset.card_singleton, Finset.card_singleton, Nat.cast_one, mul_one, sq_lt_one_iff_abs_lt_one, abs_mul, Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_left vertices (abs_nonneg _)).trans_lt (eigenvalue_rounds r)
  simp only [Finset.mem_singleton, exists_eq_left] at edge
  exact ⟨t, t.2, (steps t ⟨s, rfl⟩).symm.trans (congrArg _ edge)⟩

end MonotoneMatching.Reingold
