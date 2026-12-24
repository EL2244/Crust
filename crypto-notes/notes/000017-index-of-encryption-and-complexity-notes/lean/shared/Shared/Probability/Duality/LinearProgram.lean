import Shared.Probability.Duality.Farkas

/-!
# Linear programming duality

Over any ordered field, so that a program with rational data has rational optimal solutions. The minimax theorem for
matrix games follows.
-/

open Finset Matrix

variable {K m n : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype m] [Fintype n]

/-- Weak duality. -/
theorem lp_weak_duality {A : Matrix m n K} {b y : m → K} {c x : n → K} (hx : 0 ≤ x) (hb : A *ᵥ x ≤ b) (hy : 0 ≤ y)
    (hc : c ≤ y ᵥ* A) : c ⬝ᵥ x ≤ y ⬝ᵥ b := by
  refine (dotProduct_le_dotProduct_of_nonneg_right hc hx).trans ?_
  rw [← dotProduct_mulVec]
  exact dotProduct_le_dotProduct_of_nonneg_left hb hy

/-- Strong duality: if `max c·x, A x ≤ b, x ≥ 0` and `min y·b, y A ≥ c, y ≥ 0` are both feasible, then they have
solutions of equal value. These are optimal by `lp_weak_duality`. -/
theorem lp_strong_duality (A : Matrix m n K) (b : m → K) (c : n → K) (primal : ∃ x, 0 ≤ x ∧ A *ᵥ x ≤ b)
    (dual : ∃ y, 0 ≤ y ∧ c ≤ y ᵥ* A) :
    ∃ x y, 0 ≤ x ∧ A *ᵥ x ≤ b ∧ 0 ≤ y ∧ c ≤ y ᵥ* A ∧ c ⬝ᵥ x = y ⬝ᵥ b := by
  -- one system in `(x, y)` says that both are feasible and that `y·b ≤ c·x`
  rcases farkas_le_nonneg (Matrix.of fun o : Option (m ⊕ n) => o.elim (Sum.elim (-c) b)
      (Sum.elim (fun i => Sum.elim (A i) 0) fun j => Sum.elim 0 fun i => -A i j))
      (fun o => o.elim 0 (Sum.elim b (-c))) with ⟨z, hz, le⟩ | ⟨w, hw, le, lt⟩
  · have hx : 0 ≤ fun j => z (.inl j) := fun j => hz _
    have hy : 0 ≤ fun i => z (.inr i) := fun i => hz _
    have hb : (A *ᵥ fun j => z (.inl j)) ≤ b := fun i => by
      simpa [mulVec, dotProduct, Fintype.sum_sum_type] using le (some (.inl i))
    have hc : c ≤ (fun i => z (.inr i)) ᵥ* A := fun j => by
      simpa [mulVec, vecMul, dotProduct, Fintype.sum_sum_type, mul_comm] using le (some (.inr j))
    refine ⟨_, _, hx, hb, hy, hc, (lp_weak_duality hx hb hy hc).antisymm ?_⟩
    simpa [mulVec, dotProduct, Fintype.sum_sum_type, mul_comm] using le none
  · exfalso
    obtain ⟨u, hu⟩ : ∃ u : m → K, ∀ i, w (some (.inl i)) = u i := ⟨_, fun _ => rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : n → K, ∀ j, w (some (.inr j)) = v j := ⟨_, fun _ => rfl⟩
    have u0 : 0 ≤ u := fun i => hu i ▸ hw (some (.inl i))
    have v0 : 0 ≤ v := fun j => hv j ▸ hw (some (.inr j))
    have hc : w none • c ≤ u ᵥ* A := fun j => by
      simpa [vecMul, dotProduct, Fintype.sum_option, Fintype.sum_sum_type, hu] using le (.inl j)
    have hb : A *ᵥ v ≤ w none • b := fun i => by
      simpa [vecMul, mulVec, dotProduct, Fintype.sum_option, Fintype.sum_sum_type, hv, mul_comm] using le (.inr i)
    have gap : u ⬝ᵥ b < c ⬝ᵥ v := by
      simpa [dotProduct, Fintype.sum_option, Fintype.sum_sum_type, hu, hv, mul_comm] using lt
    rcases (show 0 ≤ w none from hw none).eq_or_lt with h0 | pos
    · rw [← h0, zero_smul] at hb hc
      obtain ⟨x, hx, hxb⟩ := primal
      obtain ⟨y, hy, hyc⟩ := dual
      have h1 := lp_weak_duality hx hxb u0 hc
      have h2 := lp_weak_duality v0 hb hy hyc
      rw [zero_dotProduct] at h1
      rw [dotProduct_zero] at h2
      exact gap.not_ge (h2.trans h1)
    · have := lp_weak_duality v0 hb u0 hc
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
      exact gap.not_ge (le_of_mul_le_mul_left this pos)

/-- Strong duality for a program that is feasible and bounded. -/
theorem lp_strong_duality_of_bounded (A : Matrix m n K) (b : m → K) (c : n → K) (primal : ∃ x, 0 ≤ x ∧ A *ᵥ x ≤ b)
    (bounded : ∃ d, ∀ x, 0 ≤ x → A *ᵥ x ≤ b → c ⬝ᵥ x ≤ d) :
    ∃ x y, 0 ≤ x ∧ A *ᵥ x ≤ b ∧ 0 ≤ y ∧ c ≤ y ᵥ* A ∧ c ⬝ᵥ x = y ⬝ᵥ b := by
  obtain ⟨d, hd⟩ := bounded
  obtain ⟨y, hy, hc, -⟩ := farkas_implied_nonneg A b c d primal hd
  exact lp_strong_duality A b c primal ⟨y, hy, hc⟩

/-- Strong duality for variables of either sign: `max c·x, A x ≤ b` against `min y·b, y A = c, y ≥ 0`. -/
theorem lp_strong_duality_free (A : Matrix m n K) (b : m → K) (c : n → K) (primal : ∃ x, A *ᵥ x ≤ b)
    (bounded : ∃ d, ∀ x, A *ᵥ x ≤ b → c ⬝ᵥ x ≤ d) : ∃ x y, A *ᵥ x ≤ b ∧ 0 ≤ y ∧ y ᵥ* A = c ∧ c ⬝ᵥ x = y ⬝ᵥ b := by
  have diff (v : n → K) (z : n ⊕ n → K) : Sum.elim v (-v) ⬝ᵥ z = v ⬝ᵥ fun j => z (.inl j) - z (.inr j) := by
    simp [dotProduct, Fintype.sum_sum_type, mul_sub, ← sub_eq_add_neg]
  have rows (z : n ⊕ n → K) : (Matrix.of fun i => Sum.elim (A i) (-A i)) *ᵥ z = A *ᵥ fun j => z (.inl j) - z (.inr j) :=
    funext fun i => diff (A i) z
  obtain ⟨x, hx⟩ := primal
  obtain ⟨d, hd⟩ := bounded
  obtain ⟨z, y, -, hb, hy, hc, e⟩ := lp_strong_duality_of_bounded (Matrix.of fun i => Sum.elim (A i) (-A i)) b
    (Sum.elim c (-c))
    ⟨Sum.elim (fun j => |x j|) fun j => |x j| - x j,
      Sum.forall.2 ⟨fun j => abs_nonneg (x j), fun j => sub_nonneg.2 (le_abs_self (x j))⟩, by rw [rows]; simpa using hx⟩
    ⟨d, fun z _ hz => by rw [diff]; exact hd _ (rows z ▸ hz)⟩
  refine ⟨_, y, rows z ▸ hb, hy, funext fun j => le_antisymm ?_ (hc (.inl j)), diff c z ▸ e⟩
  simpa [vecMul, dotProduct] using hc (.inr j)

/-- Von Neumann's minimax theorem: a matrix game has a value `v` and optimal mixed strategies `p` and `q`, over any
ordered field that contains the payoffs. -/
theorem matrix_game_value [Nonempty m] [Nonempty n] (A : m → n → K) : ∃ (v : K) (p : m → K) (q : n → K),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1 ∧
      (∀ j, ∑ i, p i * A i j ≤ v) ∧ ∀ i, v ≤ ∑ j, q j * A i j := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ i j, 1 ≤ M - A i j := by
    obtain ⟨k, hk⟩ := Finite.exists_max fun k : m × n => A k.1 k.2
    exact ⟨A k.1 k.2 + 1, fun i j => by linarith [show A i j ≤ A k.1 k.2 from hk (i, j)]⟩
  obtain ⟨x, y, hx, hb, hy, hc, e⟩ := lp_strong_duality (Matrix.of fun i j => M - A i j) 1 1
    ⟨0, le_rfl, fun i => by simp⟩ ⟨1, fun _ => zero_le_one, fun j => by
      change (1 : K) ≤ ∑ i, 1 * (M - A i j)
      simp only [one_mul]
      exact (hM (Classical.arbitrary m) j).trans
        (single_le_sum (f := fun i => M - A i j) (fun i _ => zero_le_one.trans (hM i j)) (mem_univ _))⟩
  replace e : ∑ j, x j = ∑ i, y i := by simpa [dotProduct] using e
  replace hc (j) : 1 ≤ (∑ i, y i) * M - ∑ i, y i * A i j := by
    rw [sum_mul, ← sum_sub_distrib]
    simp only [← mul_sub]
    exact hc j
  replace hb (i) : (∑ i, y i) * M - ∑ j, x j * A i j ≤ 1 := by
    rw [← e, sum_mul, ← sum_sub_distrib]
    simp only [← mul_sub]
    exact (dotProduct_comm _ _).trans_le (hb i)
  have pos : 0 < ∑ i, y i := (sum_nonneg fun i _ => hy i).lt_of_ne fun h => by
    have zero (i) : y i = 0 := (sum_eq_zero_iff_of_nonneg fun i _ => hy i).1 h.symm i (mem_univ i)
    have := hc (Classical.arbitrary n)
    simp only [zero, zero_mul, sum_const_zero, sub_zero] at this
    exact zero_lt_one.not_ge this
  refine ⟨((∑ i, y i) * M - 1) / ∑ i, y i, fun i => y i / ∑ i, y i, fun j => x j / ∑ i, y i,
    fun i => div_nonneg (hy i) pos.le, by rw [← sum_div, div_self pos.ne'],
    fun j => div_nonneg (hx j) pos.le, by rw [← sum_div, e, div_self pos.ne'], fun j => ?_, fun i => ?_⟩
  all_goals simp only [div_mul_eq_mul_div, ← sum_div]
  · exact div_le_div_of_nonneg_right (by linarith [hc j]) pos.le
  · exact div_le_div_of_nonneg_right (by linarith [hb i]) pos.le
