import ThreeQueryLCC.FixedVectors.Compression
import ThreeQueryLCC.FixedVectors.Directions
import ThreeQueryLCC.FixedVectors.Subspaces

/-!
# Collecting the directions (Section 10.3)

Let `P` project onto the span of the directions found so far, and let `Q = 1 - P`. Each `x` falls into one of three
cases.

1. The fixed vector `f x` is near the span. Few `x` can do this.
2. The matrix `R x` maps some vector of the span well outside it. Then `(R x)ᵀ` is large in a new direction that many
   `x` share.
3. The matrix `Q (R x) Q` has closed loops. Then `R x` is large in a new direction that many `x` share.

No `R x` is large in more than a bounded number of orthogonal directions, so there are only that many rounds.

In Case 2 the paper chooses one vector of the span from a net. We treat the whole span at once.
-/

noncomputable section

namespace ThreeQueryLCC.FixedVectors

open Matrix Finset Real

/-- The hypotheses of Theorem 7.2, with a number `B` that is polynomially large in the parameters. -/
structure Setting (X m : Type) [Fintype m] [DecidableEq m] where
  R : X → Matrix m m ℝ
  f : X → m → ℝ
  s : ℕ
  (Λ γ L B : ℝ)
  one_le_s : 1 ≤ s
  one_le_Λ : 1 ≤ Λ
  γ_pos : 0 < γ
  γ_le_one : γ ≤ 1
  quadratic : IsQuadratic R L 1
  squares : ∀ x, (R x).frobeniusNorm ^ 2 ≤ s
  powers : ∀ x, ∀ j ≤ 44 * s, (R x ^ j).opNorm ≤ Λ
  fixed : ∀ x, R x *ᵥ f x = f x
  short : ∀ x, l2Norm (f x) ≤ 1
  separated : ∀ x y, x ≠ y → γ ≤ l2Norm (f x - f y)
  constant_le : directionConstant ≤ B
  poly_le : (32 * (44 * s * Λ) ^ 2 / γ) ^ 4 ≤ B

namespace Setting

variable {X m : Type} [Fintype m] [DecidableEq m] (σ : Setting X m) {P : Matrix m m ℝ} {S : Finset X} {N : ℝ}

/-- `B` exceeds each of the parameters. -/
theorem parameters_le : 44 ≤ σ.B ∧ 88 * σ.s ≤ σ.B ∧ 32 * (44 * σ.s * σ.Λ) ^ 2 ≤ σ.B ∧ 4 ≤ σ.B * σ.γ := by
  have s : (1 : ℝ) ≤ σ.s := by exact_mod_cast σ.one_le_s
  have J : (44 * σ.s : ℝ) ≤ 44 * σ.s * σ.Λ := le_mul_of_one_le_right (by positivity) σ.one_le_Λ
  have square : 44 * σ.s * σ.Λ ≤ (44 * σ.s * σ.Λ) ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
  have quotient := le_div_self (by positivity : 0 ≤ 32 * (44 * σ.s * σ.Λ) ^ 2) σ.γ_pos σ.γ_le_one
  have top := (le_self_pow₀ (by linarith) (by norm_num)).trans σ.poly_le
  have := (div_le_iff₀ σ.γ_pos).1 top
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Each case of a round loses at most a factor `exp cost`. -/
def cost : ℝ := σ.B ^ 33 * qubits m σ.L

variable [Nonempty m]

theorem pow_le_cost {k : ℕ} (hk : k ≤ 32) : 2 * σ.B ^ k ≤ σ.cost := by
  have big := σ.parameters_le.1
  have : 1 / 4 ≤ qubits m σ.L := by rw [qubits]; nlinarith [half_le_log_card (m := m), σ.quadratic.nonneg]
  calc 2 * σ.B ^ k ≤ σ.B * qubits m σ.L * σ.B ^ 32 :=
        mul_le_mul (by nlinarith) (pow_le_pow_right₀ (by linarith) hk) (by positivity) (by positivity)
    _ = _ := by rw [cost]; ring

/-- Case 1: few of the fixed vectors are near the span. -/
theorem card_near_le (hP : IsStarProjection P) (dimension : P.trace ≤ σ.B ^ 11)
    (near : ∀ x ∈ S, l2Norm ((1 - P) *ᵥ σ.f x) < σ.γ / 4) : #S ≤ exp σ.cost := by
  obtain ⟨big, -, -, gap⟩ := σ.parameters_le
  refine (card_le_of_near_subspace hP (t := σ.B ^ 7) (by positivity) ?_ σ.short σ.separated near).trans
    (exp_le_exp.2 ?_)
  · calc P.trace < σ.B ^ 12 := dimension.trans_lt (pow_lt_pow_right₀ (by linarith) (by norm_num))
      _ ≤ σ.B ^ 12 * (σ.B * σ.γ / 2) ^ 2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
      _ = _ := by ring
  · linarith [σ.pow_le_cost (k := 18) (by norm_num), mul_le_mul_of_nonneg_right dimension (by positivity : 0 ≤ σ.B ^ 7)]

/-- Case 2: the matrices that map some vector of the span well outside it. -/
theorem card_leaking_le (hP : IsStarProjection P) (dimension : P.trace ≤ σ.B ^ 11)
    (rare : RarelyLarge (fun x => (σ.R x)ᵀ * (1 - P)) S (1 / σ.B ^ 5) N) :
    #{x ∈ S | 1 / σ.B ≤ ((1 - P) * σ.R x * P).opNorm ^ 4} ≤ exp σ.cost * N := by
  obtain ⟨big, s_le, -⟩ := σ.parameters_le
  have symmetric {P : Matrix m m ℝ} (hP : IsStarProjection P) : Pᵀ = P := hP.conjTranspose_eq
  refine card_le_of_large_on_subspace σ.constant_le (by linarith) (σ.quadratic.const_mul hP.one_sub.opNorm_le_one)
    hP.opNorm_le_one (hP.frobeniusNorm_sq.trans_le dimension) (fun x => ?_) (fun x hx => (mem_filter.1 hx).2) ?_
  · linarith [frobeniusNorm_corner_le hP.one_sub hP (σ.R x), σ.squares x]
  · simpa only [transpose_mul, symmetric hP, symmetric hP.one_sub] using rare.project (filter_subset _ _) hP

/-- The compression of `R x` to the range of `Q` has bounded powers and closed loops of length `2 a`. -/
def HasLoops (Q : Matrix m m ℝ) (a : ℕ) (x : X) : Prop :=
  (∀ j ≤ a, ((Q * σ.R x * Q) ^ j).opNorm ≤ 2 * σ.Λ) ∧ 1 / σ.B ≤ |((Q * σ.R x * Q) ^ (2 * a)).trace|

open Classical in
/-- Case 3: the matrices that have closed loops outside the span. -/
theorem card_loops_le (hP : IsStarProjection P) (rare : RarelyLarge (fun x => σ.R x * (1 - P)) S (1 / σ.B ^ 5) N)
    {a : ℕ} (ha : a ∈ Icc 2 (22 * σ.s)) : #{x ∈ S | σ.HasLoops (1 - P) a x} ≤ exp σ.cost * N := by
  obtain ⟨big, s_le, poly, -⟩ := σ.parameters_le
  have hΛ := σ.one_le_Λ
  have hQ := hP.one_sub
  have : (2 * a * (2 * σ.Λ)) ^ 2 ≤ (2 * (22 * σ.s) * (2 * σ.Λ)) ^ 2 := by gcongr; exact_mod_cast (mem_Icc.1 ha).2
  refine card_le_of_closed_loops (Λ := 2 * σ.Λ) σ.constant_le (mem_Icc.1 ha).1 (by linarith) (by linarith)
    ((σ.quadratic.const_mul hQ.opNorm_le_one).mul_const hQ.opNorm_le_one) (fun x => ?_)
    (fun x hx => (mem_filter.1 hx).2.1) (fun x hx => (mem_filter.1 hx).2.2) ?_
  · linarith [frobeniusNorm_corner_le hQ hQ (σ.R x), σ.squares x]
  · simpa only [mul_assoc] using rare.project (filter_subset _ _) hQ

omit [Nonempty m] in
/-- By Lemma 10.3, the three cases are exhaustive. -/
theorem trichotomy (hP : IsStarProjection P) (x : X) :
    l2Norm ((1 - P) *ᵥ σ.f x) < σ.γ / 4 ∨ 1 / σ.B ≤ ((1 - P) * σ.R x * P).opNorm ^ 4 ∨
      ∃ a ∈ Icc 2 (22 * σ.s), σ.HasLoops (1 - P) a x := by
  obtain ⟨big, s_le, -⟩ := σ.parameters_le
  have := σ.one_le_s; have := σ.one_le_Λ; have := σ.γ_pos
  refine (lt_or_ge _ _).imp_right fun far => ?_
  obtain leak | tight := le_or_gt (σ.γ / (32 * (44 * σ.s * σ.Λ) ^ 2)) ((1 - P) * σ.R x * P).opNorm
  · refine .inl ((one_div_le_one_div_of_le (by positivity) σ.poly_le).trans ?_)
    rw [← _root_.one_div_pow, one_div_div]
    gcongr
  rw [lt_div_iff₀ (by positivity)] at tight
  obtain ⟨powers, a, lower, upper, large⟩ := compression σ.one_le_s rfl σ.one_le_Λ (σ.squares x) (σ.powers x)
    (σ.fixed x) (σ.short x) hP.one_sub (by rw [sub_sub_cancel]; push_cast; linarith)
  exact .inr ⟨a, mem_Icc.2 ⟨lower, by omega⟩, fun j hj => powers j (by omega),
    large.trans' (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))⟩

/-- One round. If no new direction serves more than `N` elements of `S`, then `S` is not much larger than `N`. -/
theorem round (hP : IsStarProjection P) (dimension : P.trace ≤ σ.B ^ 11) (hN : 1 ≤ N)
    (forward : RarelyLarge (fun x => σ.R x * (1 - P)) S (1 / σ.B ^ 5) N)
    (backward : RarelyLarge (fun x => (σ.R x)ᵀ * (1 - P)) S (1 / σ.B ^ 5) N) : #S ≤ exp (2 * σ.cost) * N := by
  classical
  have cover : #S ≤ #{x ∈ S | l2Norm ((1 - P) *ᵥ σ.f x) < σ.γ / 4} +
      (#{x ∈ S | 1 / σ.B ≤ ((1 - P) * σ.R x * P).opNorm ^ 4} +
        ∑ a ∈ Icc 2 (22 * σ.s), #{x ∈ S | σ.HasLoops (1 - P) a x}) := by
    refine (card_le_card fun x hx => ?_).trans <| (card_union_le _ _).trans <| Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)) _
    simpa only [mem_union, mem_biUnion, mem_filter, hx, true_and] using σ.trichotomy hP x
  have cases : (2 + #(Icc 2 (22 * σ.s)) : ℝ) ≤ exp σ.cost := by
    have : (#(Icc 2 (22 * σ.s)) : ℝ) ≤ 22 * σ.s := by exact_mod_cast (Nat.card_Icc _ _).trans_le (by omega)
    linarith [add_one_le_exp σ.cost, σ.pow_le_cost (k := 1) (by norm_num), σ.parameters_le.1, σ.parameters_le.2.1]
  calc (#S : ℝ) ≤ exp σ.cost * N + (exp σ.cost * N + ∑ _ ∈ Icc 2 (22 * σ.s), exp σ.cost * N) := by
        refine (Nat.cast_le.2 cover).trans ?_
        simp only [Nat.cast_add, Nat.cast_sum]
        exact add_le_add
          ((σ.card_near_le hP dimension fun _ hx => (mem_filter.1 hx).2).trans
            (le_mul_of_one_le_right (exp_pos _).le hN))
          (add_le_add (σ.card_leaking_le hP dimension backward) (sum_le_sum fun _ => σ.card_loops_le hP forward))
    _ = (2 + #(Icc 2 (22 * σ.s))) * exp σ.cost * N := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by rw [two_mul σ.cost, exp_add]; gcongr

/-- All the rounds. The span cannot reach a dimension above `B ^ 11`, so at most `n` rounds remain. -/
theorem rounds (n : ℕ) (hP : IsStarProjection P) (remaining : σ.B ^ 11 < P.trace + n)
    (large : ∀ x ∈ S, IsLargeOn (1 / σ.B ^ 5) (σ.R x) P) : #S ≤ exp (2 * σ.cost) ^ n := by
  obtain ⟨big, s_le, -⟩ := σ.parameters_le
  have β_pos : 0 < 1 / σ.B ^ 5 := by positivity
  have one_le (n : ℕ) : 1 ≤ exp (2 * σ.cost) ^ n :=
    one_le_pow₀ (one_le_exp (by linarith [σ.pow_le_cost (k := 1) (by norm_num)]))
  induction n using Nat.strong_induction_on generalizing P S with | _ n ih => ?_
  obtain rfl | ⟨x, hx⟩ := S.eq_empty_or_nonempty
  · exact (one_le n).trans' (by simp)
  have dimension : P.trace ≤ σ.B ^ 11 :=
    calc P.trace = σ.B ^ 10 * ((1 / σ.B ^ 5) ^ 2 * P.trace) := by field_simp
      _ ≤ σ.B ^ 10 * σ.B := by gcongr; linarith [(large x hx).dimension_le hP, σ.squares x]
      _ = _ := by ring
  obtain _ | n := n
  · exact absurd dimension (by simpa using remaining)
  -- The elements that a new direction serves go on to the next round.
  have rare (A : X → Matrix m m ℝ) (hA : ∀ x, A x = σ.R x ∨ A x = (σ.R x)ᵀ) :
      RarelyLarge (fun x => A x * (1 - P)) S (1 / σ.B ^ 5) (exp (2 * σ.cost) ^ n) := fun w hw => by
    by_cases new : (1 - P) *ᵥ w = 0
    · simp only [← mulVec_mulVec, new, mulVec_zero, l2Norm_zero, β_pos.not_ge]
      exact (one_le n).trans' (by simp)
    obtain ⟨P', hP', higher, gain⟩ := exists_larger_projection hP hw new
    refine ih n n.lt_succ_self hP' (by push_cast at remaining; linarith) fun y hy => ?_
    obtain ⟨hy, serves⟩ := mem_filter.1 hy
    have before := large y hy
    replace serves : (1 / σ.B ^ 5) ^ 2 ≤ l2Norm ((A y * (1 - P)) *ᵥ w) ^ 2 := by gcongr
    rw [IsLargeOn] at before ⊢
    rw [higher]
    obtain same | same := hA y <;> rw [same] at serves <;>
      linarith [gain (σ.R y), gain (σ.R y)ᵀ, sq_nonneg (l2Norm ((σ.R y * (1 - P)) *ᵥ w)),
        sq_nonneg (l2Norm (((σ.R y)ᵀ * (1 - P)) *ᵥ w))]
  rw [pow_succ']
  exact σ.round hP dimension (one_le n) (rare _ fun _ => .inl rfl) (rare _ fun _ => .inr rfl)

/-- Theorem 7.2 in terms of `B`. We start with all the elements and no directions. -/
theorem log_card_le [Fintype X] : log (Fintype.card X) ≤ σ.B ^ 45 * qubits m σ.L := by
  have big := σ.parameters_le.1
  have cost_pos : 0 < σ.cost := by linarith [σ.pow_le_cost (k := 1) (by norm_num)]
  have count := σ.rounds (P := 0) (S := univ) (⌊σ.B ^ 11⌋₊ + 1) (.zero _)
    (by simpa using Nat.lt_floor_add_one _) fun x _ => by simp [IsLargeOn]
  rw [← exp_nat_mul, card_univ] at count
  have few : 2 * ((⌊σ.B ^ 11⌋₊ + 1 : ℕ) : ℝ) ≤ σ.B ^ 12 := by
    have one : 1 ≤ σ.B ^ 11 := one_le_pow₀ (by linarith)
    push_cast
    linarith [Nat.floor_le (zero_le_one.trans one), mul_le_mul_of_nonneg_left big (zero_le_one.trans one)]
  calc _ ≤ (⌊σ.B ^ 11⌋₊ + 1 : ℕ) * (2 * σ.cost) := by
        obtain empty | pos := (Fintype.card X).eq_zero_or_pos
        · rw [empty, Nat.cast_zero, log_zero]; positivity
        · exact (log_le_iff_le_exp (by positivity)).2 count
    _ ≤ σ.B ^ 12 * σ.cost := by linarith [mul_le_mul_of_nonneg_right few cost_pos.le]
    _ = _ := by rw [cost]; ring

end Setting

end ThreeQueryLCC.FixedVectors
