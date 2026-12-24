import Proof.Sharp.PairsMap

/-! # The fourth-root map: collisions of the second point -/
namespace HashToGroup.Proof
open NistP Finset Stepanov
open Polynomial hiding C
open scoped Classical

variable {C : Curve}

namespace ConstsFourth
variable (k : ConstsFourth C)

/-- The root of s or of -s that ROOT returns. -/
noncomputable def zOf (s : C.F) : C.F := (nested s (k.q s)).1

theorem isSquare_zOf_mul {s : C.F} (hs : s ≠ 0) : IsSquare (k.zOf s * k.q s) := by
  obtain ⟨-, h, -⟩ := nested_spec k.p_mod hs (k.q_ne_zero s)
  exact ⟨(nested s (k.q s)).2 * k.q s, by rw [zOf, ← h]; ring⟩

theorem zOf_ne_zero {s : C.F} (hs : s ≠ 0) : k.zOf s ≠ 0 :=
  let ⟨_, _, h, _⟩ := k.second_data hs false; h

theorem card_zOf_le (e : Bool) (S : C.F → Prop) :
    #{s | (s ≠ 0 ∧ (IsSquare s ↔ e = true)) ∧ S (k.zOf s)} ≤ #{z | S z} := by
  refine card_le_card_of_injOn k.zOf (fun s hs => ?_) fun s hs s' hs' h => ?_
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
    exact hs.2
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs hs'
    exact k.s_eq hs.1.1 hs'.1.1 hs.1.2 hs'.1.2 h

/-- The coins of a finite point have distinct roots z. -/
theorem bCount_le_card (e : Bool) {Q : C.Point} (hQ : Q ≠ 0) (T : Finset C.F)
    (h : ∀ s b, s ≠ 0 → (IsSquare s ↔ e = true) → k.secondPt s b = Q → k.zOf s ∈ T) :
    k.bCount e Q ≤ #T := by
  refine card_le_card_of_injOn (fun c => k.zOf c.1) (fun c hc => ?_) ?_
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc
    exact h _ _ hc.1 hc.2.1 hc.2.2
  · rintro ⟨s, b⟩ hc ⟨s', b'⟩ hc' h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc hc' h
    obtain rfl := k.s_eq hc.1 hc'.1 hc.2.1 hc'.2.1 h
    have := k.secondPt_true s
    cases b <;> cases b'
    · rfl
    · exact absurd (eq_zero_of_eq_neg (by rw [hc.2.2, hc'.2.2] at this; exact this)) hQ
    · exact absurd (eq_zero_of_eq_neg (by rw [hc.2.2, hc'.2.2] at this; exact this)) hQ
    · rfl

/-- The number of colliding pairs of coins, from a bound m + w s on the number of coins that give
the same point as a coin with first part s. -/
theorem sum_sq_bCount_le (e : Bool) (m : ℕ) (w : C.F → ℕ)
    (h : ∀ s b, s ≠ 0 → (IsSquare s ↔ e = true) → k.bCount e (k.secondPt s b) ≤ m + w s) :
    ∑ Q, k.bCount e Q ^ 2 ≤ m * (C.p - 1) + 2 * ∑ s with s ≠ 0 ∧ (IsSquare s ↔ e = true), w s := by
  set S : Finset C.F := {s | s ≠ 0 ∧ (IsSquare s ↔ e = true)} with hS
  have e1 : ∑ Q, k.bCount e Q ^ 2 = ∑ c ∈ S ×ˢ univ, k.bCount e (k.secondPt c.1 c.2) := by
    rw [← sum_fiberwise_of_maps_to (t := univ) (g := fun c : C.F × Bool => k.secondPt c.1 c.2)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun Q _ => ?_
    rw [sum_congr rfl (g := fun _ => k.bCount e Q) fun c hc => by rw [(mem_filter.1 hc).2],
      sum_const, smul_eq_mul, sq]
    congr 1
    unfold bCount
    congr 1
    ext c
    simp [hS, and_assoc]
  have e2 : ∑ c ∈ S ×ˢ univ, k.bCount e (k.secondPt c.1 c.2) ≤ ∑ c ∈ S ×ˢ (univ : Finset Bool), (m + w c.1) :=
    sum_le_sum fun c hc => by
      have := (mem_filter.1 (mem_product.1 hc).1).2
      exact h _ _ this.1 this.2
  rw [e1, ← card_sq_class e]
  refine e2.trans (le_of_eq ?_)
  rw [sum_product]
  simp only [sum_const, card_univ, Fintype.card_bool, smul_eq_mul, ← mul_sum, sum_add_distrib]
  ring

/-! ## The branch where s is a square -/

private theorem abscissa_true {s : C.F} (hs : s ≠ 0) (hq : IsSquare s) (b : Bool) :
    (k.secondPt s b = 0 → 1 + k.zOf s = 0) ∧ (k.secondPt s b ≠ 0 →
      xOf (k.secondPt s b) * k.Binv * (k.zOf s * (1 + k.zOf s) ^ 2)
        = k.zOf s ^ 4 + 14 * k.zOf s ^ 2 + 1) := by
  obtain ⟨r, hr, hz, hz2, hR⟩ := k.second_data hs b
  unfold zOf
  generalize (nested s (k.q s)).1 = z at *
  simp only [Reps, second, hq, ite_true] at hz2 hR
  rcases hR with ⟨h, -, -, hZ⟩ | ⟨x, y, h, hZ, hX, -⟩
  · refine ⟨fun _ => ?_, fun h' => absurd h h'⟩
    by_contra h1
    have h1 : (1 + z) * 1 ≠ 0 := by rwa [mul_one]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero k.Binv_ne_zero hz) (pow_ne_zero 2 h1)) (mul_ne_zero hr h1) hZ
  · refine ⟨fun h' => absurd h' h.ne_zero, fun _ => ?_⟩
    rw [(IsAff.xOf_eq h).1]
    rw [← hz2] at hX
    apply mul_right_cancel₀ (right_ne_zero_of_mul hZ)
    linear_combination -hX

/-- If q(s) is a square, so is z, and only z and 1/z give the abscissa of the point. -/
theorem bCount_true_le_two {s : C.F} (hs : s ≠ 0) (hq : IsSquare s) (h : IsSquare (k.q s)) (b : Bool) :
    k.bCount true (k.secondPt s b) ≤ 2 := by
  have hz := k.zOf_ne_zero hs
  have hsq : ¬IsSquare (-k.zOf s) := fun h' => (isSquare_neg_iff hz).1 h' (by
    have := (k.isSquare_zOf_mul hs).div h
    rwa [mul_div_cancel_right₀ _ (k.q_ne_zero s)] at this)
  obtain ⟨h0, h1⟩ := k.abscissa_true hs hq b
  have hQ : k.secondPt s b ≠ 0 := fun e => hsq ⟨1, by linear_combination -h0 e⟩
  refine (k.bCount_le_card true hQ {k.zOf s, (k.zOf s)⁻¹} fun s' b' hs' hq' e => ?_).trans card_le_two
  have h2 := (k.abscissa_true hs' (hq'.2 rfl) b').2 (e ▸ hQ)
  have h1 := h1 hQ
  rw [e] at h2
  generalize xOf (k.secondPt s b) * k.Binv = c at h1 h2
  generalize k.zOf s = z at *
  generalize k.zOf s' = z' at *
  by_contra hn
  simp only [mem_insert, mem_singleton, not_or] at hn
  have hR : (1 + z') ^ 2 * (1 - z) ^ 2 + 4 * z * (1 - z') ^ 2 = 0 := by
    have hi : z * z' - 1 ≠ 0 := fun e => hn.2 (eq_inv_of_mul_eq_one_right (sub_eq_zero.1 e))
    apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.2 hn.1) hi)
    linear_combination z' * (1 + z') ^ 2 * h1 - z * (1 + z) ^ 2 * h2
  have two := C.two_ne_zero'
  by_cases h1 : 1 - z' = 0
  · have e1 : z' = 1 := by linear_combination -h1
    subst e1
    have : (2 * (1 - z)) ^ 2 = 0 := by linear_combination hR
    exact hn.1 (sub_eq_zero.1 ((mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)).resolve_left two))
  · exact hsq ⟨(1 + z') * (1 - z) / (2 * (1 - z')), by field_simp; linear_combination -hR⟩

/-- The square branch has at most 3 p + O(sqrt p) colliding pairs of coins. -/
theorem collide_true : ∑ Q, (k.bCount true Q : ℝ) ^ 2 ≤ 3 * C.p + 102 * √(C.p : ℝ) := by
  have h := k.sum_sq_bCount_le true 2 (fun s => if ¬IsSquare (k.q s) then 2 else 0) fun s b hs hq => by
    split_ifs with h
    · exact k.bCount_true_le_two hs (hq.2 rfl) h b
    · exact k.bCount_le true _
  have hB := neg_ne_zero.2 k.B_ne_zero
  have hc := card_sq_sq_le p_ne_two (f := X) (g := Polynomial.C (-k.B) * k.qMonic) (d := 1) (e := 6)
    (by simpa using not_isConstSq_X_mul (g := (1 : C.F[X])) (by simp))
    (not_isConstSq_C_mul hB k.not_isConstSq_qMonic)
    (not_isConstSq_X_mul (by simpa [qMonic] using hB)) natDegree_X_le
    ((natDegree_C_mul_le _ _).trans k.natDegree_qMonic.le)
  rw [← sum_filter, sum_const, filter_filter, smul_eq_mul] at h
  have hs : #{s | (s ≠ 0 ∧ (IsSquare s ↔ true = true)) ∧ ¬IsSquare (k.q s)}
      ≤ #{x | quadraticChar C.F (X.eval x) = 1 ∧
        quadraticChar C.F ((Polynomial.C (-k.B) * k.qMonic).eval x) = 1} := by
    refine card_le_card fun s hs => ?_
    simp only [mem_filter, mem_univ, true_and, iff_true] at hs ⊢
    rw [eval_X, eval_C_mul, neg_mul, k.eval_qMonic, quadraticChar_one_iff_isSquare hs.1.1,
      quadraticChar_one_iff_isSquare (neg_ne_zero.2 (k.q_ne_zero s)), isSquare_neg_iff (k.q_ne_zero s)]
    exact ⟨hs.1.2, hs.2⟩
  have h' := (Nat.cast_le (α := ℝ)).2 h
  have hs' := (Nat.cast_le (α := ℝ)).2 hs
  push_cast [Nat.cast_sub C.p_prime.one_le] at h' hc
  linarith

/-! ## The branch where s is not a square -/

private theorem abscissa_false {s : C.F} (hs : s ≠ 0) (hq : ¬IsSquare s) (b : Bool) :
    (k.secondPt s b = 0 → (1 - k.zOf s) * (k.zOf s ^ 2 + 4 * k.zOf s + 1) = 0) ∧
      (k.secondPt s b ≠ 0 →
        k.quartic (2 * xOf (k.secondPt s b) * k.Binv) (k.zOf s + (k.zOf s)⁻¹ + 4) = 0) := by
  obtain ⟨r, hr, hz, hz2, hR⟩ := k.second_data hs b
  have h2 : k.sqrt2 ≠ 0 := fun h => C.two_ne_zero' (by rw [← k.sqrt2_sq, h]; ring)
  unfold zOf
  generalize (nested s (k.q s)).1 = z at *
  simp only [Reps, second, hq, ite_false] at hz2 hR
  obtain rfl : s = -z ^ 2 := by linear_combination hz2
  rcases hR with ⟨h, -, -, hZ⟩ | ⟨x, y, h, hZ, hX, -⟩
  · refine ⟨fun _ => ?_, fun h' => absurd h h'⟩
    by_contra h1
    have h1 : k.sqrt2 * (1 - z) * (1 - -z ^ 2 + 4 * z) ≠ 0 := fun e =>
      mul_ne_zero h2 h1 (by linear_combination e)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero k.Binv_ne_zero hz) (pow_ne_zero 2 h1)) (mul_ne_zero hr h1) hZ
  · refine ⟨fun h' => absurd h' h.ne_zero, fun _ => ?_⟩
    rw [(IsAff.xOf_eq h).1]
    have e : ((1 + z ^ 2) ^ 2 - 16 * z ^ 2) * (1 + z ^ 2 + 4 * z) ^ 2 - k.K * z ^ 2 * (1 + z ^ 2) ^ 2
        - 2 * x * k.Binv * z * ((1 - z) * (1 + z ^ 2 + 4 * z)) ^ 2 = 0 := by
      apply mul_right_cancel₀ (right_ne_zero_of_mul hZ)
      linear_combination hX + x * k.Binv * z * ((1 - z) * (1 + z ^ 2 + 4 * z)) ^ 2
        * (r * (k.sqrt2 * (1 - z) * (1 - -z ^ 2 + 4 * z))) * k.sqrt2_sq
    unfold quartic
    field_simp
    linear_combination e

private theorem card_add_inv_le (y : C.F) : #{z : C.F | z ≠ 0 ∧ z + z⁻¹ + 4 = y} ≤ 2 := by
  refine (card_le_card fun z hz => ?_).trans (card_eval_eq_zero_le
    (f := X ^ 2 - Polynomial.C (y - 4) * X + 1) (by compute_degree) fun e => by simpa using congrArg (eval 0) e)
  obtain ⟨h0, rfl⟩ := (mem_filter.1 hz).2
  simp only [mem_filter, mem_univ, true_and, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one]
  field_simp
  ring

/-- A finite point has at most two coins for y = z + 1/z + 4 and for each y' that pairs with it. -/
theorem bCount_false_le {s : C.F} (hs : s ≠ 0) (hq : ¬IsSquare s) (b : Bool) (hQ : k.secondPt s b ≠ 0) :
    k.bCount false (k.secondPt s b) ≤ 2 + 2 * #{y' | k.IsPair (k.zOf s + (k.zOf s)⁻¹ + 4) y'} := by
  set y := k.zOf s + (k.zOf s)⁻¹ + 4 with hy
  have sq {z : C.F} (h : z ≠ 0) : IsSquare ((z + z⁻¹ + 4 - 6) * (z + z⁻¹ + 4 - 2)) :=
    ⟨z - z⁻¹, by field_simp; ring⟩
  refine (k.bCount_le_card false hQ {z | z ≠ 0 ∧ z + z⁻¹ + 4 ∈ insert y ({y' | k.IsPair y y'} : Finset _)}
    fun s' b' hs' hq' e => ?_).trans ((card_le_mul_card_image_of_maps_to (f := fun z => z + z⁻¹ + 4)
      (fun z hz => (mem_filter.1 hz).2.2) 2 fun t _ => ?_).trans ?_)
  · have h := (k.abscissa_false hs' (by simpa using hq') b').2 (e ▸ hQ)
    rw [e] at h
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    refine ⟨k.zOf_ne_zero hs', or_iff_not_imp_left.2 fun hne => ⟨Ne.symm hne, sq (k.zOf_ne_zero hs),
      sq (k.zOf_ne_zero hs'), _, (k.abscissa_false hs hq b).2 hQ, h, 4 * k.Binv * yOf (k.secondPt s b), ?_⟩⟩
    have hP : yOf (k.secondPt s b) ^ 2 = g C (xOf (k.secondPt s b)) := (isAff_xOf_yOf hQ).eqn
    rw [g, ← k.B_eq] at hP
    rw [k.K_eq]
    linear_combination -16 * k.Binv ^ 2 * hP
      + 16 * k.Binv ^ 2 * (xOf (k.secondPt s b) ^ 3 - 3 * xOf (k.secondPt s b)) * k.Binv_eq
  · refine (card_le_card fun z hz => ?_).trans (card_add_inv_le t)
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    exact ⟨hz.1.1, hz.2⟩
  · have := card_insert_le y ({y' | k.IsPair y y'} : Finset _)
    omega

/-- The other branch, too, has at most 3 p + O(sqrt p) colliding pairs of coins. -/
theorem collide_false : ∑ Q, (k.bCount false Q : ℝ) ^ 2 ≤ 3 * C.p + 8272 * √(C.p : ℝ) + 258 := by
  let E : C.F[X] := (1 - X) * (X ^ 2 + 4 * X + 1)
  let n : C.F → ℕ := fun y => #{y' | k.IsPair y y'}
  have h := k.sum_sq_bCount_le false 2 (fun s => 2 * n (k.zOf s + (k.zOf s)⁻¹ + 4)
      + if E.eval (k.zOf s) = 0 then 6 else 0) fun s b hs hq => by
    have hq : ¬IsSquare s := by simpa using hq
    by_cases hQ : k.secondPt s b = 0
    · have h8 : k.bCount false (k.secondPt s b) ≤ 8 := k.bCount_le false _
      rw [ite_eq_left (by simpa [E] using (k.abscissa_false hs hq b).1 hQ)]
      omega
    · exact (k.bCount_false_le hs hq b hQ).trans (Nat.add_le_add_left (Nat.le_add_right _ _) 2)
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, filter_filter, smul_eq_mul] at h
  have h1 : #{s | (s ≠ 0 ∧ (IsSquare s ↔ false = true)) ∧ E.eval (k.zOf s) = 0} ≤ 3 := by
    convert (k.card_zOf_le false fun z => E.eval z = 0).trans (by
      convert card_eval_eq_zero_le (f := E) (d := 3) (by unfold E; compute_degree)
        fun e => by simpa [E] using congrArg (eval 0) e)
  have h2 : ∑ s with s ≠ 0 ∧ (IsSquare s ↔ false = true), n (k.zOf s + (k.zOf s)⁻¹ + 4)
      ≤ 2 * #{q : C.F × C.F | k.IsPair q.1 q.2} := by
    rw [sum_comp n fun s => k.zOf s + (k.zOf s)⁻¹ + 4, card_filter, Fintype.sum_prod_type, mul_sum]
    refine (sum_le_sum fun y _ => ?_).trans (sum_le_sum_of_subset (subset_univ _))
    rw [smul_eq_mul, ← card_filter, filter_filter]
    refine Nat.mul_le_mul_right _ (le_trans (card_le_card fun s hs => ?_)
      ((k.card_zOf_le false fun z => z ≠ 0 ∧ z + z⁻¹ + 4 = y).trans (by convert card_add_inv_le y)))
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    exact ⟨hs.1, k.zOf_ne_zero hs.1.1, hs.2⟩
  have h3 := (Nat.cast_le (α := ℝ)).2 (h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2
    (add_le_add (Nat.mul_le_mul_left 2 h2) (Nat.mul_le_mul_right 6 h1))) _))
  push_cast [Nat.cast_sub C.p_prime.one_le] at h3
  linarith [k.card_isPair_le]

end ConstsFourth
end HashToGroup.Proof
