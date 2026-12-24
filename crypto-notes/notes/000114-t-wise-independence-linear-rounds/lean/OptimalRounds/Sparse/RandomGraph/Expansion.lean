import OptimalRounds.Sparse.RandomGraph.Sparsity

/-!
# Large sets of columns have many boundary edges

(Edge-expansion) holds for all but a fraction `O(1/m)` of the word permutations (Lemma 12.1, Step 2). The words of `i`
output columns form a uniform set of `a i` positions, and there are at least `(m choose i) ^ a` such sets. Few of them
are close to a given union of input columns. Since `a ≥ 4`, two factors `m choose i` make up for the choice of the
columns on both sides, and two more are left over.
-/

noncomputable section

open Finset Equiv

namespace OptimalRounds.Sparse

open ColumnGraph

/-! ## Binomial coefficients -/

theorem choose_pow_le (m i a : ℕ) : m.choose i ^ a ≤ (a * m).choose (a * i) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, add_one_mul, add_one_mul]
    exact (Nat.mul_le_mul_right _ ih).trans (Nat.choose_mul_choose_le_add_choose _ _ _ _)

theorem two_pow_le_choose {n i m : ℕ} (inside : n ≤ i) (outside : n + i ≤ m) : 2 ^ n ≤ m.choose i :=
  calc 2 ^ n = Nat.choose 2 1 ^ n * 1 := by simp
    _ ≤ (n * 2).choose (n * 1) * (m - n * 2).choose (i - n) :=
        Nat.mul_le_mul (choose_pow_le 2 1 n) (Nat.choose_pos (by omega))
    _ ≤ (n * 2 + (m - n * 2)).choose (n * 1 + (i - n)) := Nat.choose_mul_choose_le_add_choose _ _ _ _
    _ = m.choose i := by congr 1 <;> omega

theorem ColumnGraph.Middling.two_pow_le_choose {m D : ℕ} {A : Finset (Fin m)} (mid : Middling D A) :
    2 ^ (m / D) ≤ m.choose #A := by
  have outside := Nat.div_le_of_le_mul mid.2
  have total : #A + #Aᶜ = m := by simp
  exact Sparse.two_pow_le_choose (Nat.div_le_of_le_mul mid.1) (by omega)

theorem sum_inv_choose (m : ℕ) : ∑ A : Finset (Fin m), (m.choose #A : ℝ)⁻¹ = m + 1 := by
  rw [← powerset_univ, sum_powerset_apply_card fun i => (m.choose i : ℝ)⁻¹, card_fin, sum_congr rfl (g := fun _ => 1)]
  · simp
  · exact fun i hi => by simp [Nat.choose_ne_zero (mem_range_succ_iff.1 hi)]

/-! ## Sets that are close to a given one -/

section

variable {α : Type} [Fintype α]

variable (α) in
/-- The number of sets with at most `d` elements. -/
def numSmallSets (d : ℕ) : ℕ := #{Y : Finset α | #Y ≤ d}

theorem numSmallSets_le {L d n : ℕ} (hL : 0 < L) (size : Fintype.card α ≤ L * n) (small : 3 * L * d ≤ n) :
    (numSmallSets α d : ℝ) ≤ 3 ^ n := by
  have one_le : (1 : ℝ) ≤ 3 * L := by exact_mod_cast (by omega : 1 ≤ 3 * L)
  set x : ℝ := (3 * L : ℝ)⁻¹ with hx
  have pos : 0 < x := by positivity
  have weighted : numSmallSets α d * x ^ d ≤ (1 + x) ^ Fintype.card α :=
    calc numSmallSets α d * x ^ d = ∑ Y : Finset α with #Y ≤ d, x ^ d := by simp [numSmallSets]
      _ ≤ ∑ Y : Finset α with #Y ≤ d, x ^ #Y :=
          sum_le_sum fun Y hY => pow_le_pow_of_le_one pos.le (inv_le_one_of_one_le₀ one_le) (mem_filter.1 hY).2
      _ ≤ ∑ Y : Finset α, x ^ #Y := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
      _ = _ := by simpa [add_comm] using Fintype.sum_pow_mul_eq_add_pow α x 1
  have third : (1 + x) ^ L ≤ 3 / 2 :=
    calc (1 + x) ^ L ≤ Real.exp x ^ L := by gcongr; linarith [Real.add_one_le_exp x]
      _ = (Real.exp (-(1 / 3)))⁻¹ := by rw [← Real.exp_nat_mul, Real.exp_neg, inv_inv, hx]; congr 1; field_simp
      _ ≤ (-(1 / 3) + 1)⁻¹ := inv_anti₀ (by norm_num) (Real.add_one_le_exp _)
      _ = 3 / 2 := by norm_num
  have weight : (3 * L : ℝ) ^ d ≤ 2 ^ n := by
    exact_mod_cast calc (3 * L) ^ d ≤ (2 ^ (3 * L)) ^ d := Nat.pow_le_pow_left Nat.lt_two_pow_self.le d
      _ ≤ 2 ^ n := by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos small
  calc (numSmallSets α d : ℝ) = (3 * L : ℝ) ^ d * (numSmallSets α d * x ^ d) := by rw [hx, inv_pow]; field_simp
    _ ≤ 2 ^ n * (1 + x) ^ (L * n) := by gcongr; exact weighted.trans (pow_le_pow_right₀ (by linarith) size)
    _ ≤ 2 ^ n * (3 / 2) ^ n := by rw [pow_mul]; gcongr
    _ = 3 ^ n := by rw [← mul_pow]; norm_num

variable [DecidableEq α]

/-- The probability that the image of `E` is a given set. -/
theorem pr_image_eq_le (E Y : Finset α) :
    (unif (Perm α)).pr (fun σ => E.image σ = Y) ≤ ((Fintype.card α).choose #E : ℝ)⁻¹ := by
  show (law fun σ : Perm α => E.image σ).mass Y ≤ _
  rw [law_perm_image E (powersetCard_nonempty.2 (card_le_univ E)), mass_unifOn]
  split_ifs <;> simp

/-- The image of `Z` under `σ` differs from `S` in at most `d` positions. -/
def NearlyOnto (d : ℕ) (Z S : Finset α) (σ : Perm α) : Prop := #{i | ¬(i ∈ S ↔ σ.symm i ∈ Z)} ≤ d

theorem NearlyOnto.inv {d : ℕ} {Z S : Finset α} {σ : Perm α} (near : NearlyOnto d Z S σ) : NearlyOnto d S Z σ⁻¹ :=
  le_trans (card_equiv σ fun i => by rw [mem_filter, mem_filter]; simp [Perm.inv_def, iff_comm]).le near

theorem pr_nearlyOnto_le (d : ℕ) (Z S : Finset α) :
    (unif (Perm α)).pr (NearlyOnto d Z S) ≤ numSmallSets α d / (Fintype.card α).choose #Z := by
  refine le_trans (Law.pr_mono _ fun σ near => ?_) (Law.pr_exists_mem_le_card_mul _ {Y : Finset α | #Y ≤ d}
    fun Y _ => pr_image_eq_le Z {i | i ∈ S ↔ i ∉ Y})
  refine ⟨_, mem_filter.2 ⟨mem_univ _, near⟩, ?_⟩
  ext i
  have : i ∈ Z.image σ ↔ σ.symm i ∈ Z := by simp [← σ.eq_symm_apply]
  simp only [this, mem_filter, mem_univ, true_and]
  tauto

theorem pr_nearlyOnto_le' (d : ℕ) (Z S : Finset α) :
    (unif (Perm α)).pr (NearlyOnto d Z S) ≤ numSmallSets α d / (Fintype.card α).choose #S :=
  (Law.pr_mono _ fun _ => NearlyOnto.inv).trans ((pr_unif_comp law_inv _).trans_le (pr_nearlyOnto_le d S Z))

end

/-! ## The union bound -/

variable {m a : ℕ}

/-- The probability that one set of vertices has at most `d` boundary edges. -/
theorem pr_small_boundary_le (ha : 4 ≤ a) (D d : ℕ) (A B : Finset (Fin m)) :
    (unif (Perm (Fin m × Fin a))).pr
        (fun ϖ => (Middling D A ∨ Middling D B) ∧ NearlyOnto d (wordsOf a B) (wordsOf a A) ϖ) ≤
      numSmallSets (Fin m × Fin a) d / 4 ^ (m / D) * ((m.choose #A : ℝ)⁻¹ * (m.choose #B : ℝ)⁻¹) := by
  by_cases mid : Middling D A ∨ Middling D B
  swap
  · rw [Law.pr_eq_zero _ fun _ h => mid h.1]
    positivity
  have posA : 0 < m.choose #A := Nat.choose_pos (by simpa using card_le_univ A)
  have posB : 0 < m.choose #B := Nat.choose_pos (by simpa using card_le_univ B)
  -- Use whichever side has the larger binomial coefficient.
  obtain ⟨X, leA, leB, near⟩ : ∃ X : Finset (Fin m), m.choose #A ≤ m.choose #X ∧ m.choose #B ≤ m.choose #X ∧
      (unif (Perm (Fin m × Fin a))).pr (NearlyOnto d (wordsOf a B) (wordsOf a A)) ≤
        numSmallSets (Fin m × Fin a) d / (Fintype.card (Fin m × Fin a)).choose #(wordsOf a X) := by
    rcases le_total (m.choose #A) (m.choose #B) with le | le
    exacts [⟨B, le, le_rfl, pr_nearlyOnto_le ..⟩, ⟨A, le_rfl, le, pr_nearlyOnto_le' ..⟩]
  have large : 2 ^ (m / D) ≤ m.choose #X := mid.elim (·.two_pow_le_choose.trans leA) (·.two_pow_le_choose.trans leB)
  have four_factors : 4 ^ (m / D) * (m.choose #A * m.choose #B) ≤ (a * m).choose (a * #X) :=
    calc 4 ^ (m / D) * (m.choose #A * m.choose #B) = 2 ^ (m / D) * 2 ^ (m / D) * (m.choose #A * m.choose #B) := by
          rw [← mul_pow]; rfl
      _ ≤ m.choose #X * m.choose #X * (m.choose #X * m.choose #X) :=
          Nat.mul_le_mul (Nat.mul_le_mul large large) (Nat.mul_le_mul leA leB)
      _ = m.choose #X ^ 4 := by ring
      _ ≤ m.choose #X ^ a := Nat.pow_le_pow_right (posA.trans_le leA) ha
      _ ≤ _ := choose_pow_le ..
  rw [card_wordsOf, (ofPerm 1).card_pos] at near
  calc _ ≤ _ := (Law.pr_mono _ fun _ => And.right).trans near
    _ ≤ numSmallSets (Fin m × Fin a) d / (4 ^ (m / D) * (m.choose #A * m.choose #B) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast four_factors)
    _ = _ := by field_simp

theorem pr_not_edgeExpansion_le (ha : 4 ≤ a) (D : ℕ) {κ : ℕ} (hκ : 0 < κ) :
    (unif (Perm (Fin m × Fin a))).pr (fun ϖ => ¬(ofPerm ϖ).EdgeExpansion D κ) ≤
      numSmallSets (Fin m × Fin a) (m / κ) / 4 ^ (m / D) * ((m + 1) * (m + 1)) := by
  calc _ ≤ (unif (Perm (Fin m × Fin a))).pr fun ϖ => ∃ A B : Finset (Fin m),
          (Middling D A ∨ Middling D B) ∧ NearlyOnto (m / κ) (wordsOf a B) (wordsOf a A) ϖ := by
        refine Law.pr_mono _ fun ϖ fails => ?_
        simp only [EdgeExpansion, not_forall, not_le] at fails
        obtain ⟨A, B, mid, few⟩ := fails
        refine ⟨A, B, mid, (Nat.le_div_iff_mul_le hκ).2 ?_⟩
        simpa only [mem_wordsOf, ofPerm_input, ofPerm_output, mul_comm] using few.le
    _ ≤ _ := (Law.pr_exists_le _ _).trans <| sum_le_sum fun A _ =>
        (Law.pr_exists_le _ _).trans <| sum_le_sum fun B _ => pr_small_boundary_le ha D _ A B
    _ = _ := by simp only [← mul_sum, ← sum_mul, sum_inv_choose]

theorem cube_mul_three_pow_le (n : ℕ) : (n + 10) ^ 3 * 3 ^ n ≤ 1000 * 4 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    calc (n + 1 + 10) ^ 3 * 3 ^ (n + 1) = 3 * (n + 11) ^ 3 * 3 ^ n := by ring
      _ ≤ 4 * (n + 10) ^ 3 * 3 ^ n := Nat.mul_le_mul_right _ (by ring_nf; omega)
      _ ≤ 1000 * 4 ^ (n + 1) := by rw [mul_assoc, pow_succ 4]; omega

/-- **Lemma 12.1, Step 2.** (Edge-expansion) holds for all but a fraction `O(1/m)` of the word permutations. -/
theorem random_edgeExpansion (ha : 4 ≤ a) {D : ℕ} (hD : 0 < D) : ∃ κ > 0, ∃ C : ℝ, ∀ m > 0,
    (unif (Perm (Fin m × Fin a))).pr (fun ϖ => ¬(ofPerm ϖ).EdgeExpansion D κ) ≤ C / m := by
  have hκ : 0 < D * (3 * (a * D)) := by positivity
  refine ⟨_, hκ, 3000 * D ^ 3, fun m hm => (pr_not_edgeExpansion_le ha D hκ).trans ?_⟩
  have size : m + 1 ≤ D * (m / D + 1) := Nat.lt_mul_div_succ m hD
  have few : (numSmallSets (Fin m × Fin a) (m / (D * (3 * (a * D)))) : ℝ) ≤ 3 ^ (m / D + 1) := by
    refine numSmallSets_le (L := a * D) (by positivity) ?_ ?_
    · rw [(ofPerm 1).card_pos, mul_assoc]
      exact Nat.mul_le_mul_left a (by omega)
    · rw [← Nat.div_div_eq_div_mul]
      exact (Nat.mul_div_le _ _).trans (Nat.le_succ _)
  generalize m / D = n at size few
  have size' : m + 1 ≤ D * (n + 10) := size.trans (Nat.mul_le_mul_left D (by omega))
  have numeric : 3 ^ (n + 1) * ((m + 1) * (m + 1)) * m ≤ 3000 * D ^ 3 * 4 ^ n :=
    calc _ ≤ 3 ^ (n + 1) * (D * (n + 10) * (D * (n + 10))) * (D * (n + 10)) := by gcongr; omega
      _ = 3 * D ^ 3 * ((n + 10) ^ 3 * 3 ^ n) := by ring
      _ ≤ 3 * D ^ 3 * (1000 * 4 ^ n) := Nat.mul_le_mul_left _ (cube_mul_three_pow_le n)
      _ = _ := by ring
  calc _ ≤ (3 : ℝ) ^ (n + 1) / 4 ^ n * ((m + 1) * (m + 1)) := by gcongr
    _ ≤ _ := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        exact_mod_cast numeric

end OptimalRounds.Sparse
