import ThreeXors.Pads.TwoPartDecomposition.ServedMaps
import Foundations.Math.Hasse

/-! # Moving leading digits between Hasse derivatives

The formal proof of Lemma 17.7 is an induction on the total binary length of the order `i` of a Hasse derivative
(`sizeSum`). This file has the Leibniz rule for it. Some leading binary digits of `i` are given to one factor and the
rest to the other, and the product is expanded into derivatives of products (`hasse_mul_hasse_topOn`). In each nonzero
term, the new order is shorter by one for every digit that has not been given back (`sizeSum_add_card_le`). -/

open scoped Classical

noncomputable section

namespace Pke.NormalForm

open MvPolynomial Finset

variable {σ J T W : Type} [Fintype σ] [DecidableEq σ] [Finite J] [Add W] {B : T → (J → F2) → W}

/-- The total binary length of the order of a derivative, which is the measure for the induction. -/
def sizeSum (i : σ →₀ ℕ) : ℕ := ∑ j, (i j).size

/-- The power of two given by the leading binary digit; the value at `0` is `0`. -/
def topDigit (a : ℕ) : ℕ := 2 ^ a.size / 2

/-- A positive number is its leading digit plus something smaller. -/
theorem exists_topDigit_eq {a : ℕ} (ha : a ≠ 0) :
    ∃ m r, r < 2 ^ m ∧ a = 2 ^ m + r ∧ a.size = m + 1 ∧ topDigit a = 2 ^ m := by
  obtain ⟨m, hm⟩ : ∃ m, a.size = m + 1 := Nat.exists_eq_succ_of_ne_zero (by simpa [Nat.size_eq_zero] using ha)
  have h₁ : 2 ^ m ≤ a := Nat.lt_size.1 (by omega)
  have h₂ : a < 2 ^ (m + 1) := Nat.size_le.1 hm.le
  exact ⟨m, a - 2 ^ m, by omega, by omega, hm, by rw [topDigit, hm]; omega⟩

theorem topDigit_le (a : ℕ) : topDigit a ≤ a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [topDigit]
  · obtain ⟨m, r, -, h, -, h'⟩ := exists_topDigit_eq ha
    omega

theorem topDigit_pos {a : ℕ} (ha : a ≠ 0) : 0 < topDigit a := by
  obtain ⟨m, r, -, -, -, h'⟩ := exists_topDigit_eq ha
  rw [h']
  exact Nat.two_pow_pos m

/-- Removing the leading digit causes no carry, so this binomial coefficient is odd. -/
theorem choose_topDigit (a : ℕ) : (a.choose (topDigit a) : F2) = 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [topDigit]
  · obtain ⟨m, r, hr, h, -, h'⟩ := exists_topDigit_eq ha
    rw [h', h, choose_two_pow_add hr]

/-- In one variable: adding at most the leading digit of `a`, without a carry, does not increase its binary length. If
that digit was removed first, and less is given back, then the length drops. -/
theorem size_add_le (b : Prop) [Decidable b] {a y : ℕ} (hy : y ≤ topDigit a)
    (h : ((y + (a - if b then topDigit a else 0)).choose y : F2) ≠ 0) :
    (y + (a - if b then topDigit a else 0)).size + (if b ∧ y < topDigit a then 1 else 0) ≤ a.size := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [topDigit] at hy ⊢
    simp [hy]
  obtain ⟨m, r, hr, ha, hs, ht⟩ := exists_topDigit_eq ha
  rw [ht] at hy h ⊢
  rw [hs]
  by_cases hb : b
  · simp only [hb, ite_true, true_and] at h ⊢
    split_ifs with hlt
    · exact Nat.succ_le_succ (Nat.size_le.2 (add_lt_two_pow_of_choose_ne_zero hlt (by omega) h))
    · exact Nat.size_le.2 (by omega)
  · simp only [hb, ite_false, false_and] at h ⊢
    exact Nat.size_le.2 (add_lt_two_pow_of_choose_ne_zero (by omega) (by omega) h)

/-- The top binary digits of those coordinates of `i` that are indexed by `P`. -/
noncomputable def topOn (i : σ →₀ ℕ) (P : Finset σ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => if j ∈ P then topDigit (i j) else 0

theorem topOn_apply (i : σ →₀ ℕ) (P : Finset σ) (j : σ) : topOn i P j = if j ∈ P then topDigit (i j) else 0 := rfl

theorem topOn_apply_le (i : σ →₀ ℕ) (P : Finset σ) (j : σ) : topOn i P j ≤ topDigit (i j) := by
  rw [topOn_apply]
  split_ifs <;> simp

/-- In a nonzero term of the Leibniz rule, the total length drops by one for each variable in `S`, whose leading digit
was removed and not fully given back. -/
theorem sizeSum_add_card_le {i y : σ →₀ ℕ} {P P' S : Finset σ} (hy : y ≤ topOn i P')
    (h : mchoose (y + (i - topOn i P)) y ≠ 0) (hS : ∀ j ∈ S, j ∈ P ∧ y j < topDigit (i j)) :
    sizeSum (y + (i - topOn i P)) + S.card ≤ sizeSum i := by
  have hc : S.card ≤ ∑ j, if j ∈ P ∧ y j < topDigit (i j) then 1 else 0 := by
    rw [← card_filter]
    exact card_le_card fun j hj => mem_filter.2 ⟨mem_univ j, hS j hj⟩
  refine (Nat.add_le_add_left hc _).trans ?_
  rw [sizeSum, ← sum_add_distrib]
  exact sum_le_sum fun j _ =>
    size_add_le _ ((hy j).trans (topOn_apply_le i P' j)) (prod_ne_zero_iff.1 h j (mem_univ j))

/-- A term of the Leibniz rule for the product of a derivative of `p` and a derivative of `q`, where `q` takes the
leading digits of `i` in the variables `O` and `p` takes the rest. The part `x.1` of these digits goes back to `p`, and
the part `x.2` applies to the whole product. -/
noncomputable def descentTerm (i : σ →₀ ℕ) (O : Finset σ) (x : (σ →₀ ℕ) × (σ →₀ ℕ)) (p q : MvPolynomial σ F2) :
    MvPolynomial σ F2 :=
  mchoose (x.1 + (i - topOn i O)) x.1 • hasse x.2 (hasse (x.1 + (i - topOn i O)) p * q)

/-- For all `P ⊆ O` the Leibniz rule has the same terms, and `P` only selects those that are supported in it. This is
what lets terms cancel in a sum over several sets `P`. -/
theorem hasse_mul_hasse_topOn (i : σ →₀ ℕ) {O P : Finset σ} (hP : P ⊆ O) (p q : MvPolynomial σ F2) :
    hasse (i - topOn i P) p * hasse (topOn i P) q =
      ∑ x ∈ antidiagonal (topOn i O) with x.2.support ⊆ P, descentTerm i O x p q := by
  have hle : topOn i P ≤ topOn i O := fun j => by
    by_cases hj : j ∈ P
    · simp [topOn_apply, hj, hP hj]
    · simp [topOn_apply, hj]
  -- Apply the Leibniz rule, and match the terms by the derivative that applies to the whole product.
  rw [hasse_mul_hasse]
  refine sum_nbij' (fun x => (topOn i O - x.2, x.2)) (fun x => (topOn i P - x.2, x.2)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    refine mem_filter.2
      ⟨HasAntidiagonal.mem_antidiagonal.2 (tsub_add_cancel_of_le ((hx ▸ le_add_self).trans hle)), fun j hj => ?_⟩
    have := DFunLike.congr_fun hx j
    by_contra hj'
    simp only [Finsupp.add_apply, topOn_apply, hj', ite_false, Finsupp.mem_support_iff] at this hj
    omega
  · intro x hx
    obtain ⟨hx, hs⟩ := mem_filter.1 hx
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    refine HasAntidiagonal.mem_antidiagonal.2 (tsub_add_cancel_of_le fun j => ?_)
    have := DFunLike.congr_fun hx j
    by_cases hj : j ∈ P
    · simp only [Finsupp.add_apply, topOn_apply, hj, hP hj, ite_true] at this ⊢
      omega
    · rw [Finsupp.notMem_support_iff.1 fun h => hj (hs h)]
      exact Nat.zero_le _
  · intro x hx
    rw [← HasAntidiagonal.mem_antidiagonal.1 hx, add_tsub_cancel_right]
  · intro x hx
    rw [← HasAntidiagonal.mem_antidiagonal.1 (mem_filter.1 hx).1, add_tsub_cancel_right]
  -- Matching terms are equal: the digits outside P all go back, with an odd binomial coefficient.
  · intro x hx
    have hx j := DFunLike.congr_fun (HasAntidiagonal.mem_antidiagonal.1 hx) j
    have h₁ : x.1 + (i - topOn i P) = topOn i O - x.2 + (i - topOn i O) := by
      ext j
      have h₁ := hx j
      have h₂ := hle j
      have h₃ := (topOn_apply_le i O j).trans (topDigit_le _)
      simp only [Finsupp.add_apply, Finsupp.tsub_apply] at h₁ ⊢
      omega
    rw [descentTerm, ← h₁]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    have h₁ := hx j
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, topOn_apply] at h₁ ⊢
    by_cases hj : j ∈ P
    · simp only [hj, hP hj, ite_true] at h₁ ⊢
      rw [← h₁, Nat.add_sub_cancel]
    · simp only [hj, ite_false, Nat.add_eq_zero_iff] at h₁ ⊢
      split_ifs <;> simp [h₁.1, h₁.2, choose_topDigit]

/-- The term in which all digits go back is the product that the induction is after. -/
theorem descentTerm_zero (i : σ →₀ ℕ) (O : Finset σ) (p q : MvPolynomial σ F2) :
    descentTerm i O (topOn i O, 0) p q = hasse i p * q := by
  have h : topOn i O + (i - topOn i O) = i :=
    add_tsub_cancel_of_le fun j => (topOn_apply_le i O j).trans (topDigit_le _)
  have h' : mchoose i (topOn i O) = 1 := prod_eq_one fun j _ => by
    rw [topOn_apply]
    split_ifs <;> simp [choose_topDigit]
  rw [descentTerm, h, h', hasse_zero, one_smul]

omit [Fintype σ] [DecidableEq σ] in
/-- A multiple of a derivative of a good function is good, and a zero multiple needs no hypothesis. -/
theorem Served.smul_hasse {G : ℕ} {l : T → (J → F2) → MvPolynomial σ F2} {c : F2}
    (d : σ →₀ ℕ) (h : c ≠ 0 → Served B G l) : Served B G fun t u => c • hasse d (l t u) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa only [zero_smul] using Served.zero G
  · exact (h hc).map (c • hasse d)

end Pke.NormalForm
