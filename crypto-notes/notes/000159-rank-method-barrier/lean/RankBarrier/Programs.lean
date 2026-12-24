import RankBarrier.Amplification
import RankBarrier.Programs.Algebra
import RankBarrier.Programs.ColumnRow

/-!
# Branching programs (Section 4 and Theorem 1.1)

The induction runs on `s × s` arrays of forms, with `s = 2n + 6`. One column times one row attains `1/(5s)` of the maximal
rank, so `s` of them, which make a product of two arrays, attain a constant fraction. By induction the two arrays can be
replaced by programs, and a sum of 61 such products gets back to a third of the rank. Amplification does the rest.
-/

namespace RankBarrier

open MvPolynomial

variable {F : Type} [Field F] {n s w e l l' d a : ℕ} {δ : ℝ}

variable (F n s) in
/-- The cone `X_e(w)` of the arrays that have a program with `e` layers and width `w`. -/
def programArrays (w e : ℕ) : Set (Matrix (Fin s) (Fin s) (MvPolynomial (Fin n) F)) := {T | IsProgram w e T}

theorem sums_programArrays (k : ℕ) (he : 1 ≤ e) : sums k (programArrays F n s w e) ⊆ programArrays F n s (k * w) e :=
  fun _ hT =>
    let ⟨_, le, program⟩ := sums_induction (P := fun j T => IsProgram (j * w) e T) k.cast_nonneg (.zero he)
      (fun j _ _ hx ih => (IsProgram.add hx ih).mono (by lia)) hT
    program.mono (Nat.mul_le_mul_right w (Nat.cast_le.1 le))

/-- A sum of `s` columns times rows is a sum of two products of arrays, one for each order of the degrees. -/
theorem exists_two_products {T} (hT : T ∈ sums s (columnRows F n s l l')) :
    ∃ A ∈ inEitherOrder (· * ·) (arrays F n s) l l', ∃ B ∈ inEitherOrder (· * ·) (arrays F n s) l l', T = A + B := by
  obtain ⟨x, hx, rfl⟩ := exists_fin_of_mem_sums (.inl ⟨0, zero_mem _, 0, zero_mem _, LinearMap.map_zero _⟩) hT
  have padded (k : Fin s) : ∃ P ∈ vectors F n s l, ∃ Q ∈ vectors F n s l', ∃ P' ∈ vectors F n s l',
      ∃ Q' ∈ vectors F n s l, x k = outer P Q + outer P' Q' := by
    rcases hx k with ⟨P, hP, Q, hQ, e⟩ | ⟨P, hP, Q, hQ, e⟩
    · exact ⟨P, hP, Q, hQ, 0, zero_mem _, 0, zero_mem _, by rw [LinearMap.map_zero, add_zero, ← e]⟩
    · exact ⟨0, zero_mem _, 0, zero_mem _, P, hP, Q, hQ, by rw [LinearMap.map_zero, zero_add, ← e]⟩
  choose P hP Q hQ P' hP' Q' hQ' e using padded
  refine ⟨_, .inl ⟨.of fun i k => P k i, fun i k => hP k i trivial, .of Q, (hQ · · trivial), rfl⟩,
    _, .inr ⟨.of fun i k => P' k i, fun i k => hP' k i trivial, .of Q', (hQ' · · trivial), rfl⟩, Matrix.ext fun i j => ?_⟩
  simp [e, Matrix.sum_apply, Matrix.mul_apply, outer_apply, Finset.sum_add_distrib]

variable [Infinite F]

/-- The balanced products of two arrays attain a constant fraction of the rank. -/
theorem rankRatio_array_products (hs : s = 2 * n + 6) (hl : 1 ≤ l) (balanced : l' = l ∨ l' = l + 1) :
    RankRatioLE F (inEitherOrder (· * ·) (arrays F n s) l l') (arrays F n s (l + l')) 12.2 := by
  have six : (6 : ℝ) ≤ s := by exact_mod_cast (by omega : 6 ≤ s)
  have one : RankRatioLE F _ (arrays F n s (l + l')) (5 * s) :=
    (rankRatio_column_row hl balanced).mono subset_rfl subset_rfl (by exact_mod_cast (by omega : _ ≤ 5 * s))
  have cone : IsCone F (columnRows F n s l l') := fun c x =>
    Or.imp ((isCone_submodule _).image2 outer _ c x) ((isCone_submodule _).image2 outer _ c x)
  have many := (one.sums cone (by linarith) (k := s) (by omega)).mono (u := 6.1) subset_rfl subset_rfl <| by
    rw [mul_div_mul_right _ _ (by linarith)]
    numerical
  intro p q Ψ f hf
  obtain ⟨T, hT, large⟩ := many p q Ψ f hf
  obtain ⟨A, hA, B, hB, rfl⟩ := exists_two_products hT
  have : ((Ψ (A + B)).rank : ℝ) ≤ (Ψ A).rank + (Ψ B).rank := by rw [Ψ.map_add]; exact_mod_cast Matrix.rank_add_le _ _
  rcases le_total ((Ψ A).rank : ℝ) (Ψ B).rank with le | le
  exacts [⟨B, hB, by linarith⟩, ⟨A, hA, by linarith⟩]

/-- Adding up `5v/9` programs of rank ratio `v` gives rank ratio 3. -/
private theorem widen {v : ℝ} (h : RankRatioLE F (programArrays F n s w e) (arrays F n s e) v) (he : 1 ≤ e) (hv : 2 ≤ v)
    (k : ℕ) (hk : 5 * v ≤ 9 * k) : RankRatioLE F (programArrays F n s (k * w) e) (arrays F n s e) 3 :=
  (h.sums_three (fun c _ hT => IsProgram.smul hT c) hv hk).mono (sums_programArrays k he) subset_rfl le_rfl

/-- **The induction.** Each doubling of the degree multiplies the width by 61. -/
theorem rankRatio_programArrays (hs : s = 2 * n + 6) (i : ℕ) (pos : 1 ≤ e) (le : e ≤ 2 ^ (i + 1)) :
    RankRatioLE F (programArrays F n s (61 ^ i * (4 * s)) e) (arrays F n s e) 3 := by
  have linear (w : ℕ) : RankRatioLE F (programArrays F n s w 1) (arrays F n s 1) 3 :=
    (RankRatioLE.of_subset fun _ => IsProgram.layer).mono subset_rfl subset_rfl (by norm_num)
  induction i generalizing e with
  | zero =>
    obtain rfl | rfl : e = 1 ∨ e = 2 := by omega
    · exact linear _
    -- A column of linear forms times a row is a program of width one.
    have narrow : columnRows F n s 1 1 ⊆ programArrays F n s 1 2 := by
      rw [columnRows, inEitherOrder, Set.union_self]
      rintro _ ⟨P, hP, Q, hQ, rfl⟩
      have : outer P Q = .of (fun i (_ : Unit) => P i) * Matrix.of fun _ : Unit => Q :=
        Matrix.ext fun i j => by simp [outer_apply, Matrix.mul_apply]
      exact show IsProgram 1 2 (outer P Q) from this ▸ .cons le_rfl (fun i _ => hP i trivial) (.layer fun _ j => hQ j trivial)
    simpa using widen ((rankRatio_column_row le_rfl (.inl rfl)).mono narrow subset_rfl le_rfl) pos
      (by norm_cast; omega) (4 * s) (by norm_cast; omega)
  | succ i ih =>
    obtain rfl | ⟨l, l', rfl, hl, balanced⟩ : e = 1 ∨ ∃ l l', e = l + l' ∧ 1 ≤ l ∧ (l' = l ∨ l' = l + 1) :=
      or_iff_not_imp_left.2 fun _ => ⟨e / 2, e - e / 2, by omega⟩
    · exact linear _
    have left := ih (e := l) hl (by omega)
    have right := ih (e := l') (by omega) (by omega)
    -- Replace both factors of a balanced product by programs.
    have replaced := (left.image2 right (by norm_num) (LinearMap.mul F _)).union
      (right.image2 left (by norm_num) (LinearMap.mul F _))
    rw [pow_succ', mul_assoc]
    refine widen ((replaced.trans (rankRatio_array_products hs hl balanced) (by norm_num)).mono ?_ subset_rfl le_rfl) pos
      (by norm_num) 61 (by norm_num)
    have fits : Fintype.card (Fin s) ≤ 61 ^ i * (4 * s) :=
      le_trans (by simp; omega) (Nat.le_mul_of_pos_left _ (by positivity))
    rintro _ (⟨P, hP, Q, hQ, rfl⟩ | ⟨P, hP, Q, hQ, rfl⟩)
    exacts [IsProgram.mul hP hQ fits, add_comm l' l ▸ IsProgram.mul hP hQ fits]

/-- **Theorem 4.1.** Take the upper left entry of the array. -/
theorem one_third : Statements.OneThird := by
  intro F _ _ n d hn hd
  have ratio := rankRatio_programArrays (F := F) (n := n) rfl (Nat.log 2 d) (by omega : 1 ≤ d)
    (Nat.lt_pow_succ_log_self (by omega) d).le
  have width : 61 ^ Nat.log 2 d * (4 * (2 * n + 6)) ≤ 32 * n * d ^ 6 :=
    calc _ ≤ (2 ^ 6) ^ Nat.log 2 d * (32 * n) := Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) _) (by omega)
      _ = 32 * n * (2 ^ Nat.log 2 d) ^ 6 := by rw [pow_right_comm, mul_comm]
      _ ≤ _ := by gcongr; exact Nat.pow_log_le_self 2 (by omega)
  refine (ratio.image (Matrix.entryLinearMap F _ 0 0)).mono ?_ (fun f hf => ⟨.of fun _ _ => f, fun _ _ => hf, rfl⟩) le_rfl
  rintro _ ⟨T, hT, rfl⟩
  exact (IsProgram.hasProgram hT (by positivity) 0 0).mono (by exact_mod_cast width)

/-- The programs of Theorem 4.1 are an easy cone, because the widths of `3κ` of them add up to `96 κ n d⁶`. -/
theorem isEasyCone_programs (h : Statements.Standing n d a δ) :
    IsEasyCone a δ (forms n d F) (HasProgram d (96 * kappa F a δ * n * d ^ 6)) {f | HasProgram d (32 * n * d ^ 6) f} 3 := by
  obtain ⟨hn, hd, ha, hδ, hδ'⟩ := h
  have pos : 1 ≤ d := by omega
  have := four_le_kappa (F := F) ha hδ hδ'
  exact {
    subspace := ⟨homogeneousSubmodule (Fin n) F d, inferInstance, rfl⟩
    isCone := fun c _ hf => HasProgram.smul hf pos c
    subset := fun _ hf => HasProgram.isHomogeneous hf pos
    one_le := by norm_num
    ratio := one_third F n d hn hd
    easy := fun f hf => (HasProgram.of_mem_sums hf pos (by linarith)
      (by exact_mod_cast (by positivity : 0 < 32 * n * d ^ 6))).mono (le_of_eq (by ring)) }

/-- **Theorem 1.1.** -/
theorem programs : Statements.Programs := fun _ _ _ _ _ _ _ h => (isEasyCone_programs h).barrier h.a_pos h.δ_pos h.δ_lt_one

end RankBarrier
