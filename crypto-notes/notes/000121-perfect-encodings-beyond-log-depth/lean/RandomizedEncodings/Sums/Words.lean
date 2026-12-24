import RandomizedEncodings.Sums.Digits

/-! # Splitting the exponents (Lemma 10.2)

Suppose that we can get from the middle coefficient for `b₀` to the short sums `Λ i`. Then we can get from the middle
coefficient for `b₀ ^ R` to short sums in `R` such stages, one for each digit of the exponents. Each stage branches over
the `Λ i`, and a word records the branches taken so far. -/

noncomputable section

namespace RandomizedEncodings.Sums

open Finset MvPolynomial

variable {K ι : Type} [Field K] {m b₀ k R L L' : ℕ} {Λ : ι → MvPolynomial (Fin m) K → K}

/-- `R` stages lead from the middle coefficient for `b` to sums of `L` values. -/
structure Splitting (Λ : ι → MvPolynomial (Fin m) K → K) (b₀ b R L : ℕ) where
  /-- After the branches `σ`, the next stage works on the polynomial `G σ H`. -/
  G : List ι → MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K
  /-- The short sum that is reached after `R` branches. -/
  final : List ι → MvPolynomial (Fin m) K → K
  short : ∀ σ, IsPointSum L (final σ)
  homogeneous : ∀ σ H, H.IsHomogeneous (m * (b - 1)) → (G σ H).IsHomogeneous (m * (b₀ - 1))
  first : ∀ H, middle b₀ (G [] H) = middle b H
  next : ∀ σ i, σ.length + 1 < R → ∀ H, H.IsHomogeneous (m * (b - 1)) → middle b₀ (G (σ ++ [i]) H) = Λ i (G σ H)
  last : ∀ σ i, σ.length + 1 = R → ∀ H, H.IsHomogeneous (m * (b - 1)) → final (σ ++ [i]) H = Λ i (G σ H)

/-- One digit takes one stage. -/
def Splitting.single (short : ∀ i, IsPointSum L (Λ i)) : Splitting Λ b₀ b₀ 1 L where
  G _ := LinearMap.id
  final | [] => 0 | i :: _ => Λ i
  short | [] => ⟨Unit, ∅, 0, 0, by simp, by simp⟩ | i :: _ => short i
  homogeneous _ _ h := h
  first _ := rfl
  next _ _ h := by omega
  last | [], _, _, _, _ => rfl

variable [Fintype K] [CharP K 2]

/-- First the high digits, then the low digits. -/
theorem Splitting.double (S : Splitting Λ b₀ (2 ^ k) R L) (hm : 1 ≤ m) (hR : 1 ≤ R)
    (hK : m * (2 ^ k * 2 ^ k) ≤ Fintype.card K) (hL : L * (L * (m * (2 ^ k * 2 ^ k))) ≤ L') :
    Nonempty (Splitting Λ b₀ (2 ^ k * 2 ^ k) (R + R) L') := by
  choose low low_homogeneous middle_low values using fun σ => exists_low_digits hK k (S.short σ)
  choose both both_short both_eq using fun σ σ' => PointSumOn.comp (S.short σ') (values σ)
  have high {H : MvPolynomial (Fin m) K} := isHomogeneous_highDigits (H := H) (Nat.one_le_two_pow (n := k))
  obtain ⟨G, early, late⟩ : ∃ G : List ι → MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K,
      (∀ σ, σ.length < R → ∀ H, G σ H = S.G σ (highDigits (2 ^ k) H)) ∧
        ∀ σ, R ≤ σ.length → ∀ H, G σ H = S.G (σ.drop R) (low (σ.take R) H) :=
    ⟨fun σ => if σ.length < R then S.G σ ∘ₗ (isLinearMap_highDigits (2 ^ k)).mk' else S.G (σ.drop R) ∘ₗ low (σ.take R),
      fun σ h H => LinearMap.congr_fun (ite_eq_left h) H, fun σ h H => LinearMap.congr_fun (ite_eq_right (not_lt.2 h)) H⟩
  refine ⟨G, fun σ => both (σ.take R) (σ.drop R), fun σ => isPointSum_of_le (both_short _ _) hL,
    fun σ H hH => ?_, fun H => ?_, fun σ i hσ H hH => ?_, fun σ i hσ H hH => ?_⟩
  · obtain h | h := Nat.lt_or_ge σ.length R
    · exact early σ h H ▸ S.homogeneous _ _ (high hH)
    · exact late σ h H ▸ S.homogeneous _ _ (low_homogeneous _ H)
  · rw [early [] hR, S.first, middle_highDigits Nat.one_le_two_pow]
  · have length : (σ ++ [i]).length = σ.length + 1 := List.length_append
    obtain h | h | h : σ.length + 1 < R ∨ σ.length + 1 = R ∨ R ≤ σ.length := by omega
    · rw [early _ (by omega), early σ (by omega), S.next σ i h _ (high hH)]
    -- The short sum at the end of the high digits is the middle coefficient with which the low digits begin.
    · rw [late _ (by omega), early σ (by omega), List.drop_of_length_le (by omega), List.take_of_length_le (by omega),
        S.first, middle_low, S.last σ i h _ (high hH)]
    · rw [late _ (by omega), late σ h, List.drop_append_of_le_length h, List.take_append_of_le_length h,
        S.next _ i (by rw [List.length_drop]; omega) _ (low_homogeneous _ H)]
  · have h : R ≤ σ.length := by omega
    have degree : H.totalDegree < m * (2 ^ k * 2 ^ k) :=
      hH.totalDegree_le.trans_lt (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (by positivity) one_pos) hm)
    rw [late σ h, List.drop_append_of_le_length h, List.take_append_of_le_length h, ← both_eq _ _ H degree]
    exact S.last _ i (by rw [List.length_drop]; omega) _ (low_homogeneous _ H)

/-- **Lemma 10.2**, for `b₀ = 2 ^ k`, `R = 2 ^ r` and `b = b₀ ^ R`. If `m ≤ b₀` and `L ≤ b₀ ^ θ`, the number of values
in a final sum is at most the paper's `b ^ (θ + 3 r / 2)`. -/
theorem nonempty_splitting (short : ∀ i, IsPointSum L (Λ i)) (hm : 1 ≤ m) (r : ℕ)
    (hK : m * 2 ^ (k * 2 ^ r) ≤ Fintype.card K) :
    Nonempty (Splitting Λ (2 ^ k) (2 ^ (k * 2 ^ r)) (2 ^ r) (L ^ 2 ^ r * (m * 2 ^ (2 * k)) ^ (r * 2 ^ r / 2))) := by
  induction r with
  | zero => simpa using Nonempty.intro (Splitting.single (b₀ := 2 ^ k) short)
  | succ r ih =>
    have square : 2 ^ (k * 2 ^ (r + 1)) = 2 ^ (k * 2 ^ r) * 2 ^ (k * 2 ^ r) := by ring
    rw [square] at hK ⊢
    obtain ⟨S⟩ := ih ((Nat.mul_le_mul_left m (Nat.le_mul_self _)).trans hK)
    have line : m * (2 ^ (k * 2 ^ r) * 2 ^ (k * 2 ^ r)) ≤ (m * 2 ^ (2 * k)) ^ 2 ^ r := by
      rw [mul_pow, ← pow_mul, ← pow_add, two_mul, add_mul]
      exact Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.two_pow_pos r).ne' m)
    have pos : 0 < m * 2 ^ (2 * k) := Nat.mul_pos hm (Nat.two_pow_pos _)
    generalize m * 2 ^ (2 * k) = D at *
    rw [Nat.two_pow_succ]
    refine S.double hm Nat.one_le_two_pow hK ?_
    calc _ ≤ L ^ 2 ^ r * D ^ (r * 2 ^ r / 2) * (L ^ 2 ^ r * D ^ (r * 2 ^ r / 2) * D ^ 2 ^ r) := by gcongr
      _ = L ^ (2 ^ r + 2 ^ r) * D ^ (r * 2 ^ r / 2 + r * 2 ^ r / 2 + 2 ^ r) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by rw [add_mul, mul_add]; omega))

end RandomizedEncodings.Sums
