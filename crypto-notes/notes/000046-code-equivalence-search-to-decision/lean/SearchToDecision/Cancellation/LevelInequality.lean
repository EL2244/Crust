import SearchToDecision.Cancellation.Steady

/-!
# Eigenfunctions of low level avoid sets that are small everywhere

Suppose that a set of generator matrices stays very small even after we condition on a few words `m Y` and a few combinations
`Y w` of the columns. Then an eigenfunction of the walk with the eigenvalue `q^(-j)`, for small `j`, has little of its mass on
that set.

The proof is by induction on the *level* `j`. Most of the mass is at points where the function is bounded by its local variance,
and that variance is the sum of the squares of derivatives, which are eigenfunctions of level `j - 1` for a smaller walk. This
is the claim in the proof of Lemma 11.9, in the dual form.
-/

noncomputable section
namespace SearchToDecision.Cancellation
open Matrix
open Fintype (card)

variable {F ρ ι : Type} [Field F] [Fintype F] [Fintype ρ] [Fintype ι]

/-- Adding `R` to `Y` changes neither `m Y` nor `Y w`, for the frequencies `(m, w)` in the list `σ`. -/
def Annihilates (σ : List (Step F ρ ι)) (R : Matrix ρ ι F) : Prop := ∀ b ∈ σ, b.1 ᵥ* R = 0 ∧ R *ᵥ b.2 = 0

/-- The mean of `w` is at most `ε`, whatever values `m Y` and `Y w` are prescribed for the frequencies in `σ`. -/
def SmallGiven (σ : List (Step F ρ ι)) (ε : ℝ) (w : Matrix ρ ι F → ℝ) : Prop :=
  ∀ g : Matrix ρ ι F → ℝ, (∀ Y, 0 ≤ g Y) → (∀ Y R, Annihilates σ R → g (Y + R) = g Y) → 𝔼 Y, g Y * w Y ≤ ε * 𝔼 Y, g Y

/-- The eigenfunctions of level `j` have at most a fraction `δ` of their mass on `w`. This is asked of every walk that has all the
steps that `σ` annihilates. -/
def LevelAvoids (σ : List (Step F ρ ι)) (j : ℕ) (δ : ℝ) (w : Matrix ρ ι F → ℝ) : Prop :=
  ∀ L : Matrix ρ ι F →+ Matrix ρ ι F, (∀ R, Annihilates σ R → L R = R) →
    ∀ G, (∀ Y, (card F : ℝ) ^ j * walk L G Y = G Y) → 𝔼 Y, G Y ^ 2 * w Y ≤ δ * 𝔼 Y, G Y ^ 2

variable {σ : List (Step F ρ ι)} {j : ℕ} {δ : ℝ} {L : Matrix ρ ι F →+ Matrix ρ ι F} {G : Matrix ρ ι F → ℝ}

theorem mean_localVariance_le : 𝔼 Y, localVariance L G Y ≤ 𝔼 Y, G Y ^ 2 := calc
  _ ≤ 𝔼 Y, walk L (fun Z => G Z ^ 2) Y := Law.ex_mono _ fun _ => Law.variance_le_ex_sq _ _
  _ = _ := (walk_symm L fun _ Z => G Z ^ 2).trans (by simp only [walk, Law.ex_const])

variable [DecidableEq ρ] [DecidableEq ι]

/-- The real and imaginary parts of a derivative of an eigenfunction of level `j + 1` are eigenfunctions of level `j`. -/
theorem LevelAvoids.of_derivative {b : Step F ρ ι} {w : Matrix ρ ι F → ℝ} (avoids : LevelAvoids (b :: σ) j δ w) (hb : b ≠ 0)
    (hL : ∀ R, Annihilates σ R → L R = R) (eigen : ∀ Y, (card F : ℝ) ^ (j + 1) * walk L G Y = G Y) :
    𝔼 Y, fourierWeight (fun s => G (Y + L (rankOne s))) b * w Y ≤
      δ * 𝔼 Y, fourierWeight (fun s => G (Y + L (rankOne s))) b := by
  obtain ⟨K, hK, shear⟩ := exists_smaller_walk b hb
  let D (Y) := fourier (fun s => G (Y + L (rankOne s))) b
  have eigenD (Y) : (((card F : ℝ) ^ j : ℝ) : ℂ) * ((unif (Step F ρ ι)).cex fun s => D (Y + L (K (rankOne s)))) = D Y := by
    have smooth : D Y = (((card F : ℝ) ^ (j + 1) : ℝ) : ℂ) * derivative (T 1 fun Z => G (Y + L Z)) 0 b := by
      rw [derivative, ← fourier_const_mul]
      refine congrArg (fourier · b) (funext fun s => ?_)
      rw [← eigen (Y + L (rankOne s))]
      simp only [walk, T_one_eq, zero_add, map_add, add_assoc]
    rw [smooth, pow_succ, Complex.ofReal_mul, mul_assoc, Complex.ofReal_natCast, shear]
    simp only [D, derivative, zero_add, map_add, add_assoc]
  have smaller (R) (hR : Annihilates (b :: σ) R) : L.comp K R = R := by
    obtain ⟨⟨left, right⟩, rest⟩ := List.forall_mem_cons.1 hR
    rw [AddMonoidHom.comp_apply, hK R left right, hL R rest]
  have re := avoids _ smaller (fun Y => (D Y).re) fun Y => (Complex.re_ofReal_mul _ _).symm.trans (congrArg Complex.re (eigenD Y))
  have im := avoids _ smaller (fun Y => (D Y).im) fun Y => (Complex.im_ofReal_mul _ _).symm.trans (congrArg Complex.im (eigenD Y))
  have parts (Y) : fourierWeight (fun s => G (Y + L (rankOne s))) b = (D Y).re ^ 2 + (D Y).im ^ 2 := by
    rw [fourierWeight, Complex.sq_norm, Complex.normSq_apply, sq, sq]
  simp only [parts, add_mul, Law.ex_add]
  linarith

variable [DecidableEq F]

/-- The sum of this bound over the frequencies. Each may have a set of its own. -/
theorem sum_derivative_le {w : Step F ρ ι → Matrix ρ ι F → ℝ} (avoids : ∀ b, LevelAvoids (b :: σ) j δ (w b)) (hδ : 0 ≤ δ)
    (hL : ∀ R, Annihilates σ R → L R = R) (eigen : ∀ Y, (card F : ℝ) ^ (j + 1) * walk L G Y = G Y) :
    ∑ b ∈ Finset.univ.erase 0, 𝔼 Y, fourierWeight (fun s => G (Y + L (rankOne s))) b * w b Y ≤ δ * 𝔼 Y, G Y ^ 2 := calc
  _ ≤ ∑ b ∈ Finset.univ.erase (0 : Step F ρ ι), δ * 𝔼 Y, fourierWeight (fun s => G (Y + L (rankOne s))) b :=
    Finset.sum_le_sum fun b hb => (avoids b).of_derivative (Finset.ne_of_mem_erase hb) hL eigen
  _ = δ * 𝔼 Y, localVariance L G Y := by
    rw [← Finset.mul_sum, ← Law.ex_sum]
    exact congrArg _ (Law.ex_congr _ fun Y => (variance_eq_sum_fourierWeight _).symm)
  _ ≤ _ := by grw [mean_localVariance_le]

/-- **The level inequality.** If `w` has mean at most `y^(2^j)` given any `j` further frequencies, the eigenfunctions of level
`j` have at most a fraction `20 y q^(2j)` of their mass on it. -/
theorem level_inequality {w : Matrix ρ ι F → ℝ} (w0 : ∀ Y, 0 ≤ w Y) (w1 : ∀ Y, w Y ≤ 1) {ε y : ℝ} (hy : 0 < y)
    (hε : ε ≤ y ^ 2 ^ j) (small : ∀ τ : List (Step F ρ ι), τ.length = j → SmallGiven (τ ++ σ) ε w) :
    LevelAvoids σ j (20 * y * ((card F : ℝ) ^ j) ^ 2) w := by
  induction j generalizing σ y with
  | zero =>
    intro L hL G eigen
    simp only [pow_zero, pow_one, one_mul] at eigen hε ⊢
    have total : 0 ≤ 𝔼 Y, G Y ^ 2 := Law.ex_nonneg _ _ fun _ => sq_nonneg _
    calc 𝔼 Y, G Y ^ 2 * w Y ≤ ε * 𝔼 Y, G Y ^ 2 :=
          small [] rfl _ (fun Y => sq_nonneg (G Y)) fun Y R hR => by rw [← hL R hR, add_eq_of_walk_eq eigen]
      _ ≤ _ := by gcongr; linarith
  | succ j ih =>
    intro L hL G eigen
    have total : 0 ≤ 𝔼 Y, G Y ^ 2 := Law.ex_nonneg _ _ fun _ => sq_nonneg _
    obtain ⟨p, hp⟩ : ∃ p, (card F : ℝ) ^ (j + 1) = p := ⟨_, rfl⟩
    have two_le : 2 ≤ p := hp ▸ mod_cast Nat.one_lt_pow j.succ_ne_zero Fintype.one_lt_card
    have grows : (card F : ℝ) ^ j ≤ p := hp ▸ pow_le_pow_right₀ (mod_cast Fintype.card_pos) j.le_succ
    have lower (b : Step F ρ ι) := ih (σ := b :: σ) (pow_pos hy 2) (by rwa [← pow_mul, ← pow_succ'])
      fun τ hτ => by simpa using small (τ ++ [b]) (by simp [hτ])
    have varying : 𝔼 Y, localVariance L G Y * w Y ≤ 20 * y ^ 2 * p ^ 2 * 𝔼 Y, G Y ^ 2 := by
      grw [← grows, ← sum_derivative_le lower (by positivity) hL eigen]
      simp only [localVariance, variance_eq_sum_fourierWeight, Finset.sum_mul, Law.ex_sum, le_refl]
    -- A point is steady, or else `G` is bounded there by its local variance.
    have split (Y) : G Y ^ 2 * w Y ≤
        (if localVariance L G Y ≤ 2 * y * G Y ^ 2 then G Y else 0) ^ 2 + localVariance L G Y * w Y / (2 * y) := by
      have := w0 Y
      split_ifs with hY
      · exact le_add_of_le_of_nonneg (by grw [w1 Y, mul_one]) (by unfold localVariance; positivity)
      · grw [← not_le.1 hY]
        exact le_of_eq (by field)
    rw [hp] at eigen ⊢
    calc 𝔼 Y, G Y ^ 2 * w Y ≤ 4 * (2 * y) * p ^ 2 * (𝔼 Y, G Y ^ 2) + 20 * y ^ 2 * p ^ 2 * (𝔼 Y, G Y ^ 2) / (2 * y) := by
          grw [Law.ex_mono _ split, Law.ex_add, Law.ex_div_const, mean_steady_le two_le (by positivity) eigen, varying]
      _ = 18 * y * p ^ 2 * 𝔼 Y, G Y ^ 2 := by field
      _ ≤ _ := by gcongr; norm_num

end SearchToDecision.Cancellation
