import Shared.Probability.Fourier.Abelian

/-!
# Gowers norms on a finite abelian group

`U2 f` is the fourth power of the `U²` norm and `U3 f` is the eighth power of the `U³` norm.
-/

noncomputable section

namespace PolynomialFactoring

open BigOperators Classical ComplexConjugate Finset

variable {V : Type} [AddCommGroup V] {f g u v : V → ℂ}

/-- The multiplicative derivative. -/
def Δ (t : V) (f : V → ℂ) (x : V) : ℂ := f (x + t) * conj (f x)

theorem Δ_mul (t : V) (f g : V → ℂ) : Δ t (fun x => f x * g x) = fun x => Δ t f x * Δ t g x :=
  funext fun x => by simp only [Δ, map_mul]; ring

theorem norm_Δ_le (hf : ∀ x, ‖f x‖ ≤ 1) (t x : V) : ‖Δ t f x‖ ≤ 1 := by
  rw [Δ, norm_mul, Complex.norm_conj]
  exact mul_le_one₀ (hf _) (norm_nonneg _) (hf _)

theorem mul_conj_of_norm {z : ℂ} (h : ‖z‖ = 1) : z * conj z = 1 := by simp [Complex.mul_conj', h]

theorem norm_mul_sq_le {y z : ℂ} (h : ‖y‖ ≤ 1) : ‖y * z‖ ^ 2 ≤ ‖z‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_mul y z ▸ mul_le_of_le_one_left (norm_nonneg _) h) 2

variable [Fintype V]

def U2 (f : V → ℂ) : ℝ := 𝔼 t, ‖𝔼 x, Δ t f x‖ ^ 2

def U3 (f : V → ℂ) : ℝ := 𝔼 t, U2 (Δ t f)

theorem U2_nonneg (f : V → ℂ) : 0 ≤ U2 f := expect_nonneg fun _ _ => sq_nonneg _

theorem Δ_char (t : V) (ξ : AddChar V ℂ) : Δ t (fun x => ξ x) = fun _ => ξ t :=
  funext fun x => by rw [Δ, ← AddChar.map_sub_eq_mul_conj, add_sub_cancel_left]

/-! ## Means -/

section
variable {ι : Type} [Fintype ι]

theorem conj_mean (f : ι → ℂ) : conj (𝔼 x, f x) = 𝔼 x, conj (f x) := by simp [Fintype.expect_eq_sum_div_card]

theorem sq_mean_le (f : ι → ℝ) : (𝔼 x, f x) ^ 2 ≤ 𝔼 x, f x ^ 2 := by
  simpa only [expect_eq_sum_div_card] using sum_div_card_sq_le_sum_sq_div_card

theorem norm_mean_sq_le (f : ι → ℂ) : ‖𝔼 x, f x‖ ^ 2 ≤ 𝔼 x, ‖f x‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K := ℂ)) 2).trans (sq_mean_le _)
end

theorem mean_shift (a : V) (f : V → ℂ) : 𝔼 x, f (x + a) = 𝔼 x, f x :=
  Fintype.expect_equiv (.addRight a) _ _ fun _ => rfl

theorem mean_reflect (a : V) (f : V → ℂ) : 𝔼 x, f (a - x) = 𝔼 x, f x :=
  Fintype.expect_equiv (.subLeft a) _ _ fun _ => rfl

theorem mean_mul_mean (f g : V → ℂ) : (𝔼 x, f x) * (𝔼 x, g x) = 𝔼 t, 𝔼 x, f (x + t) * g x := by
  rw [expect_comm, mul_expect]
  refine expect_congr rfl fun x _ => ?_
  rw [← expect_mul, ← mean_shift x f]
  simp only [add_comm]

theorem norm_mean_sq (f : V → ℂ) : ((‖𝔼 x, f x‖ ^ 2 : ℝ) : ℂ) = 𝔼 t, 𝔼 x, Δ t f x := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', conj_mean, mean_mul_mean]
  rfl

theorem norm_mean_le (hf : ∀ x, ‖f x‖ ≤ 1) : ‖𝔼 x, f x‖ ≤ 1 :=
  (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty fun x _ => hf x)

/-- A real number that is a mean is at most the root mean square. -/
theorem sq_le_of_eq_mean {r : ℝ} (h : (r : ℂ) = 𝔼 x, f x) : r ^ 2 ≤ 𝔼 x, ‖f x‖ ^ 2 := by
  simpa only [← h, Complex.norm_real, Real.norm_eq_abs, sq_abs] using norm_mean_sq_le f

/-- If `u` is an average of functions that hardly correlate with `g`, then `u` hardly does. -/
theorem norm_mean_le_of_average {ι : Type} {s : Finset ι} {w : ι → V → ℂ} {ε : ℝ} (nonempty : s.Nonempty)
    (average : ∀ x, ∑ i ∈ s, w i x = #s * u x) (small : ∀ i ∈ s, ‖𝔼 x, w i x * g x‖ ≤ ε) : ‖𝔼 x, u x * g x‖ ≤ ε := by
  have : (#s : ℂ) * (𝔼 x, u x * g x) = ∑ i ∈ s, 𝔼 x, w i x * g x := by
    simp only [← expect_sum_comm, mul_expect, ← sum_mul, average, mul_assoc]
  have le := (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ small)
  rw [← this, norm_mul, Complex.norm_natCast, nsmul_eq_mul] at le
  exact le_of_mul_le_mul_left le (Nat.cast_pos.2 nonempty.card_pos)

/-- Two uses of the Cauchy–Schwarz inequality remove a bounded function of each variable. -/
theorem box_inequality (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ y, ‖v y‖ ≤ 1) (G : V → V → ℂ) :
    ‖𝔼 y, 𝔼 x, v y * (u x * G x y)‖ ^ 4 ≤ 𝔼 d, 𝔼 x, ‖𝔼 y, Δ d (G · y) x‖ ^ 2 := by
  have first : ‖𝔼 y, 𝔼 x, v y * (u x * G x y)‖ ^ 2 ≤ 𝔼 y, ‖𝔼 x, u x * G x y‖ ^ 2 :=
    (norm_mean_sq_le _).trans (expect_le_expect fun y _ => by rw [← mul_expect]; exact norm_mul_sq_le (hv y))
  have expand : ((𝔼 y, ‖𝔼 x, u x * G x y‖ ^ 2 : ℝ) : ℂ) = 𝔼 d, 𝔼 x, Δ d u x * 𝔼 y, Δ d (G · y) x := by
    simp only [Complex.ofReal_expect, norm_mean_sq, Δ_mul, mul_expect]
    exact (expect_comm ..).trans (expect_congr rfl fun _ _ => expect_comm ..)
  rw [show 4 = 2 * 2 from rfl, pow_mul]
  exact ((pow_le_pow_left₀ (sq_nonneg _) first 2).trans (sq_le_of_eq_mean expand)).trans <| expect_le_expect fun d _ =>
    (norm_mean_sq_le _).trans (expect_le_expect fun x _ => norm_mul_sq_le (norm_Δ_le hu d x))

/-! ## The two norms -/

theorem U2_eq (f : V → ℂ) : (U2 f : ℂ) = 𝔼 t, 𝔼 s, 𝔼 x, Δ s (Δ t f) x := by
  simp only [U2, Complex.ofReal_expect, norm_mean_sq]

theorem norm_mean_le_U2 (f : V → ℂ) : ‖𝔼 x, f x‖ ^ 4 ≤ U2 f :=
  (pow_mul _ 2 2).trans_le (sq_le_of_eq_mean (norm_mean_sq f))

theorem norm_mean_le_U3 (f : V → ℂ) : ‖𝔼 x, f x‖ ^ 8 ≤ U3 f :=
  (pow_mul _ 4 2).trans_le <| (pow_le_pow_left₀ (by positivity) (norm_mean_le_U2 f) 2).trans <|
    (sq_mean_le _).trans (expect_le_expect fun _ _ => (pow_mul _ 2 2).symm.trans_le (norm_mean_le_U2 _))

theorem U2_char_mul {c : ℂ} (hc : ‖c‖ = 1) (ξ : AddChar V ℂ) (f : V → ℂ) : U2 (fun x => c * ξ x * f x) = U2 f := by
  have (t x : V) : Δ t (fun _ => c) x = 1 := mul_conj_of_norm hc
  simp only [U2, Δ_mul, Δ_char, this, one_mul, ← mul_expect, norm_mul, AddChar.norm_apply]

theorem U3_shift (a : V) (f : V → ℂ) : U3 (fun x => f (x + a)) = U3 f := by
  refine expect_congr rfl fun t _ => expect_congr rfl fun s _ => ?_
  rw [← mean_shift a (Δ s (Δ t f))]
  simp only [Δ, add_right_comm _ a]

/-- The inverse theorem for the `U²` norm. -/
theorem exists_char (hf : ∀ x, ‖f x‖ ≤ 1) : ∃ ξ : AddChar V ℂ, U2 f ≤ ‖𝔼 x, f x * conj (ξ x)‖ ^ 2 := by
  have mean (g : V → ℂ) (ω : AddChar V ℂ) : AddChar.coeff g ω = 𝔼 x, g x * conj (ω x) :=
    (Fintype.expect_eq_sum_div_card _).symm
  have parseval (g : V → ℂ) : ∑ ω, ‖AddChar.coeff g ω‖ ^ 2 = 𝔼 x, ‖g x‖ ^ 2 := by
    rw [AddChar.parseval, ex_unif, Fintype.expect_eq_sum_div_card]
  obtain ⟨ξ, -, largest⟩ := exists_max_image univ (fun ξ => ‖AddChar.coeff f ξ‖ ^ 2) ⟨1, mem_univ _⟩
  have coeff (ω : AddChar V ℂ) : AddChar.coeff (fun t => 𝔼 x, Δ t f x) ω = (‖AddChar.coeff f ω‖ ^ 2 : ℝ) := by
    simp only [mean, norm_mean_sq, ← AddChar.map_neg_eq_conj, ← AddChar.inv_apply, Δ_mul, Δ_char, ← expect_mul]
  have total : ∑ ω, ‖AddChar.coeff f ω‖ ^ 2 ≤ 1 :=
    (parseval f).trans_le (expect_le univ_nonempty fun x _ => pow_le_one₀ (norm_nonneg _) (hf x))
  refine ⟨ξ, ?_⟩
  rw [← mean, U2, ← parseval]
  refine le_trans ?_ (mul_le_of_le_one_right (sq_nonneg _) total)
  rw [mul_sum]
  refine sum_le_sum fun ω h => ?_
  rw [coeff, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (largest ω h) (sq_nonneg _)

/-- If `f` has a small `U³` norm, then its product with most shifts of a bounded function has a small `U²` norm. -/
theorem mean_U2_shift_mul_le (hg : ∀ x, ‖g x‖ ≤ 1) (f : V → ℂ) : (𝔼 t, U2 (fun x => g (x + t) * f x)) ^ 2 ≤ U3 f := by
  have shift (r t : V) (g : V → ℂ) : Δ r (fun x => g (x + t)) = fun x => Δ r g (x + t) :=
    funext fun x => by simp only [Δ, add_right_comm x r]
  have expand : ((𝔼 t, U2 (fun x => g (x + t) * f x) : ℝ) : ℂ) =
      𝔼 r, 𝔼 s, (𝔼 x, Δ s (Δ r g) x) * 𝔼 x, Δ s (Δ r f) x := by
    simp only [Complex.ofReal_expect, U2_eq, Δ_mul, shift _ _ g, shift _ _ (Δ _ g), mean_mul_mean]
    exact (expect_comm ..).trans (expect_congr rfl fun _ _ => expect_comm ..)
  exact (sq_le_of_eq_mean expand).trans <| expect_le_expect fun r _ =>
    (norm_mean_sq_le _).trans (expect_le_expect fun s _ => norm_mul_sq_le (norm_mean_le (norm_Δ_le (norm_Δ_le hg r) s)))

end PolynomialFactoring
