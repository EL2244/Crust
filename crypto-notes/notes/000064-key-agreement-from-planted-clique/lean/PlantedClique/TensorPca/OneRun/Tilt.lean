import PlantedClique.TensorPca.OneRun.NullRun

/-!
# Bob's reply tilts the first subspace

Bob's reply is a faint spike `d ξᵀ` in noise. So its polar factor `F` sends `ξ` to a vector with a large component
`θ √M` along `d`, where `θ` is of the order of his strength. This tilt is how his signal reaches the last numbers.

Its size is found in `Turns/Alignment`, for a fixed direction `d`. Here we average over `d`, and put in the parameters
of the protocol.
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Filter Finset Matrix MeasureTheory

variable {k n t : ℕ} {s Q : ℝ}

/-- The number `⟨d, F ξ⟩`, where `F` is the polar factor of the reply `X`. -/
def tilt : Vec n (t + 1) × Vec n t × Wide n t → ℝ := fun (ξ, d, X) => d ⬝ᵥ polar X *ᵥ ξ

@[fun_prop] theorem measurable_tilt : Measurable (tilt (n := n) (t := t)) := by unfold tilt; fun_prop

theorem l2Norm_polar_mulVec_le (X : Wide n t) (ξ : Vec n (t + 1)) : l2Norm (polar X *ᵥ ξ) ≤ l2Norm ξ :=
  (l2Norm_mulVec_le _ _).trans (mul_le_of_le_one_left (l2Norm_nonneg _) (opNorm_polar_le X))

/-! ## Averaging over Bob's direction -/

/-- Given Bob's direction, the law of the tilt is `alignment`. -/
private theorem ex_tilt {φ : ℝ → ℝ} (hφ : Measurable φ)
    (integrable : Integrable (fun p => φ (tilt p)) (reply n t s).toMeasure) :
    ((reply n t s).ex fun p => φ (tilt p))
      = (sphere _).ex fun d : Vec n t => (alignment (Fin (n ^ (t + 1))) s d).ex φ := by
  have law : (reply n t s).map tilt = (sphere _).bind fun d : Vec n t => alignment (Fin (n ^ (t + 1))) s d := by
    simp only [alignment, reply, withNoise]
    flatten
    exact Random.bind_comm _ _
  replace integrable := (integrable_map_measure hφ.aestronglyMeasurable measurable_tilt.aemeasurable).2 integrable
  rw [← Random.toMeasure_map _ measurable_tilt, law] at integrable
  rw [← Random.ex_map _ measurable_tilt hφ, law, Random.ex_bind _ integrable (by unfold alignment; fun_prop) hφ]

/-- The tilt is at most `|ξ|`, so it has a mean square. -/
private theorem memLp_tilt [NeZero n] : MemLp tilt 2 (reply n t s).toMeasure := by
  rw [memLp_two_iff_integrable_sq measurable_tilt.aestronglyMeasurable]
  refine (reply_length.of_le (ae_reply.mono fun (ξ, d, X) ⟨hd, _⟩ => ?_)).integrable
  grw [abs_pow, tilt, abs_dotProduct_le, hd, one_mul, l2Norm_polar_mulVec_le]

/-- If the tilt has the mean `Q` and a variance of at most `n` for each direction, then it has them on the whole. -/
private theorem tilt_of_alignment [NeZero n] (aligned : ∀ d : Vec n t, l2Norm d = 1 →
    (alignment (Fin (n ^ (t + 1))) s d).ex (fun x => x) = Q ∧
      ((alignment (Fin (n ^ (t + 1))) s d).ex fun x => (x - Q) ^ 2) ≤ n) :
    (reply n t s).ex tilt = Q ∧ (reply n t s).MeanLE (fun p => (tilt p - Q) ^ 2) n := by
  have mean : Integrable tilt (reply n t s).toMeasure := memLp_tilt.integrable one_le_two
  have variance : Integrable (fun p => (tilt p - Q) ^ 2) (reply n t s).toMeasure :=
    (memLp_tilt.sub (memLp_const Q)).integrable_sq
  refine ⟨?_, .of_nonneg variance (fun _ => sq_nonneg _) ?_⟩
  · rw [ex_tilt (φ := fun x => x) measurable_id mean,
      Random.ex_congr_ae (ae_sphere.mono fun d hd => (aligned d hd).1), Random.ex_const]
  · rw [ex_tilt (φ := fun x => (x - Q) ^ 2) (by fun_prop) variance]
    refine le_of_abs_le (Random.MeanLE.abs_ex_le (.of_bounded ?_ (by unfold alignment; fun_prop)))
    exact ae_sphere.mono fun d hd => (abs_of_nonneg (Random.ex_nonneg _ fun _ => sq_nonneg _)).trans_le (aligned d hd).2

/-! ## The parameters of the protocol -/

/-- The mean of the tilt, divided by `√M`. It is the paper's `θ`. -/
def bobGain (k n : ℕ) : ℝ := (reply n (turnCount k) (bobStrength k n / 3)).ex tilt / sqrtM k n

/-- The number `θ` is of the order of `r'`, and the tilt is `θ √M` up to an error of about `√n`. -/
structure Tilts (k n : ℕ) : Prop where
  low : bobStrength k n / 6 ≤ bobGain k n
  high : bobGain k n ≤ bobStrength k n
  variance : (reply n (turnCount k) (bobStrength k n / 3)).MeanLE (fun p => (tilt p - bobGain k n * sqrtM k n) ^ 2) n

theorem Tilts.nonneg [NeZero n] (h : Tilts k n) : 0 ≤ bobGain k n := by linarith [h.low, bobStrength_pos k n]

/-- Bob's reply is faint, but strong enough for the tilt to stand out. -/
private theorem reply_strength [NeZero k] (hn : 3 ≤ n) :
    bobStrength k n / 3 ≤ 1 / n ∧ n ≤ bobStrength k n / 3 * sqrtM k n := by
  have : NeZero n := ⟨by omega⟩
  have three : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hk := NeZero.pos k
  constructor
  · calc bobStrength k n / 3 ≤ bobStrength k n := div_le_self (bobStrength_pos k n).le (by norm_num)
      _ ≤ 1 / (n : ℝ) ^ 1 := inverse_pow_le n (by omega)
      _ = 1 / n := by rw [pow_one]
  · rw [sqrtM_eq, bobStrength, div_div, one_div, le_inv_mul_iff₀ (by positivity)]
    calc (n : ℝ) ^ (4 * k) * 3 * n ≤ (n : ℝ) ^ (4 * k) * n * n := by gcongr
      _ = (n : ℝ) ^ (4 * k + 2) := by ring
      _ ≤ (n : ℝ) ^ (45 * k ^ 2) := pow_le_pow_right₀ (one_le_cast n) (by nlinarith only [hk])

/-- **Lemma 14.8(d),** in a weaker form that is enough. The paper has `θ = (1 + o(1)) r' / 3`, and an error of `O(1)` in
every moment. -/
theorem reply_tilts (k : ℕ) [NeZero k] : ∀ᶠ n : ℕ in atTop, Tilts k n := by
  filter_upwards [alignment_concentrates (turnCount k), eventually_ge_atTop 3] with n concentrates hn
  have : NeZero n := ⟨by omega⟩
  have pos := bobStrength_pos k n
  rw [sqrt_rows] at concentrates
  obtain ⟨faint, strong⟩ := reply_strength (k := k) hn
  obtain ⟨θ, low, high, aligned⟩ := concentrates _ faint strong
  obtain ⟨mean, variance⟩ := tilt_of_alignment aligned
  obtain rfl : bobGain k n = θ := by rw [bobGain, mean, mul_div_cancel_right₀ _ (sqrtM_pos k n).ne']
  exact ⟨by linarith, by linarith, variance⟩

end PlantedClique.Pca
