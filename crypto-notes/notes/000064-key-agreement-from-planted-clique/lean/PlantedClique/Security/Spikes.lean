import PlantedClique.Security.Contiguity
import PlantedClique.Security.TameVectors

/-!
# Spikes (Section 11.2)

Given the rest of the conversation, a party's first message is made from noise plus the *spike* ρ c φᵀ, where φ is a
signal and the secret vector `c` is tame. Then the whole spike is tame, with a norm well below 1, and so it is faint.

The paper proves Lemma 11.6 by a direct calculation of the low degrees of a spike. We do not follow it. Part (b) holds
for every contiguous law (`faint_of_contiguous`), and a weaker form of part (a) follows by trying a linear test.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Complexity Filter Finset Function Matrix

namespace Params

variable (L : Params) {E : Type} {j t : ℕ}

/-! ## A party's vector -/

/-- What the rounds leave of the law of a party's first vector, where the paper has a dominated distribution. -/
structure TameSecret (κ : Law (L.Dim t → ℝ)) : Prop where
  /-- The norm is `n` times that of noise of dimension m². The number of hidden sets does not grow with `n`. -/
  tame : L.Tame (10 ^ 5 * L.p ^ 2) (L.n * √L.m) κ
  /-- No entry is too large to be spread over `K` signs. -/
  bounded : ∀ c ∈ κ.support, ∀ i, |c i| ≤ √L.K

/-- The means of the signs Sg_K(ρ c). Each cell of a spike has these means, multiplied by the signal at that cell. -/
def column (c : L.Dim t → ℝ) (q : L.Dim t × Fin L.K) : ℝ := L.ρ * c q.1 / √L.K

variable {L} {κ : Law (L.Dim t → ℝ)}

/-- Multiplying by ρ scales the norm by ρ, and spreading each entry over `K` signs keeps it. -/
theorem Tame.spread {I : Type} [Fintype I] {Λ : ℝ} {μ : Law (I → ℝ)} (h : L.Tame j Λ μ) :
    L.Tame j (L.ρ * Λ) (μ.map fun x (q : I × Fin L.K) => L.ρ * x q.1 / √L.K) := by
  have scaled := h.scale L.ρ_pos.le fun _ => (abs_of_pos L.ρ_pos).le
  refine (scaled.outer (.pure fun _ : Fin L.K => (√L.K)⁻¹)).mono le_rfl (le_of_eq ?_)
  rw [l2Norm_const, Fintype.card_fin, Real.norm_of_nonneg (by positivity), mul_inv_cancel₀ L.sqrt_K_pos.ne', mul_one]

theorem TameSecret.abs_column_le (h : L.TameSecret κ) {c} (mem : c ∈ κ.support) (q) : |L.column c q| ≤ 1 / L.n ^ 5 := by
  grw [column, mul_div_assoc, abs_mul, abs_of_pos L.ρ_pos, abs_div_sqrt_le (h.bounded c mem q.1), mul_one, L.ρ_le]

/-! ## Spikes -/

variable (L)

/-- The places of the signs Sg_K(ρ c φᵀ) on one edge. There are `K` of them for each entry of `c` and each cell. -/
abbrev Slot (t : ℕ) : Type := (L.Dim t × L.Cell) × Fin L.K

/-- The means of these signs, on all edges together. -/
def spikeMeans (c : E → L.Dim t → ℝ) (φ : E → L.Cell → ℝ) : E × L.Slot t → ℝ :=
  fun (e, (i, cell), _) => L.ρ * (c e i * φ e cell) / √L.K

theorem card_slots_le (H : Pattern L.v) (ht : t ≤ L.R + 1) : Fintype.card (H.edges × L.Slot t) ≤ L.m ^ 206 := by
  rw [← Nat.cast_le (α := ℝ), Nat.cast_pow]
  crude [L.abs_card_edges_le H]

/-- A spike is specified by a tame law for the party's vector on each edge. -/
structure Spike (H : Pattern L.v) (t : ℕ) where
  secret : H.edges → Law (L.Dim t → ℝ)
  tame : ∀ e, L.TameSecret (secret e)

namespace Spike

variable {L} {H : Pattern L.v} (spike : L.Spike H t)

/-- **Definition 11.4,** without its factors n b_e. Draw the vectors and a signal independently, and form the means. -/
def means : Law (H.edges × L.Slot t → ℝ) := (Law.pi spike.secret).bind fun c => (H.signal L.m L.s).map (L.spikeMeans c)

/-- Each of the means is small. -/
theorem abs_means_le {μ} (mem : μ ∈ spike.means.support) (q) : |μ q| ≤ 1 / L.n ^ 5 := by
  simp only [means, Law.mem_support_bind, Law.mem_support_map] at mem
  obtain ⟨c, hc, φ, hφ, rfl⟩ := mem
  obtain ⟨e, ⟨i, cell⟩, r⟩ := q
  calc _ = |L.column (c e) (i, r)| * |φ e cell| := by rw [← abs_mul, spikeMeans, column]; exact congrArg _ (by ring)
    _ ≤ |L.column (c e) (i, r)| := mul_le_of_le_one_right (abs_nonneg _) (Pattern.abs_signal_le hφ e cell)
    _ ≤ _ := (spike.tame e).abs_column_le (Law.mem_support_pi.1 hc e) _

/-- The means are tame, because they come from a part of the tensor product of the vectors and the signal. -/
theorem means_tame : L.Tame (10 ^ 6 * L.p ^ 3) (1 / L.n ^ 5) spike.means := by
  have vectors := Tame.pi (by positivity) fun e => (spike.tame e).tame
  have product := vectors.outer (L.tame_signal H)
  -- Keep the entries in which the vector and the signal belong to the same edge.
  have same_edge := product.select (pick := fun ((e, i, cell) : H.edges × L.Dim t × L.Cell) => ((e, i), (e, cell)))
    fun _ _ _ => by grind
  exact (same_edge.spread.select (Equiv.prodAssoc _ _ _).symm.injective).mono (L.spike_sets_le H)
    (by rw [mul_one, ρ_mul_norm])

end Spike

/-- **Lemmas 11.5 and 11.6(b).** Spikes are faint. The constant in `Faint` is 3, where the paper has 2. -/
theorem spikes_faint (assumption : PlantedCliqueAssumption) (v C : ℕ) : ∀ᶠ L in large, L.v = v → ∀ t ≤ L.R + 1,
    ∀ (H : Pattern L.v) (spike : L.Spike H t), Faint (L.m ^ C) (spike.means.bind signs) := by
  obtain ⟨p, hp⟩ := exists_p v
  filter_upwards [faint_of_tame assumption v (10 ^ 6 * p ^ 3) 206 C] with L faint nodes t ht H spike
  obtain rfl := hp L nodes
  have := L.one_le_n
  have spare : 1 / (L.n : ℝ) ^ 5 ≤ 1 / L.n ^ 3 := by gcongr; norm_num
  exact faint nodes _ spike.means (L.card_slots_le H ht) (spike.means_tame.mono le_rfl spare)
    fun μ mem q => (spike.abs_means_le mem q).trans spare

end Params

/-! ## The mean of a party's vector is short -/

/-- A linear form in signs is a test, once it is scaled down. -/
theorem tossable_linearForm : ∃ K : ℕ, ∀ (I : Type) [Fintype I] (Z : ℕ) (w : I → ℝ), 2 ≤ Z → Fintype.card I ≤ Z →
    (∀ i, |w i| ≤ 1) → Tossable (Z ^ K) fun y : I → Bool => (∑ i, w i * sgn (y i)) / Z := by
  apply Exists.intro
  intro I _ Z w hZ few small
  refine Tossable.mono (EasyReal.tossable (by easy_rules) fun y => ?_) (by poly_size)
  have term (i : I) : |w i * sgn (y i)| ≤ 1 := by simpa using small i
  grw [abs_div, Nat.abs_cast, abs_sum_le_sum_abs, term, sum_const, nsmul_one, card_univ, few, div_self_le_one]

/-- If signs with random means are faint, then the average of these means is a short vector. Otherwise the linear test
in its direction would be large. -/
theorem Faint.mean_short : ∃ K : ℕ, ∀ (I : Type) [Fintype I] (Z : ℕ) (μ : Law (I → ℝ)), 2 ≤ Z → Fintype.card I ≤ Z →
    (∀ x ∈ μ.support, ∀ i, |x i| ≤ 1) → Faint (Z ^ K) (μ.bind signs) → (l2Norm fun i => μ.ex (· i)) ≤ 4 := by
  obtain ⟨K, linear⟩ := tossable_linearForm
  refine ⟨K + 1, fun I _ Z μ hZ few bounded faint => ?_⟩
  have pos : (0 : ℝ) < Z := Nat.cast_pos.2 (by omega)
  obtain ⟨w, hw⟩ : ∃ w : I → ℝ, ∀ i, μ.ex (· i) = w i := ⟨_, fun _ => rfl⟩
  let form (y : I → Bool) := (∑ i, w i * sgn (y i)) / Z
  have test : Tossable (Z ^ K) form := linear I Z w hZ few fun i =>
    hw i ▸ (μ.abs_ex_le _).trans (μ.ex_le_const_support fun x mem => bounded x mem i)
  -- Its size is proportional to the length of `w` on noise, but to the square of that length on our signs.
  have on_noise : normSq form = (l2Norm w / Z) ^ 2 := by
    simp only [form, normSq, div_pow, Law.ex_div_const, unif_pi, l2Norm_sq_real]
    rw [Law.ex_signs_sq sgn_sq (by simp [ex_unif_bool])]
  have quadratic : l2Norm w ^ 2 / Z ≤ (3 * l2Norm w + 1) / Z :=
    calc _ = (μ.bind signs).ex form := by
          simp only [form, Law.ex_bind, Law.ex_div_const, Law.ex_sum, Law.ex_const_mul, ex_signs_sgn, l2Norm_sq_real]
          simp only [μ.ex_congr_support fun x mem => clip_of_abs_le (bounded x mem _), hw, sq]
      _ ≤ (μ.bind signs).ex fun y => |form y| := Law.ex_mono _ fun _ => le_abs_self _
      _ ≤ 3 * √(normSq form) + 1 / (Z ^ (K + 1) : ℕ) := faint _ (test.mono (Nat.pow_le_pow_right (by omega) K.le_succ))
      _ ≤ _ := by
          rw [on_noise, Real.sqrt_sq (by positivity), add_div, mul_div_assoc]
          gcongr
          exact Nat.le_self_pow K.succ_ne_zero Z
  simp only [hw]
  nlinarith only [(div_le_div_iff_of_pos_right pos).1 quadratic, sq_nonneg (l2Norm w - 4)]

namespace Params

/-- The average of a column over a random vector `c`. Its length is that of the mean of ρ c. -/
def meanColumn (L : Params) {t : ℕ} (κ : Law (L.Dim t → ℝ)) (q : L.Dim t × Fin L.K) : ℝ := κ.ex fun c => L.column c q

/-- **Lemma 11.6(a),** in a weaker form: the mean of ρ c has length at most 4 / n², because even n² ρ c is faint. The
paper's bound is n ^ (-7 / 2), and needs no assumption. -/
theorem meanColumn_short (assumption : PlantedCliqueAssumption) (v : ℕ) : ∀ᶠ L in large, L.v = v → ∀ t ≤ L.R + 1,
    ∀ κ : Law (L.Dim t → ℝ), L.TameSecret κ → l2Norm (L.meanColumn κ) ≤ 4 / L.n ^ 2 := by
  obtain ⟨p, hp⟩ := exists_p v
  obtain ⟨C, short⟩ := Faint.mean_short
  filter_upwards [faint_of_tame assumption v (10 ^ 5 * p ^ 2) 206 (206 * C)] with L faint nodes t ht κ secret
  obtain rfl := hp L nodes
  -- A column has five factors `n` to spare, and faintness needs only three.
  let means := κ.map fun c q => L.n ^ 2 * L.column c q
  have spare : (L.n : ℝ) ^ 2 * (1 / L.n ^ 5) = 1 / L.n ^ 3 := by field_simp
  have tame : L.Tame (10 ^ 5 * L.p ^ 2) (1 / L.n ^ 3) means := by
    rw [← spare, ← ρ_mul_norm]
    exact secret.tame.spread.scale (sq_nonneg (L.n : ℝ)) fun _ => (abs_sq _).le
  have small (x) (mem : x ∈ means.support) (q) : |x q| ≤ 1 / L.n ^ 3 := by
    obtain ⟨c, drawn, rfl⟩ := Law.mem_support_map.1 mem
    grw [abs_mul, abs_sq, secret.abs_column_le drawn q, spare]
  -- So these means are faint, and their average has length at most 4.
  have few : Fintype.card (L.Dim t × Fin L.K) ≤ L.m ^ 206 := by rw [← Nat.cast_le (α := ℝ), Nat.cast_pow]; crude
  have length : (l2Norm fun q => means.ex (· q)) ≤ 4 :=
    short _ (L.m ^ 206) means (L.two_le_m_pow (by norm_num)) few
      (fun x mem q => (small x mem q).trans (L.one_div_n_pow_le_one 3))
      (pow_mul L.m _ _ ▸ faint nodes _ means few tame small)
  rw [le_div_iff₀' (by positivity), ← abs_sq (L.n : ℝ), ← l2Norm_real_smul]
  exact le_of_eq_of_le (congrArg _ (funext fun q => (κ.ex_const_mul _ _).symm)) length

end Params

end PlantedClique
