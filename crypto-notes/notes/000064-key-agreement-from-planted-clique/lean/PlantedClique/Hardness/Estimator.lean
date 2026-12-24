import PlantedClique.Contiguity.Filtering
import PlantedClique.Signals.Scrambling
import Shared.LinearAlgebra.GrowthTactic

/-!
# From a correlation to an estimate (Step 1 of Theorem 10.9 and of Lemma 14.10)

We are given a test that is weakly correlated with a signed count, or with a contraction, on uniform signs. We want an
accurate estimate of that sum on an input with something planted in it. So we do to the test what Bob does to Eve.
Scrambling the input and applying the filter remove all its terms of low degree except the sum, and its terms of high
degree are small because the scrambled input is faint.

Both sums are cases of `placementSum`. There is an array for each `e : E`, its legs are the `d : D`, and the leg `d` of
`e` is attached to the summation index `node e d`.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Complexity Filter Finset

/-- For each `e : E`, an array of signs with one side of length `m` for each leg `d : D`. -/
abbrev SignArrays (E D : Type) (m : ℕ) : Type := E × (D → Fin m) → Bool

variable {U E D : Type} [Fintype U] [Fintype E] [Fintype D] [DecidableEq U] {m : ℕ} (node : E → D → U)

/-- The sum of products of arrays of signs, divided by the square root of its number of terms. -/
def signedSum (z : SignArrays E D m) : ℝ :=
  placementSum node (fun e c => sgn (z (e, c))) / √((m : ℝ) ^ Fintype.card U)

variable [DecidableEq D]

/-- Independent signs whose means are `θ` times a scrambled copy of `μ`. -/
def scrambled (θ : ℝ) (μ : E × (D → Fin m) → ℝ) : Law (SignArrays E D m) :=
  (unif (Scrambler U E D m)).bind fun ω => signs fun q => θ * scramble node ω (fun e c => μ (e, c)) q.1 q.2

/-- Scrambling independent signs is the same as scrambling their means. -/
theorem signs_bind_scrambled {θ : ℝ} {μ : E × (D → Fin m) → ℝ} (hθ : |θ| ≤ 1) (hμ : ∀ q, |μ q| ≤ 1) :
    ((signs μ).bind fun z => scrambled node θ fun q => sgn (z q)) = scrambled node θ μ := by
  refine (Law.bind_comm _ _ _).trans (Law.bind_congr _ fun ω => ?_)
  simp only [scramble, ← mul_assoc]
  refine signs_bind_signs_comp (fun q => by simpa [abs_mul, abs_prod] using hθ) hμ ?_
  rintro ⟨e, c⟩ ⟨e', c'⟩ same
  obtain ⟨rfl, points⟩ := Prod.mk.inj same
  exact congrArg _ (funext fun d => (ω.1 _).injective (congrFun points d))

/-- Weakening a scrambled copy multiplies its strength. -/
theorem weaken_scrambled {θ θ' : ℝ} {μ : E × (D → Fin m) → ℝ} (hθ : |θ| ≤ 1) (hθ' : |θ'| ≤ 1) (hμ : ∀ q, |μ q| ≤ 1) :
    weaken θ (scrambled node θ' μ) = scrambled node (θ * θ') μ := by
  simp only [scrambled, mul_assoc]
  refine weaken_bind_signs hθ fun ω _ q => ?_
  simpa [scramble, abs_mul, abs_prod] using mul_le_one₀ hθ' (abs_nonneg _) (hμ _)

/-! ## The estimate -/

/-- Send a scrambled copy of `z` to the test `f` as Bob sends a signal, and multiply its answer by Bob's output. -/
private def estimate (steps : ℕ) (r₀ θ : ℝ) (f : SignArrays E D m → ℝ) (z : SignArrays E D m) : ℝ :=
  (unif (Scrambler U E D m)).ex fun ω =>
    filtered steps r₀ f fun q => θ * scramble node ω (fun e c => sgn (z (e, c))) q.1 q.2

/-- This only permutes the input of the test and multiplies by random signs, which costs a constant factor in size. -/
private theorem tossable_estimate {Z : ℕ} {f : SignArrays E D m → ℝ} (test : Tossable Z f) (steps : ℕ)
    (r₀ θ : ℝ) : Tossable (4 * Z + 3) (estimate node steps r₀ θ f) := by
  refine .mix _ fun ω => .mix _ fun p => .mix _ fun b => .const_mul ?_ (by simp [abs_mul, abs_prod])
  simp only [scramble, ← mul_assoc]
  exact tossable_ex_signs test _ _

/-- On average over the scrambling, the part of `f` that is linear in every array is a multiple of the sum. -/
private theorem ex_linearPart_scramble (attached : ∀ u, ∃ e d, node e d = u) (θ : ℝ)
    (f : SignArrays E D m → ℝ) (z : SignArrays E D m) :
    ((unif _).ex fun ω => linearPart f fun q => θ * scramble node ω (fun e c => sgn (z (e, c))) q.1 q.2)
      = θ ^ Fintype.card E * corr f (signedSum node) * signedSum node z := by
  rw [corr, ← Law.ex_const_mul, ← Law.ex_mul_const]
  refine (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun y => ?_)
  -- For each input `y` of the test, this is the calculation of Lemma 7.3(a).
  have average := ex_prod_scramble node attached (fun e c => sgn (z (e, c))) fun e c => sgn (y (e, c))
  rw [← Real.mul_self_sqrt (pow_nonneg m.cast_nonneg (Fintype.card U))] at average
  simp only [dotProduct] at average
  simp only [mul_assoc θ, ← mul_sum, prod_mul_distrib, prod_const, card_univ, Law.ex_const_mul, average, signedSum]
  ring

/-- The factor with which the sum enters the estimate. -/
private def coefficient (steps : ℕ) (r₀ θ : ℝ) (f : SignArrays E D m → ℝ) : ℝ :=
  filterGain (Fintype.card E) steps r₀ * (θ ^ Fintype.card E * corr f (signedSum node))

/-- **Equation (10.1),** without the thinning and with the bound on its last term. If the scrambled input is faint, then
the estimate is nearly a multiple of the sum. -/
private theorem estimate_near (attached : ∀ u, ∃ e d, node e d = u) {steps : ℕ} (enough : Fintype.card E ≤ steps) :
    ∃ K : ℕ, ∀ (m Z : ℕ) (r₀ θ : ℝ) (f : SignArrays E D m → ℝ) (Q : Law (SignArrays E D m)), 2 ≤ Z →
      Fintype.card E * m ^ Fintype.card D ≤ Z → Tossable Z f → 0 ≤ r₀ → r₀ ≤ 1 → |θ| ≤ 1 →
      Faint (Z ^ K) (Q.bind fun z => scrambled node θ fun q => sgn (z q)) →
        (Q.ex fun z => |estimate node steps r₀ θ f z - coefficient node steps r₀ θ f * signedSum node z|)
          ≤ 3 * r₀ ^ (steps + 1) + 1 / Z := by
  obtain ⟨K, filtering⟩ := faint_filtered steps
  refine ⟨K, fun m Z r₀ θ f Q hZ few test nonneg le_one hθ faint => ?_⟩
  -- The means that are sent to the test, for the input `z` and the scrambling `ω`.
  let μ (z : SignArrays E D m) (ω : Scrambler U E D m) (q : E × (D → Fin m)) : ℝ :=
    θ * scramble node ω (fun e c => sgn (z (e, c))) q.1 q.2
  have bounded (z ω q) : |μ z ω q| ≤ 1 := by simpa [μ, scramble, abs_mul, abs_prod] using hθ
  calc _ ≤ Q.ex fun z => (unif _).ex fun ω =>
        |filtered steps r₀ f (μ z ω) - filterGain (Fintype.card E) steps r₀ * linearPart f (μ z ω)| := by
        refine Q.ex_mono fun z => le_of_eq_of_le ?_ (Law.abs_ex_le _ _)
        rw [Law.ex_sub, Law.ex_const_mul, ex_linearPart_scramble node attached, coefficient, mul_assoc, estimate]
    _ ≤ 3 * r₀ ^ (steps + 1) + 1 / Z := (Law.ex_prod _ _ _).ge.trans <|
        filtering E _ _ Z (Q.prod (unif _)) (fun w => μ w.1 w.2) f hZ (by simpa using few) (fun _ _ => bounded _ _)
          faint test steps r₀ enough (Nat.le_add_left _ _) nonneg le_one

/-! ## The choice of the filter, and of the scale -/

/-- A filter can shrink the remainder by any power `m ^ d` and still have a gain of at least `1 / m`. It starts at the
strength `m ^ (-1 / (k + 1))` and takes `(k + 1) d` steps. -/
private theorem exists_filter (k : ℕ) {d : ℕ} (pos : 0 < d) : ∃ steps ≥ k, ∀ᶠ m : ℕ in atTop, ∃ r₀ : ℝ,
    0 ≤ r₀ ∧ r₀ ≤ 1 ∧ 1 / m ≤ filterGain k steps r₀ ∧ r₀ ^ (steps + 1) ≤ 1 / (m : ℝ) ^ d := by
  let steps := (k + 1) * d
  refine ⟨steps, k.le_succ.trans (Nat.le_mul_of_pos_right _ pos), ?_⟩
  filter_upwards [eventually_ge_atTop ((2 ^ ((k + 2) * steps)) ^ (k + 1))] with m large
  obtain ⟨r₀, nonneg, root⟩ : ∃ r₀ : ℝ, 0 ≤ r₀ ∧ r₀ ^ (k + 1) = 1 / m :=
    ⟨_, by positivity, Real.rpow_inv_natCast_pow (by positivity) k.succ_ne_zero⟩
  -- One more factor `r₀` covers the constant that the steps lose.
  have small : r₀ ≤ 1 / 2 ^ ((k + 2) * steps) := by
    rw [← pow_le_pow_iff_left₀ nonneg (by positivity) k.succ_ne_zero, root, one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (mod_cast large)
  have le_one : r₀ ≤ 1 := small.trans (by bound)
  refine ⟨r₀, nonneg, le_one, le_trans ?_ (le_filterGain _ _ nonneg), ?_⟩
  · rw [← root, pow_succ, div_eq_mul_one_div]
    gcongr
  · grw [pow_succ, pow_mul, root, one_div_pow, le_one, mul_one]

/-- A test that is near `c h`, for a coefficient `c` of either sign and of size at least `1 / B`, gives one that is near
`h / B`. -/
private theorem exists_rescaled {X : Type} [Bits X] {Z : ℕ} {g : X → ℝ} (test : Tossable Z g) {B c : ℝ} (pos : 0 < B)
    (large : 1 / B ≤ |c|) : ∃ g', Tossable (Z + 1) g' ∧ ∀ (Q : Law X) (h : X → ℝ),
      (Q.ex fun x => |B * g' x - h x|) ≤ B * Q.ex fun x => |g x - c * h x| := by
  have hc : 0 < |c| := (one_div_pos.2 pos).trans_le large
  have nonzero : c ≠ 0 := abs_pos.1 hc
  have shrinks : |1 / B / c| ≤ 1 := by rwa [abs_div, div_le_one hc, abs_of_pos (one_div_pos.2 pos)]
  refine ⟨fun x => 1 / B / c * g x, test.const_mul shrinks, fun Q h => ?_⟩
  rw [← Law.ex_const_mul]
  refine Q.ex_mono fun x => ?_
  calc |B * (1 / B / c * g x) - h x| = |(g x - c * h x) / c| := congrArg _ (by field_simp)
    _ = 1 / |c| * |g x - c * h x| := by rw [abs_div, one_div_mul_eq_div]
    _ ≤ B * |g x - c * h x| := by grw [(one_div_le pos hc).1 large]

/-- **From a correlation to an estimate.** A test that is weakly correlated with the sum on uniform signs gives a
slightly larger one that is very nearly a multiple of the sum, on any input that is faint after scrambling. The size of
the new test and the multiple depend only on `C`, and not on the number of arrays. -/
theorem exists_estimator (attached : ∀ u, ∃ e d, node e d = u) (C A : ℕ) : ∃ C' : ℕ, ∀ᶠ m : ℕ in atTop,
    ∀ f : SignArrays E D m → ℝ, Tossable (m ^ C) f → 1 / (m : ℝ) ^ C ≤ |corr f (signedSum node)| →
    ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → 1 / m ≤ θ ^ Fintype.card E →
    ∃ g : SignArrays E D m → ℝ, Tossable (m ^ (C + 1)) g ∧ ∀ Q : Law (SignArrays E D m),
      Faint (m ^ C') (Q.bind fun z => scrambled node θ fun q => sgn (z q)) →
        (Q.ex fun z => |(m : ℝ) ^ (C + 2) * g z - signedSum node z|) ≤ 1 / (m : ℝ) ^ A := by
  -- All errors will be about `1 / m ^ d`.
  obtain ⟨d, precise, room⟩ : ∃ d, A + C + 2 < d ∧ Fintype.card D < d := ⟨A + C + Fintype.card D + 3, by omega⟩
  obtain ⟨steps, enough, filters⟩ := exists_filter (Fintype.card E) (Nat.zero_lt_of_lt room)
  obtain ⟨K, near⟩ := estimate_near node attached enough
  have estimates : ∀ᶠ m : ℕ in atTop, 0 < m ∧ 2 ≤ m ^ d ∧ 4 * m ^ C + 3 + 1 ≤ m ^ (C + 1) ∧
      Fintype.card E * m ^ Fintype.card D ≤ m ^ d ∧
      (m : ℝ) ^ (C + 2) * (3 * (1 / (m : ℝ) ^ d) + 1 / (m ^ d : ℕ)) ≤ 1 / (m : ℝ) ^ A := by growth
  refine ⟨d * K, ?_⟩
  filter_upwards [estimates, filters] with m ⟨hm, two, size, few, error⟩ ⟨r₀, nonneg, le_one, gain, weak⟩
  intro f test correlated θ low high strong
  -- The filter and the weakening each cost only a factor `m`.
  have large : 1 / (m : ℝ) ^ (C + 2) ≤ |coefficient node steps r₀ θ f| :=
    calc _ = 1 / (m : ℝ) * (1 / m * (1 / (m : ℝ) ^ C)) := by ring
      _ ≤ _ := by
        rw [coefficient, abs_mul, abs_mul]
        gcongr
        exacts [gain.trans (le_abs_self _), strong.trans (le_abs_self _)]
  obtain ⟨g, small, rescaled⟩ := exists_rescaled (tossable_estimate node test steps r₀ θ) (by positivity) large
  refine ⟨g, small.mono size, fun Q faint => ?_⟩
  have accurate := near m (m ^ d) r₀ θ f Q two few (test.mono (Nat.pow_le_pow_right hm (by omega))) nonneg le_one
    (by rwa [abs_of_nonneg low]) (by rwa [← pow_mul])
  grw [rescaled, accurate, weak, error]

end PlantedClique
