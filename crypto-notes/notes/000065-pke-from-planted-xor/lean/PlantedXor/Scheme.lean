import PlantedXor.NoisyRows
import PlantedXor.Scheme.Range
import PlantedXor.Scheme.Running

/-!
# The theorems of Section 10

`noisyRows_alike` connects a noisy sum of rows to a uniform array by a sequence of hybrids. Using it twice does the same
for a public key with a ciphertext, and using it once for MinRank. Each of these sequences is then read in three ways: with
concrete bounds, for circuits of polynomial size, and for algorithms without advice.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter

variable {δ : ℝ}

/-- The three laws of Theorems 10.1 to 10.3 are connected to uniform ones, for matrices with `l` digits. -/
structure ConnectedToUniform (δ : ℝ) (l : ℕ) : Prop where
  rows : ConnectedAt δ l (fun x => noisyRows x.n x.J (x.J + 1) x.t x.r) fun _ => unif _
  view : ∀ μ, ConnectedAt δ l (fun x => (scheme x.n x.r (fixedWeight x.J x.t)).view fun _ => μ) fun _ => unif _
  minRank : ConnectedAt δ l (fun x => minRank x.n x.K x.r) fun _ => unif _

theorem eventually_connectedToUniform (δ : ℝ) : ∀ᶠ l in atTop, ConnectedToUniform δ l := by
  have two := two_le_ratio δ
  filter_upwards [noisyRows_alike (ratio δ) (68 * ratio δ) 3 (by omega)] with l alike
  -- There may be more than `J` rows, and they may have fewer than `J + 1` members.
  have rows (J m : Tabled δ (topFor δ l) (Covered (ratio δ) l) → ℕ) (hJ : PTime code J) (hm : PTime code m)
      (more : ∀ a, a.sizes.J ≤ a.sizes.K → a.sizes.J ≤ J a) (fewer : ∀ a, m a ≤ a.sizes.J + 1) :=
    alike _ _ J m _ _ (lt_topFor δ l) Tabled.ptime_n hJ hm Tabled.ptime_t Tabled.ptime_r <|
      (eventually_le_u 2).mono fun a large =>
        let ⟨side, members, count, weight, rank, le⟩ := a.good large
        ⟨side, (fewer a).trans members, count.trans (more a le), fun w => a.summands_le_weight w,
          weight.trans (more a le), rank⟩
  have columns := rows _ (fun a => a.sizes.J + 1) Tabled.ptime_J Tabled.ptime_J.succ (fun _ _ => le_rfl) fun _ => le_rfl
  exact ⟨columns,
    view_alike Tabled.ptime_n Tabled.ptime_J Tabled.ptime_t Tabled.ptime_r
      (rows _ _ Tabled.ptime_J Tabled.ptime_J (fun _ _ => le_rfl) fun _ => Nat.le_succ _) columns,
    minRank_alike Tabled.ptime_n Tabled.ptime_K
      (rows _ _ Tabled.ptime_K (.const 1) (fun _ le => le) fun _ => Nat.succ_pos _)⟩

/-- Some number of digits is large enough for the proof, and fits the range of the statements. -/
theorem exists_digits (pos : 0 < δ) (lt : δ < 1) : ∃ l, (∃ γ, Fits δ γ l) ∧ ConnectedToUniform δ l :=
  ((frequently_fits pos lt).and_eventually (eventually_connectedToUniform δ)).exists

/-- **Theorem 10.2, correctness.** -/
theorem never_errs : NeverErrs := fun _ _ _ _ le low =>
  scheme_correct (fun _ mem => ((mem_support_fixedWeight le).1 mem).le) low

/-- **Theorem 10.2, running time.** -/
theorem runs_in_polynomial_time : RunsInPolynomialTime := fun _ _ _ hJ ht hr => exists_runs hJ.ptime ht.ptime hr.ptime

/-- **Theorems 10.1 to 10.3.** -/
theorem concrete_security : ConcreteSecurity := by
  intro δ pos lt
  obtain ⟨l, ⟨γ, fits⟩, h⟩ := exists_digits pos lt
  obtain ⟨C, rows, view, minRank⟩ :=
    ((fits.concrete h.rows).and ((eventually_all.2 fun μ => fits.concrete (h.view μ)).and (fits.concrete h.minRank))).exists
  refine ⟨γ, C, fits.pos, fits.small, ?_⟩
  filter_upwards [rows, eventually_all.2 view, minRank, eventually_gt_atTop 0]
    with n rows view minRank hn J t r S range lower upper hard
  have side := range.side_le_sq lt hn
  exact ⟨rows J t r J S range le_rfl side lower upper hard, fun μ => view μ J t r J S range le_rfl side lower upper hard,
    fun K hJ hK => minRank J t r K S range hJ hK lower upper hard⟩

/-- **Corollary 10.5.** -/
theorem uniform_security : UniformSecurity := by
  intro δ pos lt
  obtain ⟨l, ⟨γ, fits⟩, h⟩ := exists_digits pos lt
  obtain ⟨α, hα, half, rows, view, minRank⟩ := exists_exponent pos ((fits.uniformly h.rows).and
    ((eventually_all.2 fun μ => fits.uniformly (h.view μ)).and (fits.uniformly h.minRank)))
  refine ⟨α, γ, hα, half, fits.pos, fits.small, fun hard J t r range => ?_⟩
  have side : ∀ᶠ n in atTop, J n ≤ J n ∧ J n ≤ n ^ 2 :=
    (range.and (eventually_gt_atTop 0)).mono fun _ h => ⟨le_rfl, h.1.1.side_le_sq lt h.2⟩
  exact ⟨(rows hard J t r J range side).choose_spec, fun μ => (view μ hard J t r J range side).choose_spec,
    fun K hK => (minRank hard J t r K range hK).choose_spec⟩

/-- **Corollaries 10.4(b) and 10.5(a).** Encryptions of 0 and of 1 both look uniform, so they look alike. -/
theorem chosen_plaintext_security : ChosenPlaintextSecurity := by
  intro δ pos lt
  obtain ⟨l, ⟨γ, fits⟩, h⟩ := exists_digits pos lt
  obtain ⟨J, t, r, secret, runs, range⟩ := exists_runs_inRange fits.pos fits.small lt
  have side : ∀ᶠ n in atTop, J n ≤ J n ∧ J n ≤ n ^ 2 :=
    (range.and (eventually_gt_atTop 0)).mono fun _ h => ⟨le_rfl, h.1.1.side_le_sq lt h.2⟩
  obtain ⟨α, hα, half, view⟩ :=
    exists_exponent pos (eventually_all.2 fun μ => (fits.polynomially (h.view μ)).and (fits.uniformly (h.view μ)))
  have uniform hard μ := ((view μ).2 hard J t r J range side).choose_spec
  refine ⟨α, γ, hα, half, fits.pos, fits.small, J, t, r, secret, runs, range.mono fun _ h => h.1,
    fun hard => runs.cpa fun μ c => ?_,
    fun hard => ⟨runs.uniformly_hides (uniform hard), fun μ => runs.uniformly_uniform μ (uniform hard μ)⟩⟩
  filter_upwards [(view μ).1 hard c, range, side] with n uniform range side
  exact uniform _ _ _ _ range.1 range.2 side.1 side.2

end PlantedXor
