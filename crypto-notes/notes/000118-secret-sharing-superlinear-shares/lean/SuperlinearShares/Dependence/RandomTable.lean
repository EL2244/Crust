import SuperlinearShares.Dependence.Compression

/-!
# A random table forces dependence

This is the conclusion of Section 3. A table of `N` coin tosses is correlated with no record, because there are too
few records. The advantages in a scheme are correlated with the table. So they are described by no record, and by
`compression` the shares have dependence `Ω(log N)`.
-/

noncomputable section

namespace SuperlinearShares

open Finset Real
open scoped BigOperators

variable {T M U : Type} [Fintype T] [DecidableEq T] [Fintype M] [DecidableEq M] [Fintype U] [Nonempty U] {d : ℕ}

/-- A table rules on every coalition that has one party from each block of a set of the design. -/
abbrev Table (D : Design T M d) (U : Type) := ∀ k, (D.blocks k → U) → Bool

variable {D : Design T M d} {η κ B τ : ℝ}

/-- The table `χ` forces dependence `κ`. That is, let any variable `W` have been revealed, and let the advantage of
each coalition be `γ / 2` above a threshold if the table accepts it, and `γ / 2` below if not. Then the chosen shares
have average dependence at least `κ` given `W`. -/
def ForcesDependence (χ : Table D U) (γ κ : ℝ) : Prop :=
  ∀ ⦃Ω V β : Type⦄ (μ : Law Ω) (S : Ω → Bool) (X : T → U → Ω → V) (W : Ω → β), ∀ τ ∈ Set.Icc (0 : ℝ) 1,
    (∀ k i, γ / 2 ≤ sign (χ k i) * (advantage μ S (fun ω => (chosenShares X i ω, W ω)) - τ)) →
    κ ≤ (μ.map W).ex fun w => dependence (μ.cond (W · = w)) X

/-! ## Incompressible tables force dependence -/

variable (L : Type) [Fintype L] [Nonempty L]

/-- The entries `χ` have correlation at most `η` with the constant `-1` and with every record. This is the half of
Definition 10.10 that the proof uses. -/
def Incompressible (η B : ℝ) {k : M} (χ : (D.blocks k → U) → Bool) : Prop :=
  𝔼 i : D.blocks k → U, sign (χ i) * -1 ≤ η ∧
    ∀ r : Record D k U L, 𝔼 i : D.blocks k → U, sign (χ i) * r.decode η B i ≤ η

variable {L}

/-- Then they have little correlation with anything that a record describes. -/
theorem Incompressible.uncorrelated {k : M} {χ : (D.blocks k → U) → Bool} (h : Incompressible L η B χ) (hη : 0 ≤ η)
    {adv : (D.blocks k → U) → ℝ} {r : Record D k U L} {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (described : 𝔼 i : D.blocks k → U, |adv i - c * r.decode η B i| ≤ 4 * η) :
    𝔼 i : D.blocks k → U, sign (χ i) * (adv i - τ) ≤ 6 * η := by
  have split (i) : sign (χ i) * (adv i - τ) ≤
      |adv i - c * r.decode η B i| + c * (sign (χ i) * r.decode η B i) + τ * (sign (χ i) * -1) := by
    linarith [sign_mul_le_abs (χ i) (adv i - c * r.decode η B i)]
  refine (expect_le_expect fun i _ => split i).trans ?_
  rw [expect_add_distrib, expect_add_distrib, ← mul_expect, ← mul_expect]
  linarith [mul_le_mul_of_nonneg_left (h.2 r) hc.1, mul_le_mul_of_nonneg_left h.1 hτ.1,
    mul_le_of_le_one_left hη hc.2, mul_le_of_le_one_left hη hτ.2]

/-- The heart of Lemma 10.12, for one configuration. -/
theorem forcesDependence_of_incompressible [Nonempty M] {χ : Table D U} (good : ∀ k, Incompressible L η B (χ k))
    (hη : 0 < η) (hκ : 1 ≤ κ) (weights : exp (2 * (2 * κ) / η) ≤ B) (samples : B ^ 2 ≤ η ^ 2 * Fintype.card L)
    (many : κ ≤ η ^ 3 * Fintype.card M) : ForcesDependence χ (16 * η) (η * κ) := by
  intro Ω V β μ S X W τ hτ follows
  let correlation (ν : Law Ω) (k : M) : ℝ :=
    𝔼 i : D.blocks k → U, sign (χ k i) * (advantage ν S (chosenShares X i) - τ)
  have le_one (ν k) : correlation ν k ≤ 1 := expect_le univ_nonempty fun i _ => (sign_mul_le_abs _ _).trans <|
    abs_le.2 ⟨by linarith [advantage_nonneg ν S (chosenShares X i), hτ.2],
      by linarith [advantage_le_one ν S (chosenShares X i), hτ.1]⟩
  -- On average over `W`, the advantages are correlated with the table.
  have lower : 8 * η ≤ (μ.map W).ex fun w => 𝔼 k : M, correlation (μ.cond (W · = w)) k := by
    rw [ex_expect]
    refine le_expect univ_nonempty fun k _ => ?_
    rw [ex_expect]
    refine le_expect univ_nonempty fun i _ => ?_
    rw [Law.ex_const_mul, Law.ex_sub, Law.ex_const, ex_advantage_cond]
    linarith [follows k i]
  -- They cannot be so for a value of `W` that leaves the shares weakly dependent.
  have upper (ν : Law Ω) : 𝔼 k : M, correlation ν k ≤ 7 * η + dependence ν X / κ := by
    rw [expect_eq_ex_unif]
    rcases le_total κ (dependence ν X) with strong | weak
    · linarith [(unif M).ex_le_const (le_one ν), (one_le_div (by linarith)).2 strong]
    obtain ⟨exceptions, few, described⟩ := compression D hη weights samples ν S X (by linarith)
    have rare : (unif M).pr (· ∈ exceptions) ≤ η := by
      rw [pr_unif_mem, div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
      exact le_of_mul_le_mul_left (by linarith) (pow_pos hη 2)
    have := (unif M).ex_le_add_pr (bad := (· ∈ exceptions)) (c := 6 * η) (by linarith) (le_one ν) fun k hk =>
      have ⟨r, c, hc, near⟩ := described k hk
      (good k).uncorrelated hη.le hc hτ near
    linarith [div_nonneg (dependence_nonneg ν X) (zero_le_one.trans hκ)]
  have := lower.trans (Law.ex_mono _ fun w => upper _)
  rw [Law.ex_add, Law.ex_const, Law.ex_div_const] at this
  exact (le_div_iff₀ (by linarith)).1 (by linarith)

/-! ## Coin tosses are incompressible -/

/-- Hoeffding's inequality, for the correlation of coin tosses with one bounded function. -/
theorem pr_correlated_le {I : Type} [Fintype I] [Nonempty I] {g : I → ℝ} (bounded : ∀ i, |g i| ≤ B) (hη : 0 ≤ η) :
    ((unif (I → Bool)).pr fun χ => η < 𝔼 i : I, sign (χ i) * g i) ≤
      exp (-(η ^ 2 * Fintype.card I / (2 * B ^ 2))) := by
  have pos : (0 : ℝ) < Fintype.card I := Nat.cast_pos.2 Fintype.card_pos
  have hoeffding := Law.hoeffding_centered (fun _ : I => unif Bool) univ (fun i b => sign b * g i) (c := fun _ => B)
    (v := Fintype.card I * B ^ 2) (t := η * Fintype.card I) (fun i _ => by simp [ex_unif_bool])
    (fun i _ b => by simpa [abs_mul] using bounded i) (by simp) (mul_nonneg hη pos.le)
  rw [unif_fun]
  refine ((Law.pr_mono _ fun χ h => ?_).trans hoeffding).trans_eq ?_
  · exact ((lt_div_iff₀ pos).1 (h.trans_eq (Fintype.expect_eq_sum_div_card _))).le
  · congr 2
    field_simp

/-- A union bound over the records. -/
theorem pr_compressible_le (k : M) (hη : 0 ≤ η) (hB : 1 ≤ B) :
    ((unif ((D.blocks k → U) → Bool)).pr fun χ => ¬Incompressible L η B χ) ≤
      (1 + Nat.card (Record D k U L)) * exp (-(η ^ 2 * Fintype.card U ^ d / (2 * B ^ 2))) := by
  classical
  have entries : (Fintype.card U : ℝ) ^ d = Fintype.card (D.blocks k → U) := by
    rw [Fintype.card_fun, Fintype.card_coe, D.card_blocks, Nat.cast_pow]
  simp only [Incompressible, not_and_or, not_forall, not_le]
  rw [entries, add_mul, one_mul, Nat.card_eq_fintype_card]
  exact (Law.pr_or_le _ _ _).trans <| add_le_add (pr_correlated_le (fun _ => by simpa using hB) hη)
    (Law.pr_exists_le_card_mul_const _ fun r => pr_correlated_le (r.abs_decode_le (by linarith)) hη)

/-- What the argument needs of the accuracy `η`, the number `M` of sets in the design, and the number `N` of
coalitions in each. The sets must outnumber the corrections, but be few enough to keep the records short. -/
structure Proportions (η M N : ℝ) : Prop where
  pos : 0 < η
  le_one : η ≤ 1
  large : 64 ≤ η * log N
  many_sets : log N ≤ 64 * η ^ 2 * M
  few_sets : (32 * M / η ^ 6) ^ 8 ≤ N

/-- With `N = B¹⁶` and about `B² / η²` samples, a record has about `B¹²` bits, and a correlation has probability about
`exp (-B¹⁴)`. -/
theorem union_bound_small {m l : ℝ} (hη : 0 < η) (hη' : η ≤ 1) (hB : 1 ≤ B) (hm : 0 ≤ m) (hl : 0 ≤ l)
    (samples : l ≤ B ^ 2 / η ^ 2 + 1) (few : 32 * m ≤ B ^ 2 * η ^ 6) (many : 1 ≤ η * m) :
    m * ((1 + exp (2 * l ^ 2 * (m * B ^ 8))) * exp (-(η ^ 2 * B ^ 16 / (2 * B ^ 2)))) ≤ η := by
  have pos : 0 < B := by linarith
  have total : η ^ 2 * B ^ 16 / (2 * B ^ 2) = B ^ 2 * η ^ 6 * ((B ^ 2 / η ^ 2) ^ 2 * B ^ 8) / 2 := by field_simp
  have one : 1 ≤ B ^ 2 / η ^ 2 := (one_le_div (by positivity)).2 (pow_le_pow_left₀ hη.le (by linarith) 2)
  generalize B ^ 2 / η ^ 2 = y at *
  have big : 1 ≤ y ^ 2 * B ^ 8 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one) (one_le_pow₀ hB)
  have bits : 2 * l ^ 2 * (m * B ^ 8) ≤ 2 * (2 * y) ^ 2 * (m * B ^ 8) := by gcongr; linarith
  have exponent : 8 * m + 2 * l ^ 2 * (m * B ^ 8) ≤ η ^ 2 * B ^ 16 / (2 * B ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left big hm, mul_le_mul_of_nonneg_right few (zero_le_one.trans big)]
  have records : 1 ≤ exp (2 * l ^ 2 * (m * B ^ 8)) := one_le_exp (by positivity)
  have := exp_le_exp.2 exponent
  rw [exp_add] at this
  rw [exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  have steep : 2 * m ≤ η * exp (8 * m) := by
    nlinarith [mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg (show 0 ≤ 8 * m by linarith)) hη.le,
      mul_le_mul_of_nonneg_left many hm]
  linarith [mul_le_mul_of_nonneg_left records hm, mul_le_mul_of_nonneg_right steep (zero_le_one.trans records),
    mul_le_mul_of_nonneg_left this hη.le]

/-- **A random table forces dependence** `Ω(log N)`, except with probability `η`. It is enough that the entries are
independent coin tosses within each set of the design. -/
theorem random_table_forces_dependence [Nonempty M] (h : Proportions η (Fintype.card M) (Fintype.card U ^ d))
    (ρ : Law (Table D U)) (tosses : ∀ k, (ρ.map fun χ => χ k) = unif _) :
    (ρ.pr fun χ => ¬ForcesDependence χ (16 * η) (η * (η * log (Fintype.card U ^ d) / 64))) ≤ η := by
  have hη := h.pos
  obtain ⟨B, hB⟩ : ∃ B, B = exp (log (Fintype.card U ^ d) / 16) := ⟨_, rfl⟩
  have one : 1 ≤ (Fintype.card U : ℝ) ^ d := one_le_pow₀ (Nat.one_le_cast.2 Fintype.card_pos)
  have large : 1 ≤ B := hB ▸ one_le_exp (by linarith [log_nonneg one])
  have entries : (Fintype.card U : ℝ) ^ d = B ^ 16 := by
    rw [hB, ← exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num), exp_log (by linarith)]
  let L := Fin (⌊B ^ 2 / η ^ 2⌋₊ + 1)
  have card : (Fintype.card L : ℝ) = ⌊B ^ 2 / η ^ 2⌋₊ + 1 := by simp [L]
  calc _ ≤ ρ.pr fun χ => ∃ k, ¬Incompressible L η B (χ k) := by
        refine ρ.pr_mono fun χ bad => not_forall.1 fun good => bad ?_
        refine forcesDependence_of_incompressible good hη (by linarith [h.large]) ?_ ?_ ?_
        · rw [hB, exp_le_exp, div_le_iff₀ hη]; linarith
        · rw [← div_le_iff₀' (by positivity), card]; exact (Nat.lt_floor_add_one _).le
        · linarith [mul_le_mul_of_nonneg_left h.many_sets hη.le]
    _ ≤ Fintype.card M * ((1 + exp (2 * Fintype.card L ^ 2 * (Fintype.card M * B ^ 8))) *
          exp (-(η ^ 2 * B ^ 16 / (2 * B ^ 2)))) := by
        refine ρ.pr_exists_le_card_mul_const fun k => ?_
        have := pr_compressible_le (D := D) (U := U) (L := L) k hη.le large
        rw [← tosses k, entries] at this
        exact this.trans (mul_le_mul_of_nonneg_right
          (add_le_add le_rfl (Record.card_le (by positivity) (entries.trans (by ring)).le)) (exp_pos _).le)
    _ ≤ η := by
        refine union_bound_small hη h.le_one large (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_ ?_ ?_
        · linarith [Nat.floor_le (a := B ^ 2 / η ^ 2) (by positivity)]
        · rw [← div_le_iff₀ (by positivity)]
          exact le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by positivity)
            (h.few_sets.trans (entries.trans (by ring)).le)
        · linarith [h.large, mul_le_mul_of_nonneg_left h.many_sets hη.le, mul_le_of_le_one_left
            (mul_nonneg hη.le (Nat.cast_nonneg (Fintype.card M))) (pow_le_one₀ (n := 2) hη.le h.le_one)]

end SuperlinearShares
