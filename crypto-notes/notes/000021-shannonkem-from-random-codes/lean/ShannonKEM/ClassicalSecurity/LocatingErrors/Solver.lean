import ShannonKEM.Background.NoiseBits
import ShannonKEM.ClassicalSecurity.LocatingErrors.SolverCircuit
import ShannonKEM.ClassicalSecurity.LocatingErrors.Dimensions
/-!
# From a distinguisher to a solver

Let one syndrome raise the square root of a test's acceptance probability by `d`. Then pushes and pops can
be chosen so that the potential of the stack shrinks by a fraction of about `d²` in each run
(`exists_walk`). After enough runs the stack is likely to be full and free of errors, and the final linear
system gives the errors (`search_succeeds`).

A `Certificate` lists the constants of this solver, and `Certificate.Fit` the inequalities between them.
If they hold and decoding is hard, then there is no such test (`no_distinguisher_gains`).
-/
namespace ShannonKEM.Search

/-! ## The constants -/

/-- The constants of the solver. It makes `rounds` rounds of `U` runs, for the greatest `U` that it can
afford. -/
structure Certificate where
  /-- The additional checks that a trial adds to the other rows. -/
  checks : ℕ
  /-- The number of rounds. -/
  rounds : ℕ
  /-- A coin of the stack shows heads with probability `1 / (U * sides)`. -/
  sides : ℕ
  /-- The number of bits of a height. -/
  width : ℕ
  /-- A bound on `U`. -/
  mostRuns : ℕ
  /-- The potential of a stack without errors is about the fraction of the columns that it leaves, to the
  power `τ`. -/
  τ : ℕ
  /-- The final system may have so many columns without errors. -/
  mostLeft : ℕ
  /-- A lower bound on `U d²`. -/
  effort : ℚ
  /-- A run takes the fraction `drift / U` off the mean of the potential, ... -/
  drift : ℚ
  /-- ... so a round multiplies it by at most this number. -/
  shrink : ℚ
  /-- Slightly more than `t / τ`. -/
  m : ℚ
  /-- About this fraction of the columns is missing from the full stack. -/
  missed : ℚ
  /-- It is higher by `slack` ... -/
  slack : ℚ
  /-- ... with at most this probability. -/
  tail : ℚ
  /-- The potential is at least `1 / β` unless the stack is full and free of errors. -/
  β : ℚ
  /-- The free number in `sharedMatrixLoss`. -/
  ι : ℚ

/-- The success probability with ideal runs. The search may end too early, or leave too many columns, or
leave dependent ones. -/
def Certificate.idealSuccess (C : Certificate) : ℚ :=
  4095 / 4096 * (1 - C.β * C.shrink ^ C.rounds - C.tail)

/-- The constants suit syndromes of the dimensions `P` and the problem SD(n, r, P.t). They give the loss
`Φ` and the overhead `G`, for assumed costs up to `Wmax`. -/
structure Certificate.Fit (C : Certificate) (P : Dimensions) (n r Φ G Wmax : ℕ) : Prop where
  -- The dimensions.
  columns : P.a + P.b = n
  rows : P.a + (P.x + C.checks) ≤ r
  pivots_pos : 0 < P.a
  weight : P.t ≤ n
  -- The cost.
  rounds_pos : 0 < C.rounds
  sides_pos : 0 < C.sides
  overhead_pos : 0 < G
  mostRuns_covers : Wmax ≤ C.mostRuns * (C.rounds * G)
  width_covers : (C.mostRuns * C.rounds + 2) * (C.mostRuns * C.sides) < 2 ^ C.width
  overhead_covers : C.rounds * (trialCost P.a P.x P.b C.checks + P.gatesForSyndromes + upkeepCost n r C.width) +
    (stackedCost n C.width + readoutCost n r n + 2) ≤ C.rounds * G
  effort_pos : 0 < C.effort
  loss_covers : C.rounds * (hybridLevel (0 + P.l) * hybridLevel (0 + P.l)) * C.effort ≤ Φ - C.rounds
  -- The drift of the potential.
  drift_nonneg : 0 ≤ C.drift
  drift_le : C.drift ≤ 1 / 2
  shrink_covers : 1 ≤ C.shrink * (1 + C.drift)
  le_m : 1 / 2 ≤ C.m
  m_le : C.m ≤ P.t
  m_covers : P.t * (1 + C.τ * (C.sides : ℚ)⁻¹) ≤ C.m * C.τ
  effort_covers : (2 * C.drift + 3 * (C.τ * (C.sides : ℚ)⁻¹)) * (C.m + 3 / 2) ≤ C.effort
  -- The end of the search.
  le_missed : 1 / 3 ≤ C.missed
  missed_lt : C.missed < 1
  β_nonneg : 0 ≤ C.β
  β_covers : 1 ≤ C.β * C.missed ^ C.τ
  slack_pos : 0 < C.slack
  mostLeft_covers : (C.missed + C.slack) * n ≤ C.mostLeft
  tail_covers : 1 ≤ 4 * n * (C.slack * C.slack) * C.tail
  independent : (1 / 2 : ℚ) ^ r * 2 ^ (P.t + C.mostLeft) ≤ 1 / 4096
  ι_pos : 0 < C.ι
  succeeds : 1 / 2 ≤ C.idealSuccess - sharedMatrixLoss C.ι ((1 / 2) ^ C.checks)
    (P.a * (1 / 2) ^ (P.x + C.checks)) (C.mostRuns * C.rounds)

open Classical Sum
variable {Ω B κ Ξ : Type} [Fintype Ω] [Nonempty Ω] {test : Ω → (B → Bit) → Prop}
  {n r Φ G G' Wmax T W U K D h : ℕ} {C : Certificate} {P : Dimensions} {p₀ p₁ s u m γ ε k v η : ℚ}

theorem Certificate.Fit.nonempty_ofWeight (fit : C.Fit P n r Φ G Wmax) : Nonempty (OfWeight (Fin P.a ⊕ Fin P.b) P.t) :=
  Basic.word_ne (by simpa [fit.columns] using fit.weight)

/-! ## Choosing the pushes and pops -/

theorem exists_multiple_below {q v : ℚ} (hq : 0 ≤ q) (hv : 0 < v) : ∃ N : ℕ, N * v ≤ q ∧ q ≤ N * v + v :=
  ⟨⌊q / v⌋₊, (le_div_iff₀ hv).1 (Nat.floor_le (by positivity)),
    by linarith [(div_le_iff₀ hv).1 (Nat.lt_floor_add_one (q / v)).le]⟩

/-- For a push `w` close to the best one `z`, the gain without an error exceeds the harm with one. The gap
has room for the drift `γ` on both sides, and for rounding the pop. -/
theorem harm_le_gain {a M z w : ℚ} (a₀ : 0 ≤ a) (a₁ : a ≤ 1) (M₀ : 0 ≤ M) (u₀ : 0 ≤ u) (fine : u ≤ z)
    (w₀ : 0 ≤ w) (below : w ≤ z) (above : z ≤ w + u) (half : M * z ≤ 1 / 2)
    (apart : p₀ + 2 * (a * (M * z)) ≤ a) (slow : 2 * γ + 3 * u ≤ a * (M * z * z)) :
    γ + p₀ * (w + w * w) + u ≤ a * pushGain (M - 3 / 2) u w - γ := by
  have z₀ := u₀.trans fine
  have rounding : 0 ≤ a * M * ((u - (z - w)) * (u + (z - w))) :=
    mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
  have : a * M * u * u ≤ a * M * u * z := by gcongr
  have : a * M * u * w ≤ a * M * u * z := by gcongr
  have : a * u * (M * z) ≤ a * u * (1 / 2) := by gcongr
  have : a * u ≤ 1 * u := by gcongr
  have : 0 ≤ a * M * z * (w * w) := by positivity
  have : 0 ≤ a * u * w := by positivity
  unfold pushGain
  linarith [mul_le_mul_of_nonneg_left apart (show 0 ≤ w + w * w by positivity)]

/-- If the acceptance probabilities are `d` apart, some push and pop give any drift `γ` up to about
`d² / (2 m + 3)`. -/
theorem exists_drifts {d : ℚ} (rates : RatesApart p₀ p₁ s d) (u₀ : 0 < u) (hm : 1 / 2 ≤ m) (γ₀ : 0 ≤ γ)
    (γ₁ : γ ≤ 1 / 2) (slow : (2 * γ + 3 * u) * (m + 3 / 2) ≤ d * d) :
    ∃ K D : ℕ, D * u ≤ 1 ∧ Drifts u m p₀ p₁ (1 - γ) K D := by
  obtain ⟨s₀, d₀, hp₀, apart, above, hp₁⟩ := rates
  obtain ⟨M, rfl⟩ : ∃ M, m = M - 3 / 2 := ⟨m + 3 / 2, by ring⟩
  have M₂ : 2 ≤ M := by linarith
  have M₀ : 0 < M := by linarith
  -- The best push is `K u = z`.
  obtain ⟨z, z₀, rfl⟩ : ∃ z, 0 ≤ z ∧ d = z * (M * s) := ⟨d / (M * s), by positivity, by field_simp⟩
  replace apart : p₀ + 2 * (s * s * (M * z)) ≤ s * s := by linarith
  replace slow : 2 * γ + 3 * u ≤ s * s * (M * z * z) := le_of_mul_le_mul_right (by linarith) M₀
  have a₀ := mul_pos s₀ s₀
  generalize s * s = a at apart slow above a₀
  have a₁ := above.trans hp₁
  have half : M * z ≤ 1 / 2 := le_of_mul_le_mul_left (by linarith) a₀
  have quarter : z ≤ 1 / 4 := by linarith [mul_le_mul_of_nonneg_right M₂ z₀]
  have fine : u ≤ z := by
    have : a * (M * z * z) ≤ 1 * (1 / 2 * z) := by gcongr
    linarith
  obtain ⟨K, pushLow, pushHigh⟩ := exists_multiple_below z₀ u₀
  have gap := harm_le_gain a₀.le a₁ M₀.le u₀.le fine (by positivity) pushLow pushHigh half apart slow
  have harm : 0 ≤ p₀ * (K * u + K * u * (K * u)) := by positivity
  have gain₀ : 0 ≤ pushGain (M - 3 / 2) u (K * u) := le_of_mul_le_mul_left (by linarith) a₀
  have gain₁ : pushGain (M - 3 / 2) u (K * u) ≤ 1 / 4 :=
    (sub_le_self _ (mul_nonneg (by linarith) (by positivity))).trans (pushLow.trans quarter)
  -- The pop is as large as the gain allows.
  obtain ⟨D, popLow, popHigh⟩ := exists_multiple_below (q := a * pushGain (M - 3 / 2) u (K * u) - γ)
    (v := (1 - γ) * u) (by linarith) (mul_pos (by linarith) u₀)
  refine ⟨K, D, ?_, by linarith, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right a₁ gain₀,
      mul_le_mul_of_nonneg_right γ₁ (show 0 ≤ D * u by positivity)]
  · linarith [mul_le_mul_of_nonneg_right above gain₀]
  · linarith [mul_nonneg γ₀ u₀.le]

/-- For coins that show heads with probability `ε`, the potential with the number `u` shrinks by the
factor `k` in each run, and the stack is full at the height `h + 1`. -/
structure WalkFits (C : Certificate) (t : ℕ) (ε p₀ p₁ k u : ℚ) (K D h : ℕ) : Prop where
  range : 0 ≤ u ∧ u ≤ 1
  rare : t * ε ≤ u * C.m
  drifts : Drifts u C.m p₀ p₁ k K D
  missed : (1 - ε) ^ (h + 1) ≤ C.missed
  unfinished : 1 ≤ C.β * (1 - u) ^ h

/-- There is such a walk, and its numbers are not much larger than `E = 1 / ε`. -/
theorem exists_walk {d : ℚ} {E : ℕ} (fit : C.Fit P n r Φ G Wmax) (rates : RatesApart p₀ p₁ s d)
    (ε₀ : 0 < ε) (inverse : E * ε = 1) (fine : ε ≤ (C.sides : ℚ)⁻¹) (γ₀ : 0 ≤ γ) (γ₁ : γ ≤ 1 / 2)
    (slow : (2 * γ + 3 * (C.τ * ε)) * (C.m + 3 / 2) ≤ d * d) :
    ∃ u K D h, WalkFits C P.t ε p₀ p₁ (1 - γ) u K D h ∧ K ≤ E ∧ D ≤ E ∧ h < 2 * E := by
  have ε₁ : ε ≤ 1 := fine.trans (Nat.cast_inv_le_one _)
  have m₀ : 0 < C.m := by linarith [fit.le_m]
  -- The number `u` is just below `τ ε`.
  obtain ⟨u, hu⟩ : ∃ u, (1 - ε) ^ C.τ = 1 - u := ⟨_, (sub_sub_cancel _ _).symm⟩
  have upper := hu ▸ one_sub_mul_le_pow ε₁ C.τ
  have lower := hu ▸ bern ε₀.le ε₁ C.τ
  have u₁ := sub_nonneg.1 (hu ▸ pow_nonneg (sub_nonneg.2 ε₁) C.τ)
  have covers : P.t * (1 + C.τ * ε) ≤ C.m * C.τ := le_trans (by gcongr) fit.m_covers
  have rare : P.t * ε ≤ u * C.m := le_of_mul_le_mul_left (a := 1 + C.τ * ε)
    (by linarith [mul_le_mul_of_nonneg_left covers ε₀.le, mul_le_mul_of_nonneg_left lower m₀.le])
    (by positivity)
  have coarser : ε ≤ u :=
    le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left fit.m_le ε₀.le]) m₀
  obtain ⟨K, D, short_pop, drifts⟩ := exists_drifts (u := u) rates (ε₀.trans_le coarser) fit.le_m γ₀ γ₁
    (le_trans (by gcongr; linarith) slow)
  have short {j : ℕ} (le : j * u ≤ 1) : j ≤ E := (Nat.cast_le (α := ℚ)).1 <|
    le_of_mul_le_mul_right (le_trans (by gcongr) (le.trans_eq inverse.symm)) ε₀
  -- The stack is full at the first height that leaves at most the fraction `missed`.
  have reached : (1 - ε) ^ (2 * E) ≤ C.missed := by
    have := bern ε₀.le ε₁ (2 * E)
    rw [Nat.cast_mul, mul_assoc _ (E : ℚ), inverse, Nat.cast_ofNat] at this
    linarith [fit.le_missed]
  obtain ⟨h, notYet, full⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun j => (1 - ε) ^ j ≤ C.missed) (by simpa using fit.missed_lt) ⟨_, reached⟩
  have low : h < 2 * E := not_le.1 fun high =>
    notYet ((pow_le_pow_of_le_one (sub_nonneg.2 ε₁) (sub_le_self 1 ε₀.le) high).trans reached)
  have unfinished : 1 ≤ C.β * (1 - u) ^ h := by
    rw [← hu, pow_right_comm]
    exact fit.β_covers.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith [fit.le_missed]) (not_le.1 notYet).le _) fit.β_nonneg)
  exact ⟨u, K, D, h, ⟨⟨ε₀.le.trans coarser, u₁⟩, rare, drifts, full, unfinished⟩,
    short drifts.short_push, short short_pop, low⟩

/-! ## The search finds the errors -/

section
variable [Fintype κ] (fit : C.Fit P n r Φ G Wmax) {σ : κ ↪ Fin n} {heads : Ξ → Prop}
include fit

/-- For a fixed state and a uniform matrix, the final system almost always gives the errors, unless the
potential is large or many columns are left. -/
theorem le_pr_readErrors (walk : WalkFits C P.t ε p₀ p₁ k u K D h) (e : OfWeight (Fin n) P.t)
    (covers : Covers e.1 σ.1) (a : StackState κ h Ξ) :
    4095 / 4096 * (1 - C.β * stackPotential heads (e.1 ∘ σ.1) u a -
        ind (ManyLeft heads (e.1 ∘ σ.1) C.mostLeft a.2)) ≤
      Pr fun H : Table (Fin r) (Fin n) => readErrors (H, e) σ (Stacked heads a) = e.1 := by
  have potential : 0 ≤ C.β * stackPotential heads (e.1 ∘ σ.1) u a :=
    mul_nonneg fit.β_nonneg (heightProduct_nonneg walk.range _)
  by_cases many : ManyLeft heads (e.1 ∘ σ.1) C.mostLeft a.2
  · exact le_trans (by linarith [ind_pos many]) (avg_nonneg fun _ => ind_nonneg _)
  rw [ind_neg many]
  by_cases finished : h < a.1 ∧ ErrorFreeAt heads (e.1 ∘ σ.1) a.2 a.1
  swap
  · have large := walk.unfinished.trans
      (mul_le_mul_of_nonneg_left (pow_le_stackPotential walk.range finished) fit.β_nonneg)
    exact le_trans (by linarith) (avg_nonneg fun _ => ind_nonneg _)
  -- The rest consists of the errors and at most `mostLeft` other columns.
  have few : Nat.card {c // ¬ Stacked heads a c} ≤ P.t + C.mostLeft := by
    have errors : ∑ c, ind ((e.1 ∘ σ.1) c = 1) = P.t := (wt_iff _).1 (e.pull σ covers).2
    rw [← Nat.cast_le (α := ℚ), cast_card_subtype, Nat.cast_add]
    refine le_trans ?_ (add_le_add errors.le (not_lt.1 many))
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun c _ => ind_or fun off =>
      (Classical.em _).imp_right fun other => ⟨other, fun on => off (on.mono finished.1)⟩
  have dependent := pr_not_restIndependent_le (ρ := Fin r) σ _ few
  simp only [Pr, ind_not, avg_sub, avg_const, Nat.card_fin] at dependent
  exact le_trans (by linarith [fit.independent]) (avg_le fun H : Table (Fin r) (Fin n) =>
    ind_le fun independent : RestIndependent H σ (Stacked heads a) =>
      readErrors_eq (x := (H, e)) covers independent finished.2)

variable [Nonempty κ] {g : Augmented (Fin r) κ → ℚ}

/-- **The search succeeds**, for all errors `e`, over the first coins of the stack and the matrix. -/
theorem search_succeeds [Finite Ξ] [Nonempty Ξ] {d : ℚ} {N : ℕ} (hg : ∀ M, 0 ≤ g M ∧ g M ≤ 1)
    (close : TwoSidedConcentrated P.t g p₀ p₁ v η) (hv : 0 ≤ v) (rates : RatesApart p₀ p₁ s d)
    (walk : WalkFits C P.t (Pr heads) p₀ p₁ k u K D h) (hk : 0 ≤ k) (enough : k ^ N ≤ C.shrink ^ C.rounds)
    (columns : Nat.card κ = n) (e : OfWeight (Fin n) P.t) (covers : Covers e.1 σ.1) :
    C.idealSuccess - sharedMatrixLoss C.ι v η N ≤
      avg fun S : κ → ColumnCoins h Ξ => avg fun H => meanAfterRuns (popStack D) (pushStack K)
        (fun a => trialRate g (H, e) σ (Stacked heads a))
        (fun a => ind (readErrors (H, e) σ (Stacked heads a) = e.1)) N (0, S) := by
  have ordered : p₀ ≤ p₁ := by
    linarith [rates.below, rates.above, mul_nonneg rates.root_pos.le rates.step_nonneg]
  have ideal (a : StackState κ h Ξ) : 0 ≤ idealAcceptance heads (e.1 ∘ σ.1) p₀ p₁ a ∧
      idealAcceptance heads (e.1 ∘ σ.1) p₀ p₁ a ≤ 1 := by
    unfold idealAcceptance
    split <;> constructor <;> linarith [rates.nonneg, rates.le_one]
  have near (a : StackState κ h Ξ) : Close (fun H => trialRate g (H, e) σ (Stacked heads a))
      (idealAcceptance heads (e.1 ∘ σ.1) p₀ p₁ a) v η := by
    have := close.close e.pad (hole σ (Stacked heads a))
    rwa [propext ((clean_hole ..).trans (and_iff_right covers))] at this
  -- Pass to ideal runs.
  refine le_trans ?_ (avg_le fun S => ideal_runs_sub_loss_le (fun _ _ => avg_01 fun _ => hg _)
    (fun _ _ => ind_01 _) ideal near hv fit.ι_pos (le_pr_readErrors fit walk e covers) N (0, S))
  -- They end with a small potential, and rarely with many columns left.
  have potential := avg_le_const fun S : κ → ColumnCoins h Ξ =>
    (meanAfterRuns_le_pow ideal hk (potential_shrinks walk.range fit.le_m (e.pull σ covers).2 walk.rare
      rates.nonneg (rates.nonneg.trans ordered) hk walk.drifts) N (0, S)).trans
        ((mul_one _).trans_le enough)
  have left := pr_manyLeft_le (e := e.1 ∘ σ.1) (most := C.mostLeft) (tail := C.tail) walk.missed
    fit.slack_pos (by rw [columns]; exact fit.mostLeft_covers) (by rw [columns]; exact fit.tail_covers)
  simp only [meanAfterRuns_affine, avg_sub, avg_mul, avg_const, avg_meanAfterRuns_manyLeft,
    Certificate.idealSuccess]
  linarith [mul_le_mul_of_nonneg_left potential fit.β_nonneg]

omit [Fintype κ] [Nonempty κ] in
/-- A round of `U` runs multiplies the potential by at most `1 / (1 + drift)`. -/
theorem pow_le_shrink_pow (hU : 0 < U) (γ₀ : 0 ≤ C.drift / U) (γ₁ : C.drift / U ≤ 1) :
    (1 - C.drift / U) ^ (U * C.rounds) ≤ C.shrink ^ C.rounds := by
  have round := bern γ₀ γ₁ U
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hU.ne')] at round
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.2 γ₁) U)
    (le_of_mul_le_mul_right (round.trans fit.shrink_covers) (by linarith [fit.drift_nonneg])) _

/-- **The solver**, as a circuit that makes `rounds` rounds of `U ≥ effort / d²` runs. -/
theorem val_solver {d : ℚ} (σ : κ ≃ Fin n) (hg : Distinguisher test G' g)
    (close : TwoSidedConcentrated P.t g p₀ p₁ v η) (hv : 0 ≤ v) (rates : RatesApart p₀ p₁ s d)
    (hU : 0 < U) (few : U ≤ C.mostRuns) (enough : C.effort ≤ U * (d * d)) :
    Val test T (U * C.rounds * (G' + T + upkeepCost n r C.width) +
        (stackedCost n C.width + readoutCost n r n))
      (ent fun x : Instance (Fin r) (Fin n) P.t => view x.2.1 id x.1) (fun x => x.2.1)
      (C.idealSuccess - sharedMatrixLoss C.ι v η (U * C.rounds)) := by
  have := Basic.word_ne (fit.weight.trans (Nat.card_fin n).ge)
  have columns : Nat.card κ = n := Nat.card_eq_of_equiv_fin σ
  have sides := fit.sides_pos
  have U₁ : (1 : ℚ) ≤ U := Nat.one_le_cast.2 hU
  -- A coin is a number below `U * sides`, and 0 is heads.
  have : NeZero (U * C.sides) := ⟨by positivity⟩
  have coin : Pr (fun z : Fin (U * C.sides) => z = 0) = (C.sides : ℚ)⁻¹ / U := by
    rw [Pr, avg_eq, Nat.card_fin, Nat.cast_mul, mul_inv_rev, div_eq_mul_inv]
  have γ₀ : 0 ≤ C.drift / U := div_nonneg fit.drift_nonneg U.cast_nonneg
  have γ₁ : C.drift / U ≤ 1 / 2 := (div_le_self fit.drift_nonneg U₁).trans fit.drift_le
  have slow : (2 * (C.drift / U) + 3 * (C.τ * ((C.sides : ℚ)⁻¹ / U))) * (C.m + 3 / 2) ≤ d * d :=
    le_of_eq_of_le (by ring) ((div_le_iff₀' (by positivity)).2 (fit.effort_covers.trans enough))
  obtain ⟨u, K, D, h, walk, hK, hD, hh⟩ := exists_walk (E := U * C.sides) fit rates (by positivity)
    (by push_cast; field_simp) (div_le_self (by positivity) U₁) γ₀ γ₁ slow
  rw [← coin] at walk
  -- The heights fit into `width` bits.
  have wide : (U * C.rounds + 2) * (U * C.sides) < 2 ^ C.width := lt_of_le_of_lt (by gcongr) fit.width_covers
  rw [Nat.add_mul] at wide
  have pushes := Nat.mul_le_mul_left (U * C.rounds) hK
  choose entry low enters using exists_entersAt (h := h) fun z : Fin (U * C.sides) => z = 0
  have circuit (S : κ → ColumnCoins h (Fin (U * C.sides))) :=
    val_search (T := T) (L := C.width) (inst := fun x : Instance (Fin r) (Fin n) P.t => x)
      (W := ent fun x => view x.2.1 id x.1) (a := fun _ => (0, S)) (entry := fun _ c => entry (S c))
      σ.toEmbedding hg K D (by omega) (U * C.rounds) (fun i o => .inl ⟨i, o, rfl⟩)
      ⟨constant_number 0, fun _ => constant_number _, fun _ c => enters (S c),
        fun _ c => by have := low (S c); omega⟩
      fun _ => by dsimp only; omega
  refine (Val.coin circuit).le (by simp only [columns, Nat.card_fin, le_refl]) ?_
  simp only [avg_prod]
  rw [avg_congr fun S => avg_comm _, avg_comm]
  exact const_le_avg fun e => search_succeeds fit hg.range close hv rates walk (by linarith)
    (pow_le_shrink_pow fit hU γ₀ (by linarith)) columns e fun l _ => σ.surjective l

end

/-! ## No test gains a step -/

/-- The cost `W` pays for rounds of `U ≥ effort / d²` runs. -/
theorem exists_runs {d : ℚ} (fit : C.Fit P n r Φ G Wmax) (small : W ≤ Wmax) (hd : 0 ≤ d)
    (at_most_one : hybridLevel (0 + P.l) * d ≤ 1)
    (affordable : (Φ : ℚ) * (T + G) ≤ hybridLevel (0 + P.l) * d * (hybridLevel (0 + P.l) * d) * W) :
    ∃ U ≤ C.mostRuns, U * (C.rounds * (T + G)) ≤ W ∧ C.effort ≤ U * (d * d) := by
  have rounds := fit.rounds_pos
  have overhead := fit.overhead_pos
  obtain ⟨U, paid, greatest⟩ : ∃ U, U * (C.rounds * (T + G)) ≤ W ∧ W ≤ C.rounds * (T + G) * (U + 1) :=
    ⟨_, Nat.div_mul_le_self .., (Nat.lt_mul_div_succ W (by positivity)).le⟩
  have few : U * (C.rounds * G) ≤ C.mostRuns * (C.rounds * G) :=
    le_trans (by gcongr; omega) (paid.trans (small.trans fit.mostRuns_covers))
  refine ⟨U, Nat.le_of_mul_le_mul_right few (by positivity), paid, ?_⟩
  have M₀ := hybridLevel_positive (0 + P.l)
  have loss := fit.loss_covers
  generalize hybridLevel (0 + P.l) = M at M₀ loss at_most_one affordable
  have greatest : (W : ℚ) ≤ C.rounds * (T + G) * (U + 1) := mod_cast greatest
  have runs : Φ ≤ M * d * (M * d) * ((U + 1) * C.rounds) := le_of_mul_le_mul_right (a := (T + G : ℚ))
    (by linarith [mul_le_mul_of_nonneg_left greatest (mul_self_nonneg (M * d))]) (by positivity)
  have rounding : M * d * (M * d) * C.rounds ≤ 1 * 1 * C.rounds := by gcongr
  exact le_of_mul_le_mul_right (a := C.rounds * (M * M)) (by linarith) (by positivity)

/-- **If decoding is hard, no distinguisher for one syndrome gains a step of the hybrid argument.**
Otherwise the solver would find the errors with it, within the cost `W`. -/
theorem no_distinguisher_gains (fit : C.Fit P n r Φ G Wmax) (hard : DecodingIsHardGiven test T W n r P.t) (small : W ≤ Wmax)
    {x d : ℚ} (hx : 0 ≤ x) (hd : 0 ≤ d) (at_most_one : hybridLevel (0 + P.l) * d ≤ 1)
    (affordable : (Φ : ℚ) * (T + G) ≤ hybridLevel (0 + P.l) * d * (hybridLevel (0 + P.l) * d) * W) :
    NoDistinguisherGains test (Fin P.a) (Fin P.x) (Fin P.b) P.t P.gatesForSyndromes
      fun j => (x + hybridLevel j * d) * (x + hybridLevel j * d) := by
  have := fit.nonempty_ofWeight
  have := Basic.word_ne (fit.weight.trans (Nat.card_fin n).ge)
  have : Nonempty (Fin P.a ⊕ Fin P.b) := ⟨inl ⟨0, fit.pivots_pos⟩⟩
  intro G' cheap g hg j low
  by_contra! gains
  obtain ⟨U, few, paid, enough⟩ := exists_runs fit small hd at_most_one affordable
  have positive := fit.effort_pos.trans_le enough
  have hU : 0 < U := Nat.pos_of_ne_zero fun zero => by simp [zero] at positive
  have rates : RatesApart (avg g) (acceptsSyndrome P.t g) _ d :=
    .of_step hx (hd.lt_of_ne' fun zero => by simp [zero] at positive) (avg_01 hg.range).1 low gains.le
      (avg_le_const fun _ => avg_le_const fun _ => (hg.range _).2)
  -- A trial turns the solver's instance into an input of the distinguisher.
  obtain ⟨row⟩ := inj_of_le (α := Fin P.a ⊕ Fin P.x ⊕ Fin C.checks) (β := Fin r) (by simpa using fit.rows)
  have solver := val_solver (T := T) fit (finSumFinEquiv.trans (finCongr fit.columns)) (hg.full row)
    (trial_concentrated row g hg.range) (by positivity) rates hU few enough
  simp only [Nat.card_fin] at solver
  obtain ⟨circuit, cost, success⟩ := Val.top
    (w := fun (x : Instance (Fin r) (Fin n) P.t) (p : Fin r × Option (Fin n)) => view x.2.1 id x.1 p.1 p.2)
    (row (inl ⟨0, fit.pivots_pos⟩), none)
    fun ι w on => solver ι w fun g given => on g (given.imp_left fun ⟨i, j, same⟩ => ⟨(i, j), same⟩)
  rw [avg_prod] at success
  refine (hard circuit (cost.trans (le_trans ?_ paid))).not_ge (fit.succeeds.trans (le_trans ?_ success))
  · linarith [Nat.mul_le_mul_left U fit.overhead_covers, Nat.mul_le_mul_left (U * C.rounds) cheap,
      Nat.le_mul_of_pos_left (stackedCost n C.width + readoutCost n r n + 2) hU]
  · have := fit.ι_pos
    unfold sharedMatrixLoss
    gcongr

/-- **The square-root bound** for syndromes of the dimensions `P`, with the loss `Φ` and the overhead `G`.
Let decoding be hard at a cost `W ≤ Wmax` for circuits that may run a `test` at the cost `T`. If the
test accepts syndromes with probability p and a uniform input with probability p', then
√p ≤ √p' + √(Φ (T + G) / W). -/
def RootBound (P : Dimensions) (n r Φ G Wmax : ℕ) : Prop :=
  ∀ {T W : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω], 0 < W → W ≤ Wmax →
    ∀ {test : Ω → ((Fin P.a ⊕ Fin P.x) × (Fin P.b ⊕ Fin P.l) → Bit) → Prop},
      DecodingIsHardGiven test T W n r P.t →
      SqrtLe
        (avg fun C => avg fun e : Fin P.l → OfWeight (Fin P.a ⊕ Fin P.b) P.t =>
          Pr fun ω => test ω fun p => appendColumns C (fun n => syndromeUnder C (e n)) p.1 p.2)
        (avg fun M : Table _ _ => Pr fun ω => test ω fun p => M p.1 p.2)
        (Φ * (T + G) / W)

end ShannonKEM.Search
