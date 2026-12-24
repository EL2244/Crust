import SparseSearchToDecision.Recovery.SensitiveTest

/-!
# Reading the key through the sensitive position

Suppose that an injection `ι` selects a part of the key at which the test is sensitive to the position `u`. Give every
position `v` outside that part a turn in the sensitive place, and run the test on a few batches of the subinstance. The
fraction of accepted batches is then near one of two values, according to the bit of the key at `v`. We do not know the
two values, so we try every threshold. This is the second half of the proof of Lemma 8.4.
-/

noncomputable section
namespace SparseSearchToDecision.Recovery
open Complexity Cryptography Finset Function

variable {Z : Type} {n N k M M' d ℓ r s J T : ℕ}

/-- Divides the samples into `r` batches, and runs the test on each. -/
def runBatches (test : (Fin M → Z) → Law F2) (r : ℕ) (W : Fin (r * M) → Z) : Law (Fin r → F2) :=
  Law.pi fun i => test fun j => W (finProdFinEquiv (i, j))

theorem bind_runBatches (μ : Law Z) (test : (Fin M → Z) → Law F2) :
    (μ.iid (Fin (r * M))).bind (runBatches test r) = ((μ.iid (Fin M)).bind test).iid (Fin r) := by
  have batches := iid_map_array μ (finProdFinEquiv (m := r) (n := M)).injective
  exact (congrArg (·.bind fun W => Law.pi fun i => test (W i)) batches).trans
    (Law.pi_bind (fun _ : Fin r => μ.iid (Fin M)) fun _ => test).symm

/-- If two acceptance probabilities differ by `2 ε`, then some threshold tells apart all counts that are
`ε`-accurate. -/
theorem exists_threshold {acc : F2 → ℝ} {ε : ℝ} (r_pos : 0 < r) (nonneg : 0 ≤ acc 0) (le_one : acc 1 ≤ 1)
    (ε_nonneg : 0 ≤ ε) (gap : 2 * ε ≤ acc 1 - acc 0) :
    ∃ θ ≤ r, ∀ (c : F2) (count : ℕ), |count / r - acc c| < ε → (if θ < count then 1 else 0) = c := by
  refine ⟨⌊(acc 0 + ε) * r⌋₊, Nat.floor_le_of_le (mul_le_of_le_one_left r.cast_nonneg (by linarith)), ?_⟩
  intro c count near
  have above : ⌊(acc 0 + ε) * r⌋₊ < count ↔ acc 0 + ε < count / r := by
    rw [Nat.floor_lt (by positivity), lt_div_iff₀ (Nat.cast_pos.2 r_pos)]
  obtain ⟨lower, upper⟩ := abs_lt.1 near
  obtain rfl | rfl := F2.eq_zero_or_one c
  · exact ite_eq_right (by rw [above]; linarith)
  · exact ite_eq_left (by rw [above]; linarith)

variable [NeZero n] [NeZero N]

/-- For each position `v`, the answers of the test on `r` batches when `v` is in the sensitive place. -/
def answersByPosition (test : (Fin M → Sample n k) → Law F2) (u : Fin n) (r : ℕ) (ι : Fin n → Fin N)
    (W : Fin M' → Sample N k) : Law (Fin N → Fin r → F2) :=
  Law.pi fun v => runBatches test r (subinstance (update ι u v) (r * M) W)

/-- One candidate for each threshold `θ < J`. It has a 1 at the positions with more than `θ` accepted batches. -/
def readBits (test : (Fin M → Sample n k) → Law F2) (u : Fin n) (r J : ℕ) (ι : Fin n → Fin N)
    (W : Fin M' → Sample N k) : Law (Fin J → Str N) :=
  (answersByPosition test u r ι W).map fun answers θ v => if θ.val < #{i | answers v i = 1} then 1 else 0

variable {model : Positions} {P : Predicate k} {test : (Fin M → Sample n k) → Law F2} {u : Fin n} {ι : Fin n → Fin N}

/-- By Hoeffding's inequality, the fraction of accepted batches is near the acceptance probability. -/
theorem pr_inaccurate_le (inj : Injective ι) (large : 2 * k ^ 2 ≤ n) (dense : N ≤ 8 * n) (M_pos : 0 < M)
    (d_pos : 0 < d) (batches : r = 2 * d ^ 2 * ℓ) (enough : 16 * 8 ^ k * (r * M) ≤ M') (x : Str N) {v : Fin N}
    (outside : v ∉ Set.range ι) :
    ((((model.sample P x).iid (Fin M')).bind (answersByPosition test u r ι)).pr fun answers =>
      1 / (2 * d) ≤ |#{i | answers v i = 1} / r - acceptance model P test (update (x ∘ ι) u (x v))|) ≤
        3 * Real.exp (-ℓ) := by
  have moved : Injective (update ι u v) := fun a b same => by
    simp only [update_apply] at same
    split_ifs at same with ha hb hb
    exacts [ha.trans hb.symm, (outside ⟨b, same.symm⟩).elim, (outside ⟨a, same⟩).elim, inj same]
  let one_batch := ((model.sample P (update (x ∘ ι) u (x v))).iid (Fin M)).bind test
  have close : Close (Real.exp (-(r * M : ℕ)))
      ((((model.sample P x).iid (Fin M')).bind (answersByPosition test u r ι)).map fun answers => answers v)
      (one_batch.iid (Fin r)) := by
    simpa only [answersByPosition, Law.bind_map, Law.pi_map_apply, Law.map_bind, bind_runBatches, comp_update] using
      (close_subinstance model P moved large dense enough x).bind_left (runBatches test r)
  have hoeffding := Law.hoeffding_frequency (ι := Fin r) (μ := one_batch) (ε := 1 / (2 * d)) (· = 1) (by positivity)
  have exponent : 2 * r * (1 / (2 * d)) ^ 2 = (ℓ : ℝ) := by
    have : (0 : ℝ) < d := Nat.cast_pos.2 d_pos
    push_cast [batches]
    field_simp
  have truncation : Real.exp (-(r * M : ℕ)) ≤ Real.exp (-ℓ) := by
    gcongr
    exact (batches ▸ Nat.le_mul_of_pos_left ℓ (by positivity)).trans (Nat.le_mul_of_pos_right r M_pos)
  rw [Fintype.card_fin, exponent] at hoeffding
  refine (close.pr_le fun y => 1 / (2 * d) ≤ |#{i | y i = 1} / r - one_batch.pr (· = 1)|).trans ?_
  linarith

/-- If the test is sensitive at the selected part of the key, then some candidate is likely to be right everywhere
outside that part. -/
theorem pr_misread_le (inj : Injective ι) (large : 2 * k ^ 2 ≤ n) (dense : N ≤ 8 * n) (M_pos : 0 < M) (d_pos : 0 < d)
    (r_pos : 0 < r) (batches : r = 2 * d ^ 2 * ℓ) (thresholds : r < J) (enough : 16 * 8 ^ k * (r * M) ≤ M') {x : Str N}
    (sensitive : Sensitive (acceptance model P test) u (1 / d) (x ∘ ι)) :
    ((((model.sample P x).iid (Fin M')).bind (readBits test u r J ι)).pr fun list =>
      ¬∃ θ, ∀ v ∉ Set.range ι, list θ v = x v) ≤ N * (3 * Real.exp (-ℓ)) := by
  let acc (c : F2) := acceptance model P test (update (x ∘ ι) u c)
  let run := ((model.sample P x).iid (Fin M')).bind (answersByPosition test u r ι)
  let inaccurate (v : Fin N) (answers : Fin N → Fin r → F2) :=
    v ∉ Set.range ι ∧ 1 / (2 * d) ≤ |#{i | answers v i = 1} / r - acc (x v)|
  obtain ⟨θ, θ_le, separates⟩ := exists_threshold (acc := acc) (ε := 1 / (2 * d)) r_pos (Law.pr_nonneg _ _)
    (Law.pr_le_one _ _) (by positivity) (le_of_eq_of_le (by ring) sensitive)
  have each (v : Fin N) : run.pr (inaccurate v) ≤ 3 * Real.exp (-ℓ) := by
    by_cases inside : v ∈ Set.range ι
    · exact (run.pr_eq_zero fun _ h => h.1 inside).trans_le (by positivity)
    · exact (run.pr_mono fun _ h => h.2).trans (pr_inaccurate_le inj large dense M_pos d_pos batches enough x inside)
  calc _ = run.pr fun answers => ¬∃ θ : Fin J, ∀ v ∉ Set.range ι,
          (if θ.val < #{i | answers v i = 1} then 1 else 0) = x v := rfl
    _ ≤ run.pr fun answers => ∃ v, inaccurate v answers :=
        run.pr_mono fun answers => not_imp_comm.1 fun accurate => ⟨⟨θ, θ_le.trans_lt thresholds⟩, fun v outside =>
          separates _ _ (not_le.1 fun far => accurate ⟨v, outside, far⟩)⟩
    _ ≤ _ := (run.pr_exists_le_card_mul_const each).trans_eq (by rw [Fintype.card_fin])

theorem randomCirc_readBits (circuit : RandomCirc test s) (two : 2 ≤ T) (n_le : n ≤ T) (N_le : N ≤ T) (r_le : r ≤ T)
    (batches_le : r * M ≤ T) (M'_le : M' ≤ T) :
    RandomCirc (fun W : Fin M' → Sample N k => readBits test u r T ι W) ((s + 1) * T ^ (2 * k + 30)) := by
  have batches : RandomCirc (runBatches test r) (Fintype.card (Fin r) * s) :=
    .pi fun i => circuit.comp_proj (by fun_prop)
  have answers := RandomCirc.pi fun v =>
    batches.comp (hasCirc_subinstance (update ι u v) two n_le N_le batches_le M'_le)
  have bit (θ : Fin T) (v : Fin N) := hasCirc_count (b := fun i (answers : Fin N → Str r) => answers v i) (s := 0)
    (fun i => IsProj.hasCirc (by fun_prop)) le_rfl fun ones => if θ.val < ones then 1 else 0
  refine (answers.map (.pi_const fun θ => .pi_const (bit θ))).mono ?_
  simp only [Fintype.card_fin]
  pow_bound

end SparseSearchToDecision.Recovery
