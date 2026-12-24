import SparseSearchToDecision.Recovery.Effects
import SparseSearchToDecision.Recovery.Subinstance
import SparseSearchToDecision.Statistic.Basic

/-!
# A test that is sensitive to one bit (Proposition 8.2)

Run the statistic on the subinstances of one instance with a key of `2 n` bits, and vote on the sign of an effect that
stands out from its error. For a noticeable fraction of the keys, exchanging the two copies of one block reverses the
vote. A block is small, so the vote reacts noticeably to a single one of its bits.
-/

noncomputable section
namespace SparseSearchToDecision.Recovery
open Complexity Cryptography Finset Function

variable {n k M M' d s T : ℕ} [NeZero n]

/-- The probability that the test accepts `M` samples for the key `x`. -/
def acceptance (model : Positions) (P : Predicate k) (test : (Fin M → Sample n k) → Law F2) (x : Str n) : ℝ :=
  (((model.sample P x).iid (Fin M)).bind test).pr (· = 1)

/-- At the key `X`, raising the bit at `u` from 0 to 1 raises `acc` by at least `δ`. This is inequality (8.1). -/
def Sensitive (acc : Str n → ℝ) (u : Fin n) (δ : ℝ) (X : Str n) : Prop := δ ≤ acc (update X u 1) - acc (update X u 0)

/-- A randomized circuit of size `s` reads `M` samples. For a fraction `1 / T` of the keys of `n` bits, the bit at one
fixed position moves its acceptance probability by `1 / d`. -/
def HasSensitiveTest (model : Positions) (P : Predicate k) (n M d s T : ℕ) [NeZero n] : Prop :=
  ∃ (u : Fin n) (test : (Fin M → Sample n k) → Law F2), RandomCirc test s ∧
    1 / T ≤ (unif (Str n)).pr (Sensitive (acceptance model P test) u (1 / d))

variable {model : Positions} {P : Predicate k}

/-! ## A test that is sensitive to one block -/

theorem exp_neg_le_one_div {a : ℝ} (pos : 0 < a) (le : a ≤ 2 ^ M) : Real.exp (-M) ≤ 1 / a := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le pos (le.trans (two_pow_le_exp M))

/-- A statistic is almost as accurate on a subinstance as on fresh samples. -/
theorem squaredError_subinstance_le (large : 2 * k ^ 2 ≤ n) (enough : 16 * 8 ^ k * M ≤ M')
    (A : (Fin M → Sample n k) → Law F2) (X : Pairs n) (c : Str n) :
    let fresh := (model.sample P (chosen c X)).iid (Fin M)
    squaredError ((model.sample P (longKey X)).iid (Fin M')) (fun W => A (subinstance (chosenPosition c) M W))
      (fresh.ex fun W => meanSign (A W)) ≤ (fresh.variance fun W => meanSign (A W)) + 4 * Real.exp (-M) := by
  intro fresh
  have close := close_subinstance model P (chosenPosition_injective c) large (by omega) enough (longKey X)
  rw [longKey_comp_chosenPosition] at close
  have le_four (W : Fin M → Sample n k) : (meanSign (A W) - fresh.ex fun W => meanSign (A W)) ^ 2 ≤ 4 := by
    have value := abs_le.1 (abs_meanSign_le (A W))
    have mean := abs_le.1 (fresh.abs_ex_le_const fun W => abs_meanSign_le (A W))
    exact (sq_le_sq' (b := 2) (by linarith) (by linarith)).trans_eq (by norm_num)
  have differ := le_of_abs_le (close.abs_ex_sub_le_mul (fun _ => sq_nonneg _) le_four)
  rw [sub_zero] at differ
  exact sub_le_iff_le_add'.1 differ

theorem randomCirc_add_const {X : Type} [Bits X] {A : X → Law F2} (h : RandomCirc A s) (c : F2) :
    RandomCirc (fun W => (A W).map (· + c)) (s + 1) :=
  h.map (IsProj.op (· + ·) .id (.const c))

theorem randomCirc_vote {X : Type} [Bits X] {A : X → Law F2} (h : RandomCirc A s) (Q : ℕ) :
    RandomCirc (fun W => vote Q (A W)) (Q * s + (Q + 3) ^ 3) := by
  have count := hasCirc_majority_of (b := fun i (y : Str Q) => y i) (fun i => (IsProj.apply i).hasCirc (s := 0)) le_rfl
  refine ((RandomCirc.pi fun _ : Fin Q => h).map count).mono ?_
  rw [Fintype.card_fin, mul_zero, zero_add]
  gcongr
  norm_num

omit [NeZero n] in
/-- The margin `1 / T` of the statistic pays for the truncation of the samples, and leaves a margin for each block. -/
theorem margin_suffices (n_lt : n < T) (T_le : 512 * T ≤ 2 ^ M) :
    64 * (4 * Real.exp (-M)) + 4 * (n + 1) * (1 / (8 * T ^ 2)) ≤ 1 / (T : ℝ) := by
  have T_pos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  have truncation : Real.exp (-M) ≤ 1 / (512 * T) := exp_neg_le_one_div (by positivity) (mod_cast T_le)
  have blocks : (n + 1 : ℝ) ≤ T := mod_cast n_lt
  calc _ ≤ 64 * (4 * (1 / (512 * T))) + 4 * T * (1 / (8 * T ^ 2) : ℝ) := by gcongr
    _ = 1 / (T : ℝ) := by field_simp; ring

/-- For a noticeable fraction of the long keys, some change within a fixed small set `B` of positions changes the
acceptance probability of a test by 0.4. -/
theorem exists_block_test (h : HasStatistic model P n M d s T) (large : 2 * k ^ 2 ≤ n) (d_pos : 0 < d)
    (enough : 16 * 8 ^ k * M ≤ M') (d_le : 2 ^ d ≤ T) (n_le : 2 * n ≤ T) (M'_le : M' ≤ T) (T_le : 512 * T ≤ 2 ^ M) :
    ∃ (B : Finset (Fin (2 * n))) (test : (Fin M' → Sample (2 * n) k) → Law F2),
      #B ≤ 2 * d ∧ RandomCirc test ((s + 1) * T ^ (2 * k + 70)) ∧
      1 / (8 * T ^ 2) ≤ T ^ 2 * (unif (Str (2 * n))).pr fun X => ∃ Y, (∀ v ∉ B, X v = Y v) ∧
        2 / 5 ≤ |acceptance model P test X - acceptance model P test Y| := by
  obtain ⟨V, ρ, A, small, density, circuit, varies⟩ := h
  have n_pos := NeZero.pos n
  have two : 2 ≤ T := by omega
  have T_pos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  obtain ⟨j, c, stands_out⟩ := exists_large_effect (κ := 1 / (8 * T ^ 2))
    (f := fun x => ((model.sample P x).iid (Fin M)).ex fun W => meanSign (A W))
    (err := fun x => (((model.sample P x).iid (Fin M)).variance fun W => meanSign (A W)) + 4 * Real.exp (-M))
    density (squaredError_subinstance_le large enough A)
    (by rw [Law.ex_add, Law.ex_const]; linarith [margin_suffices (show n < T by omega) T_le])
  have runs : 24 ≤ (2 ^ 8 * T ^ 2 : ℕ) * (1 / (8 * T ^ 2) : ℝ) := by
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    exact mod_cast (by omega : 24 * (8 * T ^ 2) ≤ 2 ^ 8 * T ^ 2)
  have detects := vote_detects_exchange density (fun x => Law.abs_ex_le_const _ fun W => abs_meanSign_le (A W))
    runs stands_out
  obtain ⟨B, few, unchanged⟩ := exists_changed_positions small d_pos j
  refine ⟨B, fun W => vote (2 ^ 8 * T ^ 2) (measureEffect V (fun c W => A (subinstance (chosenPosition c) M W)) j c W),
    few, ?_, (detects.trans (pr_prod_le_of_dependsOn density _)).trans ?_⟩
  · have M_le : M ≤ T := (Nat.le_mul_of_pos_left M (by positivity)).trans (enough.trans M'_le)
    have one_run (rest : Str (n + 1)) := randomCirc_add_const (circuit.comp
      (hasCirc_subinstance (chosenPosition (splice j c rest ∘ block V)) two (by omega) n_le M_le M'_le)) (rest j)
    exact (randomCirc_vote (.coins _ one_run) _).mono (by pow_bound)
  · have density_le : (2 : ℝ) ^ #V ≤ T := mod_cast (Nat.pow_le_pow_right two_pos small).trans d_le
    refine mul_le_mul (pow_le_pow_left₀ (pow_nonneg zero_le_two _) density_le 2) ?_ (Law.pr_nonneg _ _) (sq_nonneg _)
    rw [← pr_unif_equiv longKey]
    exact Law.pr_mono _ fun X gap => ⟨_, unchanged X, gap⟩

/-! ## From a block to a bit -/

/-- If many keys can be changed within `B` so that `acc` moves, then for one position and one sign, many keys are
sensitive. The reason is that a sensitive key lies on the way, and it arises from at most `2 ^ #B` starting points. -/
theorem exists_often_sensitive (acc : Str n → ℝ) (B : Finset (Fin n)) {δ gap : ℝ} (nonneg : 0 ≤ δ) (lt : #B * δ < gap) :
    ∃ (u : Fin n) (sign : F2), ((unif (Str n)).pr fun X => ∃ Y, (∀ v ∉ B, X v = Y v) ∧ gap ≤ |acc X - acc Y|) ≤
      (n * 2 * 2 ^ #B : ℕ) * (unif (Str n)).pr (Sensitive (fun X => bitSign sign * acc X) u δ) := by
  let sensitive (w : Fin n × F2) := Sensitive (fun X => bitSign w.2 * acc X) w.1 δ
  let flips (Δ : Finset (Fin n)) : Str n := fun v => if v ∈ Δ then 1 else 0
  obtain ⟨best, -, most⟩ := exists_max_image univ (fun w => (unif (Str n)).pr (sensitive w)) univ_nonempty
  refine ⟨best.1, best.2, ?_⟩
  calc _ ≤ (unif (Str n)).pr fun X => ∃ w ∈ univ ×ˢ B.powerset, sensitive w.1 (X + flips w.2) := by
        refine Law.pr_mono _ fun X ⟨Y, agree, moves⟩ => ?_
        obtain ⟨u, -, ξ, outside, jump⟩ := exists_sensitive_bit acc nonneg agree (lt.trans_le moves)
        have reach : X + flips {v ∈ B | ξ v ≠ X v} = ξ := funext fun v => by
          by_cases same : ξ v = X v
          · simp [flips, same]
          · simpa [flips, same, not_imp_comm.1 (outside v) same] using F2.add_one_eq_of_ne same
        obtain ⟨sign, directed⟩ : ∃ sign, sensitive (u, sign) ξ := by
          obtain up | down := lt_abs.1 jump
          · exact ⟨0, by simp only [sensitive, Sensitive, bitSign_zero]; linarith⟩
          · exact ⟨1, by simp only [sensitive, Sensitive, bitSign_one]; linarith⟩
        exact ⟨((u, sign), {v ∈ B | ξ v ≠ X v}), by simp, by rwa [reach]⟩
    _ ≤ #((univ : Finset (Fin n × F2)) ×ˢ B.powerset) * (unif (Str n)).pr (sensitive best) :=
        Law.pr_exists_mem_le_card_mul _ _ fun w _ =>
          (pr_unif_comp (law_add_right (flips w.2)) (sensitive w.1)).trans_le (most w.1 (mem_univ _))
    _ = _ := by rw [card_product, card_powerset, card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card]

/-- Negating the output of a test reverses its sensitivity. -/
theorem sensitive_add_const (test : (Fin M → Sample n k) → Law F2) (sign : F2) (u : Fin n) (δ : ℝ) :
    Sensitive (acceptance model P fun W => (test W).map (· + sign)) u δ =
      Sensitive (fun X => bitSign sign * acceptance model P test X) u δ := by
  have negated (X : Str n) : acceptance model P (fun W => (test W).map (· + sign)) X =
      (1 - bitSign sign) / 2 + bitSign sign * acceptance model P test X := by
    rw [acceptance, ← Law.bind_map, pr_eq_of_meanSign, meanSign_map_add, meanSign_eq, bitSign_one, acceptance]
    ring
  ext X
  simp only [Sensitive, negated, add_sub_add_left_eq_sub]

/-- **Proposition 8.2.** A statistic that depends on a key of `n` bits gives a test that is sensitive to one bit of a
key of `2 n` bits, for a noticeable fraction of the keys. The test reads a constant times as many samples. -/
theorem hasSensitiveTest_of_statistic (h : HasStatistic model P n M d s T) (large : 2 * k ^ 2 ≤ n) (d_pos : 0 < d)
    (enough : 16 * 8 ^ k * M ≤ M') (d_le : 2 ^ d ≤ T) (n_le : 2 * n ≤ T) (M'_le : M' ≤ T) (T_le : 512 * T ≤ 2 ^ M) :
    HasSensitiveTest model P (2 * n) M' (6 * d) ((s + 1) * T ^ (2 * k + 70) + 1) (T ^ 11) := by
  obtain ⟨B, test, few, circuit, often⟩ := exists_block_test h large d_pos enough d_le n_le M'_le T_le
  have two : 2 ≤ T := by linarith [NeZero.pos n]
  have T_pos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  have steps : (#B : ℝ) * (1 / (6 * d : ℕ)) < 2 / 5 := by
    rw [mul_one_div, div_lt_div_iff₀ (Nat.cast_pos.2 (by omega)) (by norm_num)]
    exact mod_cast (by omega : #B * 5 < 2 * (6 * d))
  obtain ⟨u, sign, pigeonhole⟩ := exists_often_sensitive (acceptance model P test) B (by positivity) steps
  refine ⟨u, _, randomCirc_add_const circuit sign, ?_⟩
  have patterns : 2 ^ #B ≤ T ^ 2 :=
    (Nat.pow_le_pow_right two_pos few).trans (by rw [pow_mul']; exact Nat.pow_le_pow_left d_le 2)
  have loss : 8 * T ^ 4 * (2 * n * 2 * 2 ^ #B) ≤ T ^ 11 :=
    calc _ = 2 ^ 4 * T ^ 4 * (2 * n) * 2 ^ #B := by ring
      _ ≤ T ^ 4 * T ^ 4 * T * T ^ 2 := by gcongr ?_ ^ 4 * T ^ 4 * ?_ * ?_
      _ = T ^ 11 := by ring
  have fraction := (div_le_iff₀ (by positivity)).1 (often.trans (mul_le_mul_of_nonneg_left pigeonhole (sq_nonneg _)))
  rw [sensitive_add_const, div_le_iff₀ (by positivity)]
  refine fraction.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.2 loss) (Law.pr_nonneg _ _)))
  push_cast
  ring

end SparseSearchToDecision.Recovery
