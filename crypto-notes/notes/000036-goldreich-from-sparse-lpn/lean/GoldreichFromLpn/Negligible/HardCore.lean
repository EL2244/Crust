import Shared.Cryptography.OneWay.HardCore

/-!
# A bit that is almost unpredictable looks like a bit that is usually uniform

This is the hard-core lemma with the optimal density, due to Holenstein. The proof is by boosting, as in the shared
library's lemma, with one more kind of round: if the weights have become too light, we raise the margin by which the
vote must be won.
-/

namespace GoldreichFromLpn
open Complexity Cryptography Cryptography.Boosting Finset

variable {X : Type} [Bits X] {μ : Law (X × F2)} {s T : ℕ} {ε γ : ℝ}

theorem neg_le_potential (N : ℝ) : -N ≤ potential N := by
  unfold potential
  linarith [weight_nearest N zero_le_one le_rfl, sq_nonneg (1 - weight N)]

/-- A vote of small circuits falls short of the margin `k` by nearly `k` on average. -/
theorem le_ex_potential {j : ℕ} (hard : Unpredictable μ (j * s + (j + 2) ^ 3) (1 / 2 + ε)) (hγ : 0 ≤ γ)
    {C : Fin j → X → F2} (small : ∀ l, HasCirc (C l) s) (k : ℕ) :
    γ * k * (1 - 2 * ε) ≤ μ.ex fun p => potential (γ * (∑ l, bitSign (C l p.1 + p.2) - k)) := by
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  let clamp (x : ℝ) : ℝ := max (-k) (min k x)
  have correlation := (le_abs_self _).trans <| Unpredictable.abs_ex_count_le (η := 1 / 2 - ε)
    (hard.mono le_rfl (by linarith)) small (h := fun ones => clamp (j - 2 * ones)) (ρ := k)
    fun _ => abs_le.2 ⟨le_max_left .., max_le (by linarith) (min_le_left ..)⟩
  have shortfall (x : ℝ) : γ * (k - clamp x) ≤ potential (γ * (x - k)) := by
    rcases le_total (k : ℝ) x with won | lost
    · exact (mul_nonpos_of_nonneg_of_nonpos hγ (by simp [clamp, won])).trans (potential_nonneg _)
    · linarith [neg_le_potential (γ * (x - k)), mul_le_mul_of_nonneg_left (show x ≤ clamp x by simp [clamp, lost]) hγ]
  have odd (x : ℝ) (b : F2) : clamp (x * bitSign b) = clamp x * bitSign b := by
    rcases bitSign_eq_or b with h | h <;> simp only [h, clamp, max_def, min_def] <;> split_ifs <;> linarith
  refine le_trans ?_ (μ.ex_mono fun p => shortfall _)
  simp only [bitSign_add, ← sum_mul, odd, sum_bitSign_eq, Fintype.card_fin, Law.ex_const_mul, Law.ex_sub, Law.ex_const]
  linarith [mul_le_mul_of_nonneg_left correlation hγ]

/-- Some weights of mean almost `1 - 2 ε` leave no small circuit a correlation above `γ` with the bit. -/
theorem exists_dense_weights (hard : Unpredictable μ (T * s + (T + 2) ^ 3) (1 / 2 + ε)) (hγ : 0 ≤ γ)
    (rounds : 1 < T * γ ^ 2) :
    ∃ w : X × F2 → ℝ, (∀ p, 0 ≤ w p ∧ w p ≤ 1) ∧ 1 - 2 * ε - γ ≤ μ.ex w ∧
      ∀ C : X → F2, HasCirc C s → (μ.ex fun p => w p * bitSign (C p.1 + p.2)) ≤ γ := by
  by_contra! weak
  have round (N d : X × F2 → ℝ) (unit : ∀ p, d p ^ 2 = 1) : (μ.ex fun p => potential (γ * (N p + d p))) ≤
      (μ.ex fun p => potential (γ * N p)) - γ * (μ.ex fun p => weight (γ * N p) * d p) + γ ^ 2 / 2 := by
    rw [← Law.ex_const_mul, ← Law.ex_sub, ← μ.ex_const (γ ^ 2 / 2), ← Law.ex_add]
    refine μ.ex_mono fun p => ?_
    have := potential_add_le (γ * N p) (γ * d p)
    rw [← mul_add, mul_pow, unit] at this
    linarith
  have falls (t : ℕ) : ∃ j ≤ t, ∃ (C : Fin j → X → F2) (k : ℕ), (∀ l, HasCirc (C l) s) ∧
      (μ.ex fun p => potential (γ * (∑ l, bitSign (C l p.1 + p.2) - k))) ≤
        (1 - t * γ ^ 2) / 2 + γ * k * (1 - 2 * ε) := by
    induction t with
    | zero => exact ⟨0, le_rfl, Fin.elim0, 0, nofun, by norm_num [potential, weight_of_nonpos le_rfl]⟩
    | succ t ih =>
      obtain ⟨j, le, C, k, small, bound⟩ := ih
      let N (p : X × F2) : ℝ := ∑ l, bitSign (C l p.1 + p.2) - k
      change (μ.ex fun p => potential (γ * N p)) ≤ _ at bound
      rcases lt_or_ge (μ.ex fun p => weight (γ * N p)) (1 - 2 * ε - γ) with light | dense
      · refine ⟨j, Nat.le_succ_of_le le, C, k + 1, small,
          le_trans (le_of_eq ?_) ((round N (fun _ => -1) fun _ => by norm_num).trans ?_)⟩
        · exact μ.ex_congr fun p => congrArg potential (by simp only [N]; push_cast; ring)
        · rw [Law.ex_mul_const, Nat.cast_succ, Nat.cast_succ]
          linarith [mul_le_mul_of_nonneg_left light.le hγ]
      · obtain ⟨D, circuit, good⟩ := weak _ (fun _ => ⟨weight_nonneg _, weight_le_one _⟩) dense
        refine ⟨j + 1, Nat.succ_le_succ le, Fin.cons D C, k, Fin.cases circuit small,
          le_trans (le_of_eq ?_) ((round N (fun p => bitSign (D p.1 + p.2)) fun _ => bitSign_sq _).trans ?_)⟩
        · exact μ.ex_congr fun p =>
            congrArg potential (by simp only [N, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; ring)
        · rw [Nat.cast_succ]
          linarith [mul_le_mul_of_nonneg_left good.le hγ]
  obtain ⟨j, le, C, k, small, bound⟩ := falls T
  linarith [le_ex_potential (hard.mono (by gcongr) le_rfl) hγ small k]

/-- **The hard-core lemma.** Mark all but `2 ε + γ` of the outcomes, suitably. Small circuits cannot tell if the bits of
the marked outcomes are replaced by fair coins. -/
theorem exists_hardCore (hard : Unpredictable μ (T * (s + 1) + (T + 2) ^ 3) (1 / 2 + ε)) (hγ : 0 ≤ γ)
    (rounds : 1 < T * γ ^ 2) :
    ∃ marked : Law ((X × F2) × Bool), marked.map Prod.fst = μ ∧ marked.pr (·.2 = false) ≤ 2 * ε + γ ∧
      μ ≈[s, γ] marked.bind fun q => law fun u : F2 => (q.1.1, if q.2 then u else q.1.2) := by
  obtain ⟨w, range, dense, fools⟩ := exists_dense_weights hard hγ rounds
  have ex_mark (p : X × F2) := ex_coin (range p).1 (range p).2
  refine ⟨μ.bind fun p => (coin (w p)).map fun mark => (p, mark), by simp, ?_, fun D circuit => ?_⟩
  · have : (μ.ex fun p => 1 - w p) ≤ 2 * ε + γ := by rw [Law.ex_sub, Law.ex_const]; linarith
    simpa [Law.pr_eq, ex_mark] using this
  · have both (b : F2) : |μ.ex fun p => w p * bitSign (D (p.1, b) + p.2)| ≤ γ := by
      have shifted (c : F2) := fools (fun x => D (x, b) + c)
        ((circuit.comp_proj (f := fun x => (x, b)) (by fun_prop)).op (· + ·) ((IsProj.const c).hasCirc (s := 0)))
      exact abs_le'.2 ⟨by simpa using shifted 0, by simpa [bitSign_add, Law.ex_neg] using shifted 1⟩
    have point (p : X × F2) : ((if D p = 1 then 1 else 0) -
        (coin (w p)).ex fun mark => (unif F2).ex fun u => if D (p.1, if mark then u else p.2) = 1 then 1 else 0) =
        (w p * bitSign (D (p.1, 1) + p.2) - w p * bitSign (D (p.1, 0) + p.2)) / 4 := by
      have accepts (c : F2) : (if c = 1 then 1 else 0 : ℝ) = (1 - bitSign c) / 2 := by
        rw [bitSign_zmod]; split_ifs <;> norm_num
      obtain ⟨x, b⟩ := p
      rcases F2.eq_zero_or_one b with rfl | rfl <;>
        simp only [ex_mark, ex_unif_F2, accepts, bitSign_add, bitSign_zero, bitSign_one, ite_true, Bool.false_eq_true,
          ite_false] <;> ring
    simp only [Law.pr_eq, Law.ex_bind, Law.ex_map, ex_law]
    rw [← Law.ex_sub, μ.ex_congr point, Law.ex_div_const, Law.ex_sub, abs_le]
    constructor <;> linarith [abs_le.1 (both 0), abs_le.1 (both 1)]

end GoldreichFromLpn
