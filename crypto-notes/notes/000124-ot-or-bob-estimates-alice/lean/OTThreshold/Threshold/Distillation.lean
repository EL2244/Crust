import OTThreshold.Threshold.Leakage
import OTThreshold.Threshold.Pairs

/-! # Distillation buys correlation at the price `a / α` (Lemma 10.3, Steps 3 to 5)

After `L` levels, a success stands for `t = 2 ^ L` samples with one common noise. The odds of that noise are the `t`-th
power of those in one sample, and reach a constant at `t ≈ 1 / ρ`, where `ρ` is the correlation. A party's `t` clues are
then worth at most `t a ≈ a / ρ`.

A failure is an output like any other, so there is no abort and no need for the paper's `Γ`. -/

noncomputable section
namespace OTThreshold.Amp
open Complexity Source

/-! ## The law of the noise -/

/-- The probability that the noise is `some w` after `L` levels, if the correlation was `ρ`. The sum is over the number of
pairs that fail before one is kept. -/
def noiseAfter (ρ : ℝ) : ℕ → F2 → ℝ
  | 0 => fun w => (1 + bitSign w * ρ) / 2
  | L + 1 => let p := noiseAfter ρ L; fun w => (∑ i ∈ Finset.range 8, (1 - p 0 ^ 2 - p 1 ^ 2) ^ i) * p w ^ 2

/-- The odds that the common noise of `2 ^ L` samples is `1`. -/
def odds (ρ : ℝ) (L : ℕ) : ℝ := ((1 - ρ) / (1 + ρ)) ^ 2 ^ L

variable {ρ : ℝ}

theorem odds_succ (L : ℕ) : odds ρ (L + 1) = odds ρ L ^ 2 := by rw [odds, pow_succ, pow_mul, odds]

theorem noiseAfter_one (hρ : 0 ≤ ρ) (L : ℕ) : noiseAfter ρ L 1 = odds ρ L * noiseAfter ρ L 0 := by
  induction L with
  | zero => simp only [noiseAfter, odds, bitSign_one, bitSign_zero, pow_zero]; field_simp; ring
  | succ L ih => rw [odds_succ, noiseAfter, mul_left_comm, ← mul_pow, ← ih]

/-- Every level succeeds at least half of the time: if the samples do, then each of the eight pairs is kept with probability
at least `1 / 8`. -/
theorem noiseAfter_bounds (hρ : ρ ∈ Set.Icc 0 (1 / 2)) (L : ℕ) :
    0 ≤ noiseAfter ρ L 0 ∧ 0 ≤ noiseAfter ρ L 1 ∧ noiseAfter ρ L 0 + noiseAfter ρ L 1 ∈ Set.Icc (1 / 2) 1 := by
  induction L with
  | zero => simp only [noiseAfter, bitSign_one, bitSign_zero]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hρ.1, hρ.2]
  | succ L ih =>
    simp only [noiseAfter]
    generalize noiseAfter ρ L = p at ih
    obtain ⟨h₀, h₁, half, one⟩ := ih
    have nonneg : 0 ≤ 1 - p 0 ^ 2 - p 1 ^ 2 := by nlinarith only [h₀, h₁, one]
    have pair_fails : 1 - p 0 ^ 2 - p 1 ^ 2 ≤ 7 / 8 := by nlinarith only [half, sq_nonneg (p 0 - p 1)]
    have all_fail : (1 - p 0 ^ 2 - p 1 ^ 2) ^ 8 ≤ 1 / 2 := (pow_le_pow_left₀ nonneg pair_fails 8).trans (by norm_num)
    have sum_nonneg := Finset.sum_nonneg (s := Finset.range 8) fun i _ => pow_nonneg nonneg i
    refine ⟨mul_nonneg sum_nonneg (sq_nonneg _), mul_nonneg sum_nonneg (sq_nonneg _), ?_⟩
    rw [← mul_add, show p 0 ^ 2 + p 1 ^ 2 = 1 - (1 - p 0 ^ 2 - p 1 ^ 2) by ring, geom_sum_mul_neg]
    exact ⟨le_sub_comm.1 (all_fail.trans (by norm_num)), sub_le_self _ (pow_nonneg nonneg 8)⟩

theorem odds_le (hρ : ρ ∈ Set.Icc 0 (1 / 2)) (L : ℕ) : odds ρ L ≤ 1 / (1 + 2 ^ L * ρ) := by
  obtain ⟨nonneg, half⟩ := hρ
  rw [odds, div_pow]
  gcongr
  · exact pow_le_one₀ (by linarith) (by linarith)
  · exact_mod_cast one_add_mul_le_pow (a := ρ) (by linarith) (2 ^ L)

/-- The odds are squared at each level, so on their way down they cannot miss `[1 / 4, 1 / 2]`. -/
theorem exists_right_depth (hρ : ρ ∈ Set.Icc 0 (1 / 2)) {depth : ℕ} (deep : 1 ≤ 2 ^ depth * ρ) :
    ∃ L : Fin (depth + 1), odds ρ L ∈ Set.Icc (1 / 4) (1 / 2) := by
  replace deep : odds ρ depth ≤ 1 / 2 := (odds_le hρ depth).trans (by gcongr; linarith)
  induction depth with
  | zero =>
    refine ⟨0, ?_, deep⟩
    rw [odds, Fin.val_zero, pow_zero, pow_one, le_div_iff₀] <;> linarith [hρ.1, hρ.2]
  | succ L ih =>
    rcases le_total (odds ρ L) (1 / 2) with earlier | large
    · exact let ⟨L, right⟩ := ih earlier; ⟨L.castSucc, right⟩
    · exact ⟨Fin.last _, by rw [Fin.val_last, odds_succ]; nlinarith only [large], deep⟩

/-! ## What a party learns -/

theorem plus_findSome {n : ℕ} {x y : Fin n → Attempt} (together : ∀ i, (x i).isSome = (y i).isSome) :
    plus (Fin.findSome? x) (Fin.findSome? y) = Fin.findSome? fun i => plus (x i) (y i) := by
  induction n with
  | zero => simp [plus]
  | succ n ih =>
    have step : ∀ a b a' b', a.isSome = b.isSome → plus (a.or a') (b.or b') = (plus a b).or (plus a' b') := by decide
    simp only [Fin.findSome?_succ, step _ _ _ _ (together 0), ih fun i => together i.succ]

/-- The noise of the kept sample is the common noise of the first pair that has one. -/
theorem plus_keep (x y : Fin 8 × F2 → Attempt) :
    plus (keep x (parities x) (parities y)) (keep y (parities x) (parities y)) =
      Fin.findSome? fun i => common (plus (x (i, 0)) (y (i, 0))) (plus (x (i, 1)) (y (i, 1))) := by
  have pair : ∀ x₀ x₁ y₀ y₁ : Attempt,
      let kept (z : Attempt) := if plus (plus x₀ x₁) (plus y₀ y₁) = some 0 then z else none
      (kept x₀).isSome = (kept y₀).isSome ∧ plus (kept x₀) (kept y₀) = common (plus x₀ y₀) (plus x₁ y₁) := by decide
  exact (plus_findSome fun _ => (pair ..).1).trans (congrArg _ (funext fun _ => (pair ..).2))

variable {Ω V : Type} {μ : Law Ω} {view : Ω → V} {L : ℕ} {a η : ℝ}

/-- One level doubles the clue of either party. In a kept pair the other's announcement equals one's own, so it tells
nothing. -/
theorem Clue.distill {X Y : Ω → Attempt} (h : Clue μ (fun ω => plus (X ω) (Y ω)) view (noiseAfter ρ L) (2 ^ L * a))
    (own : V → Attempt) (party : X = own ∘ view ∨ Y = own ∘ view) :
    Clue (μ.iid (Fin 8 × F2))
      (fun s => let kept z := keep z (parities (X ∘ s)) (parities (Y ∘ s)); plus (kept (X ∘ s)) (kept (Y ∘ s)))
      (fun s => (view ∘ s, parities (X ∘ s), parities (Y ∘ s))) (noiseAfter ρ (L + 1)) (2 ^ (L + 1) * a) := by
  have agree : ∀ x₀ x₁ y₀ y₁ w, common (plus x₀ y₀) (plus x₁ y₁) = some w → plus x₀ x₁ = plus y₀ y₁ := by decide
  have announced := h.pair.of_function (view' := fun ω => ((view ω.1, view ω.2), plus (X ω.1) (X ω.2), plus (Y ω.1) (Y ω.2)))
    (fun v => (v, plus (own v.1) (own v.2), plus (own v.1) (own v.2))) fun ω w kept => by
      have := agree _ _ _ _ w kept
      rcases party with rfl | rfl <;> simp_all
  simp only [plus_keep]
  rw [iid_pairs, pow_succ', mul_assoc]
  refine (announced.firstSuccess 8).of_function
    (view' := fun s => (fun k : Fin 8 × F2 => view (ofPair (s k.1) k.2), _, _))
    (fun v => (fun k => ofPair (v k.1).1 k.2, fun i => (v i).2.1, fun i => (v i).2.2)) fun s _ _ => ?_
  exact Prod.ext (funext fun _ => apply_ite view ..) rfl

/-- The XOR of the two outputs. -/
def noise (S : Source Attempt Attempt) (v : S.ViewA × S.ViewB) : Attempt := plus (S.outA v.1) (S.outB v.2)

/-- After `L` levels, each party's clue is at most `2 ^ L` times its mean-square advantage. -/
theorem clues_after {S : Source F2 F2} (hρ : S.correlation ∈ Set.Icc 0 (1 / 2)) (L : ℕ) :
    let S' := distill^[L] (S.map some some)
    Clue S'.views (noise S') Prod.fst (noiseAfter S.correlation L) (2 ^ L * adv₂ S.forAlice) ∧
    Clue S'.views (noise S') Prod.snd (noiseAfter S.correlation L) (2 ^ L * adv₂ S.forBob) := by
  induction L with
  | zero =>
    have small : |S.correlation| < 1 := abs_lt.2 ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
    have bob := clue_of_sample S.forBob S.outB small S.correlation_swap
    simp only [add_comm (S.outB _)] at bob
    rw [pow_zero, one_mul, one_mul]
    exact ⟨clue_of_sample S.forAlice S.outA small rfl, bob⟩
  | succ L ih =>
    rw [Function.iterate_succ_apply']
    generalize distill^[L] _ = S' at ih
    exact ⟨ih.1.distill S'.outA (.inl rfl), ih.2.distill S'.outB (.inr rfl)⟩

/-- At every depth, the leakage to a party is at most the square root of its ratio `a / ρ`. -/
theorem Clue.leakage_after {noise : Ω → Attempt} (h : Clue μ noise view (noiseAfter ρ L) (2 ^ L * a))
    (hρ : ρ ∈ Set.Icc 0 (1 / 2)) (hη : 0 ≤ η) (ratio : a ≤ η ^ 2 * ρ) : LeakageLE μ noise view η := by
  obtain ⟨h₀, h₁, -, one⟩ := noiseAfter_bounds hρ L
  have nonneg := hρ.1
  have rare : noiseAfter ρ L 1 ≤ 1 / (1 + 2 ^ L * ρ) * 1 :=
    (noiseAfter_one hρ.1 L).trans_le (mul_le_mul (odds_le hρ L) (by linarith) h₀ (by positivity))
  refine h.leakageLE hη ?_
  calc noiseAfter ρ L 1 ^ 2 * (2 * (2 ^ L * a)) ≤ noiseAfter ρ L 1 ^ 2 * (2 * (2 ^ L * (η ^ 2 * ρ))) := by gcongr
    _ = η ^ 2 * (noiseAfter ρ L 1 ^ 2 * (2 * (2 ^ L * ρ))) := by ring
    _ ≤ η ^ 2 * ((1 / (1 + 2 ^ L * ρ) * 1) ^ 2 * (1 + 2 ^ L * ρ) ^ 2) := by
        gcongr _ * (?_ ^ 2 * ?_)
        linarith [sq_nonneg (2 ^ L * ρ)]
    _ = η ^ 2 := by field_simp

end OTThreshold.Amp
