import AddingPhases.Circuits.Box
import AddingPhases.Reduction

/-!
# About `1 / ε` runs of the distinguisher, in parallel

The two decoders of Theorem 3.1 never look inside the distinguisher, so they can be built around a black box. To count the runs
we price each like one mixing of the equations, and to count the rounds we make a run slow beside everything else.
This overcounts the runs by a constant factor, since the price also pays for the other gates.

One thing changes. A decoder that is fixed in advance cannot choose its number of copies from the true advantage. As the paper says,
it is enough to know the advantage within a factor of two.
-/

noncomputable section
namespace AddingPhases
open Complexity Cryptography Real

variable {n r c t m L g d : ℕ} {ε : ℝ}

/-! ## An approximate quarter turn is enough -/

/-- With `⌈1 / ε⌉` copies the total angle is between 1 and about 2, and the square of its sine is well above 1/2. -/
theorem first_decoder_fixed [NeZero (2 * L)] (h : Scale ε L) (ht : 1 ≤ t) (htn : t ≤ n) (𝒟 : Law (Test n r))
    (adv : advantage t (fun I => 𝒟.ex (accepts · I)) ∈ Set.Icc ε (2 * ε)) (hv : spread t 𝒟 ≤ ε / (2 * L)) :
    1 / 2 < success t (withCopies 𝒟 (addPhases (m := ⌈1 / ε⌉₊) (c := 2 * L))) := by
  rw [← abs_signedAdvantage] at adv
  have narrow : spread t 𝒟 ≤ ε / 38 :=
    hv.trans (div_le_div_of_nonneg_left h.pos.le (by norm_num) (by exact_mod_cast Nat.mul_le_mul_left 2 h.nineteen_le))
  have many := (div_le_iff₀ h.pos).1 (Nat.le_ceil (1 / ε))
  have few := (lt_div_iff₀ h.pos).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (one_div_pos.2 h.pos).le))
  generalize ⌈1 / ε⌉₊ = m at many few ⊢
  refine lt_of_lt_of_le (b := 0.53) (by norm_num) ?_
  refine le_success ht htn fun e weight he => le_trans ?_ (addPhases_finds (copy 𝒟) he m)
  rw [ex_copy_edge weight 𝒟 fun δ => δ, ex_copy_edge weight 𝒟 (· ^ 2), ← signedAdvantage, ← spread]
  generalize signedAdvantage t 𝒟 = a at adv
  have rest : (π / 2 - m * |a|) ^ 2 ≤ 0.575 ^ 2 :=
    sq_le_sq' (by linarith [pi_gt_three, h.small, mul_le_mul_of_nonneg_left adv.2 m.cast_nonneg])
      (by linarith [pi_lt_d2, mul_le_mul_of_nonneg_left adv.1 m.cast_nonneg])
  linarith [h.small, one_sub_sq_le_sin_sq m a, mul_le_mul_of_nonneg_left narrow m.cast_nonneg,
    mul_le_mul_of_nonneg_left h.inv_pow_le m.cast_nonneg]

/-! ## The decoders around a black box -/

/-- A function, as a distinguisher without coins. -/
def boxTest (f : Instance n r → F2) : Test n r := fun I => .pure (f I)

/-- The only coins of the copies are their permutations. -/
theorem withCopies_boxTest (f : Instance n r → F2) (decoder : (Fin m → Test n r) → Instance n (r + c) → Law (Str n))
    (I : Instance n (r + c)) (y : Str n) : withCopies (.pure (boxTest f)) decoder I y =
      (unif (Fin m → Equiv.Perm (Fin n))).ex fun σ => (decoder (fun j => permuted (boxTest f) (σ j)) I).mass y := by
  rw [withCopies, show copy (.pure (boxTest f)) = law (permuted (boxTest f)) from rfl, Law.iid, ← law_pi_eq_pi]
  rfl

section
variable [NeZero n] [NeZero r] [NeZero (2 * L)] {h : ℕ} (large : 19 ≤ L) (price : g = L * (r * (n + 1))) (height : 14 * g ≤ 2 ^ h)
include large price

omit [NeZero n] [NeZero (2 * L)] in
theorem price_pos : 0 < g := price ▸ Nat.mul_pos (by omega) (Nat.mul_pos (NeZero.pos r) n.succ_pos)

include height

omit [NeZero n] [NeZero r] [NeZero (2 * L)] in
/-- At this price ĝ is `14 g`. -/
theorem hats_of_price (d : ℕ) : Hats n r L g d (14 * g) (d + 3 * L + 2 * h) h := ⟨large, by omega, height, by omega⟩

omit [NeZero n] in
/-- The circuit `U`, with one run of the box. -/
theorem samples_boxVote (d : ℕ) (σ : Equiv.Perm (Fin n)) :
    Samples (priced (Instance n r) g d)
      (fun o (p : Instance n (r + 2 * L) × Str n) => vote (permuted (boxTest (boxOf (o ()))) σ) p.1 p.2)
      (2 * (14 * g)) (d + 3 * L + 2 * h) :=
  (hats_of_price large price height d).vote <| (samples_box.permuted σ).mono
    (Nat.add_le_add_left (len_instance n r ▸ Nat.mul_pos (NeZero.pos r) n.succ_pos) g) le_rfl

/-- Adding the phases of `m` copies takes `O(m)` runs, and fits in the paper's `6L` rounds. -/
theorem addPhases_with_box (m : ℕ) [NeZero m] (copies : m ≤ 2 ^ (2 * L)) :
    ∃ R : BoxCircuit (Instance n r) (Instance n (r + 2 * L)) (Str n),
      R.Within (812 * m : ℕ) (6 * L) ((812 * m : ℕ) * g) (24 * L + 16 * h + 22 : ℕ) ∧
      ∀ f, R.prob f = withCopies (.pure (boxTest f)) (addPhases (m := m)) := by
  have passes := Nat.mul_le_mul_right (L + h) large
  obtain ⟨R, within, prob⟩ := exists_boxCircuit (d := L + h) (q := 812 * m) (k := 6 * L) (depth := 24 * L + 16 * h + 22)
    (unif (Fin m → Equiv.Perm (Fin n)))
    (μ := fun σ f => addPhases (r := r) (c := 2 * L) fun j => permuted (boxTest f) (σ j))
    (fun σ => (samples_addPhases (fun j => samples_boxVote large price height (L + h) (σ j))
      (hats_of_price large price height (L + h)).input height copies).mono (le_of_eq (by ring)) (by omega))
    (price_pos large price) (by rw [add_mul, mul_assoc 6]; omega)
  exact ⟨R, within, fun f => funext₂ fun I y => by rw [prob, withCopies_boxTest]⟩

/-- `m` single passes take `O(m)` runs in two rounds. -/
theorem singlePasses_with_box (m : ℕ) [NeZero m] (copies : m ≤ 2 ^ (2 * L)) :
    ∃ R : BoxCircuit (Instance n r) (Instance n (r + 2 * L)) (Str n),
      R.Within (224 * m : ℕ) 2 ((224 * m : ℕ) * g) (30 * L + 18 * h + 38 : ℕ) ∧
      ∀ f, R.prob f = withCopies (.pure (boxTest f)) (singlePasses (m := m)) := by
  obtain ⟨R, within, prob⟩ := exists_boxCircuit (d := 10 * L + 6 * h + 13) (q := 224 * m) (k := 2) (depth := 30 * L + 18 * h + 38)
    (unif (Fin m → Equiv.Perm (Fin n)))
    (μ := fun σ f => singlePasses (r := r) (c := 2 * L) fun j => permuted (boxTest f) (σ j))
    (fun σ => (samples_singlePasses (fun j => samples_boxVote large price height (10 * L + 6 * h + 13) (σ j))
      (hats_of_price large price height (10 * L + 6 * h + 13)).input height copies).mono (le_of_eq (by ring)) (by omega))
    (price_pos large price) (by omega)
  exact ⟨R, within, fun f => funext₂ fun I y => by rw [prob, withCopies_boxTest]⟩

end

/-- **About `1 / ε` runs of the distinguisher, in parallel.** -/
theorem few_runs_in_parallel : FewRunsInParallel := by
  refine ⟨1000, fun n r t ε hr ht htn pos small => ?_⟩
  intro L mixing depth
  have scale : Scale ε L := scale_of_small pos small
  have large : (19 : ℝ) ≤ L := by exact_mod_cast scale.nineteen_le
  have : NeZero n := ⟨by omega⟩
  have : NeZero r := ⟨by omega⟩
  have : NeZero (2 * L) := ⟨by have := scale.nineteen_le; omega⟩
  have copies {a : ℝ} (one : 1 ≤ a) : NeZero ⌈a / ε⌉₊ ∧ (⌈a / ε⌉₊ - 1 : ℝ) * ε < a :=
    have some : 0 < a / ε := div_pos (by linarith) pos
    ⟨⟨(Nat.ceil_pos.2 some).ne'⟩, (lt_div_iff₀ pos).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one some.le))⟩
  obtain ⟨_, few₁⟩ := copies (a := 1) le_rfl
  obtain ⟨_, few₂⟩ := copies (a := 2 * L) (by linarith)
  have some : 0 < mixing := price_pos scale.nineteen_le rfl
  have nonneg := logb_nonneg one_lt_two (Nat.one_le_cast.2 some)
  have rounded := Nat.ceil_lt_add_one nonneg
  have height : mixing ≤ 2 ^ ⌈logb 2 mixing⌉₊ := by
    exact_mod_cast (logb_le_iff_le_pow one_lt_two (Nat.cast_pos.2 some)).1 (Nat.le_ceil (logb 2 mixing))
  generalize ⌈logb 2 mixing⌉₊ = h at rounded height
  replace height : 14 * mixing ≤ 2 ^ (h + 4) := by rw [pow_add]; omega
  obtain ⟨first, within₁, outputs₁⟩ := addPhases_with_box (n := n) (r := r) scale.nineteen_le rfl height ⌈1 / ε⌉₊
    (scale.copies_le.trans' (Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) pos.le)))
  obtain ⟨second, within₂, outputs₂⟩ := singlePasses_with_box (n := n) (r := r) scale.nineteen_le rfl height ⌈2 * L / ε⌉₊
    scale.copies_le
  refine ⟨first, second,
    within₁.mono ((le_div_iff₀ pos).2 (by push_cast; linarith)) (by simp only [depth]; push_cast; linarith),
    within₂.mono ((le_div_iff₀ pos).2 (by push_cast; linarith)) (by simp only [depth]; push_cast; linarith), fun f adv => ?_⟩
  have same (I) : (Law.pure (boxTest f)).ex (accepts · I) = if f I = 1 then 1 else 0 := by simp [accepts, boxTest, Law.mass_pure]
  rw [outputs₁, outputs₂]
  exact (le_or_gt (spread t (.pure (boxTest f))) (ε / (2 * L))).imp
    (first_decoder_fixed scale ht htn _ (by simpa only [same] using adv)) (second_decoder scale ht htn _)

end AddingPhases
